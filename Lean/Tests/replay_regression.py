#!/usr/bin/env python3
"""Lean 4.36 alone, no Lake, downloads or project build. All outputs are temporary."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest


HERE = Path(__file__).resolve().parent
REPLAY = HERE.parent / 'GHS25' / 'Replay.lean'
AXIOMS = HERE / 'ReleaseAxioms.lean'
STATEMENTS = HERE / 'ReleaseStatements.lean'
CLEAN = 'theorem ok : (1 : Nat) = 1 := rfl\n'
AXIOM = 'axiom probeAxiom : False\n'
USES = 'theorem bad : (1 : Nat) = 2 := probeAxiom.elim\n'


class AuditTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(prefix='release-test-')
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.env = {**os.environ, 'LEAN_PATH': str(self.root)}
        # The fixture cwd is outside the checkout. Give elan the same pin here.
        toolchain = (HERE.parent / 'FrodoSecurity' / 'lean-toolchain').read_text().strip()
        self.env.setdefault('ELAN_TOOLCHAIN', toolchain)
        self.modules = self.root / 'modules.txt'
        self.modules.write_text('Probe\n', encoding='utf-8')
        self.policy = self.root / 'claims.txt'

    def compile(self, text, name='Probe'):
        source = self.root / f'{name}.lean'
        source.write_text(text, encoding='utf-8')
        # A broken fixture must never count as a successful rejection.
        subprocess.run(['lean', '-R', self.root, '-o', source.with_suffix('.olean'), source],
                       cwd=self.root, env=self.env, check=True)

    def verify(self, gate, *args, reject=None, listing=False):
        cmd = ['lean', '-DwarningAsError=true', '--run', gate]
        if listing:
            cmd.append('--list-choices')
        proc = subprocess.run([*cmd, self.modules, *args], cwd=self.root, env=self.env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if reject is None:
            self.assertEqual(proc.returncode, 0, proc.stdout)
            if gate == REPLAY:
                self.assertIn('Kernel replay succeeded', proc.stdout)
                self.assertIn('Checked transitive axiom dependencies', proc.stdout)
            elif not listing:
                self.assertIn('Checked ', proc.stdout)
        else:
            self.assertGreater(proc.returncode, 0, proc.stdout)
            self.assertIn(reject, proc.stdout)
            self.assertNotIn('Kernel replay succeeded', proc.stdout)
        return proc.stdout

    def check_axioms(self, reject=None):
        # Running only the standalone gate would miss a bypass in direct replay.
        for gate in (REPLAY, AXIOMS):
            with self.subTest(gate=gate.name):
                self.verify(gate, reject=reject)

    def test_clean(self):
        self.modules.write_text('# comment\n\n Probe  \n', encoding='utf-8')
        self.compile(AXIOM, 'BadBase')  # unused external axioms are not roots
        self.compile('import BadBase\n' + CLEAN + 'unsafe def helper : Nat := 0\n')
        self.check_axioms()

    def test_unused_axiom(self):
        self.compile(AXIOM + CLEAN)
        self.check_axioms('Unapproved axiom: probeAxiom')

    def test_direct_axiom(self):
        self.compile(AXIOM + USES)
        self.check_axioms('Unapproved axiom: probeAxiom')

    def test_unsafe_axiom(self):
        self.compile('unsafe axiom hidden : Nat\n' + CLEAN)
        self.check_axioms('Unapproved axiom: hidden')

    def test_imported_axiom(self):
        self.compile(AXIOM + 'theorem hidden : False := probeAxiom\n', 'BadBase')
        self.compile('import BadBase\ntheorem bad : (1 : Nat) = 2 := hidden.elim\n')
        self.check_axioms('Unapproved axiom: probeAxiom')

    def test_imported_opaque_in_unused_definition(self):
        self.compile('axiom unknown : Nat\nnoncomputable opaque viaOpaque : Nat := unknown\n', 'Base')
        self.compile('import Base\nnoncomputable def unused : Nat := viaOpaque\n' + CLEAN)
        self.verify(REPLAY, reject='Unapproved axiom: unknown')

    def test_constructor_dependency(self):
        self.compile('axiom Hidden : Type\ninductive Box where | mk : Hidden → Box\n', 'Base')
        self.compile('import Base\ntheorem identityBox (x : Box) : x = x := rfl\n')
        self.verify(REPLAY, reject='Unapproved axiom: Hidden')

    def test_admission(self):
        # Deliberately admitted only in these temporary negative fixtures.
        self.compile('theorem bad : False := sorry\n')
        self.check_axioms('Unapproved axiom: sorryAx')
        self.compile('theorem admitted : False := sorry\n', 'Base')
        self.compile('import Base\ntheorem bad : False := admitted\n')
        self.verify(REPLAY, reject='Unapproved axiom: sorryAx')

    def test_duplicate_proof(self):
        # The second proof has the same name and signature. It must still
        # be an audit root when replay gives it a fresh name.
        self.compile('axiom leak : True\n', 'Base')
        self.compile('theorem shared : True := trivial\n')
        self.compile('import Base\ntheorem shared : True := leak\n', 'Copy')
        self.modules.write_text('Probe\nCopy\n', encoding='utf-8')
        self.verify(REPLAY, reject='Unapproved axiom: leak')

    def test_native_decide(self):
        self.compile('theorem byNative : (1 : Nat) = 1 := by native_decide\n', 'Base')
        self.compile('import Base\ntheorem wrapped : (1 : Nat) = 1 := byNative\n')
        self.verify(REPLAY, reject='Unapproved axiom:')

    def test_private_data(self):
        self.compile('module\nprivate ' + AXIOM + 'public ' + CLEAN)
        self.verify(REPLAY, reject='probeAxiom')
        (self.root / 'Probe.olean.private').unlink()
        self.verify(REPLAY, reject='Missing private module data')

    def test_stale_module_parts(self):
        self.compile('module\npublic ' + CLEAN)
        self.verify(REPLAY)
        self.compile(AXIOM + CLEAN)
        self.verify(REPLAY, reject='Unapproved axiom: probeAxiom')

    def test_empty(self):
        self.modules.write_text('# no modules\n', encoding='utf-8')
        self.check_axioms('Empty release manifest')

    def test_no_theorems(self):
        self.compile('def justData := 0\n')
        self.verify(AXIOMS)
        self.verify(REPLAY, reject='Empty theorem inventory')

    def fixture(self):
        self.compile((HERE / 'fixtures' / 'Probe.lean').read_text(encoding='utf-8'))

    def statements(self, text, reject=None, listing=False):
        self.policy.write_text(text + '\n', encoding='utf-8')
        return self.verify(STATEMENTS, self.policy, reject=reject, listing=listing)

    def test_statements(self):
        self.fixture()
        self.verify(REPLAY)
        self.statements('claim Example.honest Example.build\n'
                        'claim Example.proofChoice Example.build\n'
                        'claim Example.nested Example.build')
        bad = 'hidden existential or Nonempty conclusion'
        cases = [
            *((name, bad) for name in ('viaDef', 'viaLet', 'viaNeg', 'viaArrow', 'viaIff',
                                       'viaEq', 'viaIf', 'viaBool', 'viaProof', 'viaProp',
                                       'viaOpaque', 'viaStruct')),
            *((name, 'hidden data field') for name in ('viaPacked', 'viaIndex', 'viaPackedProof')),
            *((name + ' Example.build', 'missing result dependency Example.build')
              for name in ('irrelevant', 'premiseOnly', 'letPremise', 'deadLet', 'deadArg')),
            ('viaChoice', 'unreviewed choice Classical.choose in Example.pick'),
            ('honest\nreview Example.pick Classical.choose', 'Stale choice review'),
            ('missing', 'Missing reduction theorem'),
            ('honest\nclaim Example.honest', 'Duplicate claim'),
            ('viaChoice\nreview Example.pick Classical.choose\nreview Example.pick Classical.choose',
             'Duplicate choice review'),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.statements(f'claim Example.{text}', reject=expected)

    def test_list_choices(self):
        self.fixture()
        self.compile('noncomputable def zzz : Nat := Classical.choice ⟨0⟩\n', 'More')
        self.modules.write_text('More\nProbe\n', encoding='utf-8')
        claims = 'claim Example.viaChoice\nclaim Example.viaBoth\nclaim Example.viaOther\n'
        first = 'review Example.pick Classical.choose\n'
        second = 'review Example.other Exists.choose\n'
        inventory = self.statements(claims + first, listing=True)
        self.assertEqual(inventory, second + first)
        self.assertCountEqual(self.verify(STATEMENTS, listing=True).splitlines(),
                              [*inventory.splitlines(), 'review Example.unused Classical.choice',
                               'review zzz Classical.choice'])
        self.statements(claims + first, reject='unreviewed choice Exists.choose in Example.other')
        self.statements(claims + inventory)

    def test_imported_choice(self):
        self.compile('noncomputable def «pick one» : Nat := Classical.choice ⟨0⟩\n', 'Base')
        self.compile('import Base\ntheorem headline : «pick one» = «pick one» := rfl\n')
        self.statements('claim headline', reject='unreviewed choice Classical.choice')
        # A quoted name containing spaces must round-trip through the policy.
        review = self.statements('claim headline', listing=True)
        self.assertEqual(review, 'review «pick one» Classical.choice\n')
        self.statements('claim headline\n' + review)


if __name__ == '__main__':
    unittest.main(verbosity=2)
