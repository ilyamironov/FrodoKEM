"""Run from Lean/FrodoSecurity using lake env python3 /path/to/verify.py."""
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def verify():
    root = Path(__file__).resolve().parent
    src = root / 'lean'
    modules = (root / 'modules.txt').read_text().splitlines()
    if len(modules) != len(set(modules)):
        raise ValueError('Duplicate entry in modules.txt')
    actual = {f.stem for f in src.glob('*.lean')}
    if set(modules) != actual:
        raise ValueError(f'Module inventory mismatch: {sorted(set(modules) ^ actual)}')
    replay = Path('../GHS25/Replay.lean')
    if not replay.is_file():
        raise FileNotFoundError('Run from Lean/FrodoSecurity with the sibling GHS25 package present.')
    jobs = max(1, int(os.environ.get('CHECK_JOBS', '3')))
    depends = {}
    for m in modules:
        text = (src / (m + '.lean')).read_text()
        depends[m] = set(re.findall(r'^import ([\w.]+)', text, re.M)) & set(modules)
    with TemporaryDirectory() as tmp:
        env = os.environ.copy()
        env['LEAN_PATH'] = tmp + os.pathsep + env['LEAN_PATH']
        def run(*args):
            process = subprocess.run(['lean','-j1',*args], env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True)
            output = process.stdout.replace(str(src) + '/', '').replace(str(root) + '/', '')
            if output:
                print(output, end='', flush=True)
            if process.returncode or 'declaration uses ' + chr(96) + 'sorry' in output:
                raise RuntimeError(f'Check failed for {args[-1]}')
            return output
        def build(m):
            return run('-R', str(src), '-o', str(Path(tmp)/(m+'.olean')), str(src/(m+'.lean')))
        run('--version')
        passed = set()
        running = {}
        with cf.ThreadPoolExecutor(jobs) as pool:
            while len(passed) < len(modules):
                for m in modules:
                    if len(running) == jobs:
                        break
                    if m not in passed and m not in running.values() and depends[m] <= passed:
                        running[pool.submit(build,m)] = m
                if not running:
                    raise RuntimeError('Circular imports')
                for f in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
                    f.result()
                    m = running.pop(f)
                    passed.add(m)
                    print(f'Compiled {len(passed)}/{len(modules)} {m}', flush=True)
        audit = run('-R',str(root),str(root/'Audit.lean'))
        checks = re.findall(r'depends on axioms: \[([^\]]*)\]',audit)
        if len(checks) != (root/'Audit.lean').read_text().count('#print axioms'):
            raise RuntimeError('Incomplete axiom report')
        for items in checks:
            if set(re.split(r',\s*',items.strip())) - {'Classical.choice','propext','Quot.sound'}:
                raise RuntimeError(items)
        policies = root.parent / 'Tests' / 'claims'
        for name in ('classical', 'multitarget'):
            run('--run', str(policies.parent / 'ReleaseStatements.lean'),
                str(root / 'modules.txt'), str(policies / (name + '.txt')))
        run('--run',str(replay),str(root/'modules.txt'))


if __name__ == '__main__':
    verify()
