"""Run from Lean/FrodoSecurity using lake env python3 /path/to/verify.py."""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


def verify():
    root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument('--resources', action='store_true',
                        help='Check the resource proofs and their local imports only')
    parser.add_argument('--dependencies', action='store_true',
                        help='List external Lake targets for the selected proofs')
    args = parser.parse_args()
    sources = {}
    manifests = {'lean': root / 'modules.txt', 'resources': root / 'resources/modules.txt'}
    for directory, manifest in manifests.items():
        names = manifest.read_text().splitlines()
        files = {f.stem: f for f in (root / directory).glob('*.lean')}
        if len(names) != len(set(names)) or sources.keys() & files.keys():
            raise ValueError(f'Duplicate module in {directory}')
        if set(names) != set(files):
            raise ValueError(f'{directory} inventory mismatch: {sorted(set(names) ^ set(files))}')
        sources.update((m, files[m]) for m in names)
    imports = {m: set(re.findall(r'^(?:(?:public|meta) )*import +([\w.]+)', f.read_text(), re.M))
               for m, f in sources.items()}
    depends = {m: names & sources.keys() for m, names in imports.items()}
    wanted = set(sources)
    if args.resources:
        wanted = set(manifests['resources'].read_text().splitlines())
        todo = list(wanted)
        while todo:
            more = depends[todo.pop()] - wanted
            wanted.update(more)
            todo.extend(more)
    modules = [m for m in sources if m in wanted]
    if args.dependencies:
        print(*sorted(set().union(*(imports[m] for m in modules)) - sources.keys() - {"Std", "Init", "Lean"}), sep='\n')
        return
    replay = Path('../GHS25/Replay.lean')
    if not replay.is_file():
        raise FileNotFoundError('Run from Lean/FrodoSecurity with the sibling GHS25 package present.')
    jobs = max(1, int(os.environ.get('CHECK_JOBS', '3')))
    with TemporaryDirectory() as tmp:
        env = os.environ.copy()
        env['LEAN_PATH'] = tmp + os.pathsep + env['LEAN_PATH']
        def run(*args):
            process = subprocess.run(['lean','-j1',*args], env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True)
            output = process.stdout.replace(str(root) + '/', '')
            if output:
                print(output, end='', flush=True)
            if process.returncode or 'declaration uses ' + chr(96) + 'sorry' in output:
                raise RuntimeError(f'Check failed for {args[-1]}')
            return output
        def build(m):
            return run('-R', str(sources[m].parent), '-o', str(Path(tmp)/(m+'.olean')), str(sources[m]))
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
        manifest = Path(tmp) / 'modules.txt'
        manifest.write_text(''.join(m + '\n' for m in modules))
        reports = [root / 'ResourcesAudit.lean']
        if not args.resources:
            reports.append(root / 'Audit.lean')
        for report in reports:
            audit = run('-R', str(root), str(report))
            checks = re.findall(r'depends on axioms: \[([^\]]*)\]', audit)
            closed = len(re.findall(r"^'.+' does not depend on any axioms$", audit, re.M))
            if len(checks) + closed != report.read_text().count('#print axioms'):
                raise RuntimeError(f'Incomplete axiom report in {report.name}')
            for items in checks:
                if set(re.split(r',\s*', items.strip())) - {'Classical.choice','propext','Quot.sound'}:
                    raise RuntimeError(items)
        policies = root.parent / 'Tests' / 'claims'
        for name in (['resources'] if args.resources else ['classical', 'multitarget', 'resources']):
            run('--run', str(policies.parent / 'ReleaseStatements.lean'),
                str(manifest), str(policies / (name + '.txt')))
        run('--run',str(replay),str(manifest))


if __name__ == '__main__':
    verify()
