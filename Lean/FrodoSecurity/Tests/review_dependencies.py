#!/usr/bin/env python3
"""Find conservative private-leaf deletion *candidates*, not an automatic DCE pass.

From FrodoSecurity, use --inventory to check source coverage alone, or supply
the TSV from `lake env lean Tests/DeclarationDependencies.lean` to do both.
A candidate must have no elaborated users outside its own generated family,
be a top-level private declaration with a recorded source range and no
attribute, and have no source reference outside that range (including tests
and `open private`). Review the declarations and rebuild before removing any.
"""

import argparse
import collections
import csv
import os
import re
from pathlib import Path

IDENT = re.compile(r"[\w'₀-₉]+")
PRIVATE = re.compile(r"private\s+(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([^\s:{(\[]+)")


def blank_comments(text):
    """Blank nested Lean comments without changing offsets or line breaks."""
    token = re.compile(r'/\-|\-/|--|"(?:\\.|[^"\\])*"')
    chars = list(text)
    pos = depth = start = 0
    while match := token.search(text, pos):
        part = match[0]
        if part == '/-':
            if depth == 0:
                start = match.start()
            depth += 1
            pos = match.end()
        elif part == '-/' and depth:
            depth -= 1
            pos = match.end()
            if depth == 0:
                chars[start:pos] = ['\n' if c == '\n' else ' ' for c in text[start:pos]]
        elif depth:
            # Quotes and line-comment markers inside block comments do not hide nested delimiters.
            pos = match.start() + 1
        elif part == '--':
            pos = text.find('\n', match.end())
            if pos == -1:
                pos = len(text)
            chars[match.start():pos] = ' ' * (pos - match.start())
        else:
            pos = match.end()
    if depth:
        raise ValueError('unterminated block comment')
    return ''.join(chars)


def check_modules(label, entries, expected):
    counts = collections.Counter(entries)
    errors = []
    for message, names in (
        ('duplicates', {name for name, n in counts.items() if n > 1}),
        ('missing', expected - counts.keys()),
        ('unexpected', counts.keys() - expected),
    ):
        if names:
            errors.append(f"{message}: {', '.join(sorted(names))}")
    if errors:
        raise ValueError(f"{label}: {'; '.join(errors)}")


def inventories(root):
    """Compare both explicit audits with sources on disk, excluding Lake caches."""
    paths = {}
    tests = []
    for base in (root, root.parent / 'FactoredFrodo', root.parent / 'VCVioCore'):
        for directory, dirs, files in os.walk(base):
            dirs[:] = [d for d in dirs if not d.startswith('.')]
            for file in files:
                if not file.endswith('.lean'):
                    continue
                path = Path(directory) / file
                parts = path.relative_to(base).with_suffix('').parts
                if parts[0] == 'Tests':
                    tests.append(path)
                    continue
                name = '.'.join(parts)
                if name in paths:
                    raise ValueError(f'duplicate module {name}: {paths[name]} and {path}')
                paths[name] = path

    # Selector.lean is the audit entry point, outside both lists of audited modules.
    selector = root / 'Selector.lean'
    selected = {name for name in paths if name.startswith('Selector.')}
    manifest = root.parent / 'GHS25/selector-modules.txt'
    check_modules(manifest, manifest.read_text().splitlines(), selected)
    imports = re.findall(r'(?m)^import[ \t]+(Selector\.[\w.]+)[ \t]*$',
                         blank_comments(selector.read_text()))
    check_modules(selector, imports, selected)
    audit = root / 'Tests/AuditAllDeclarations.lean'
    names = re.findall(r'(?m)^\s+`([\w.]+)[,\]]', blank_comments(audit.read_text()))
    check_modules(audit, names, paths.keys() - selected - {'Selector'})
    return paths, sorted(tests)


def candidates(root, tsv, paths, tests):
    users = collections.defaultdict(set)
    with tsv.open(newline='') as f:
        reader = csv.DictReader(f, delimiter='\t')
        required = {'declaration', 'module', 'visibility', 'kind', 'start', 'end', 'dependencies'}
        if not required.issubset(reader.fieldnames or []):
            raise ValueError(f'{tsv}: expected the declaration dependency TSV')
        rows = list(reader)
    # Import-only modules may have no declarations. Reject older, selector-free exports.
    if not any(row['module'].startswith('Selector.') for row in rows):
        raise ValueError(f'{tsv}: missing Selector declarations, regenerate the dependency TSV')
    names = {row['declaration'] for row in rows}
    if len(names) != len(rows):
        raise ValueError(f'{tsv}: duplicate declaration records')
    for row in rows:
        if row['module'] not in paths:
            raise ValueError(f"{tsv}: unknown module {row['module']}")
        for dependency in row['dependencies'].split():
            if dependency not in names:
                raise ValueError(f'{tsv}: missing dependency {dependency}')
            users[dependency].add(row['declaration'])
    source = {p: blank_comments(p.read_text()).splitlines() for p in [*paths.values(), *tests]}
    words = {p: collections.Counter(IDENT.findall('\n'.join(lines))) for p, lines in source.items()}
    for row in rows:
        name = row['declaration']
        if row['visibility'] != 'private' or row['kind'] not in {'definition', 'theorem'}:
            continue
        if any(user != name and not user.startswith(name + '.') for user in users[name]):
            continue
        a,b = int(row['start']),int(row['end'])
        if not a or a > b:
            continue
        file = paths[row['module']]
        lines = source[file]
        block = '\n'.join(lines[a-1:b])
        # Only unadorned top-level commands. Accurate named-command boundary comes from Lean.
        m = PRIVATE.match(block)
        if not m:
            continue
        short = m[1]
        if short != name.split('.')[-1] or not IDENT.fullmatch(short):
            continue
        if a > 1 and lines[a-2].strip().startswith(('@[', 'local attribute', 'set_option', 'open ', 'omit ', 'include ')):
            continue
        if words[file][short] != len(re.findall(rf"(?<![\w']){re.escape(short)}(?![\w'])", block)):
            continue
        # Outside the defining file a private name needs an explicit private alias or qualified name.
        # This test also conservatively catches temporary exported aliases and quoted full names.
        if any(p != file and words[p][short] and any(
            ('open private' in l or '_private.' in l) for l in text) and
            (row['module'] in '\n'.join(text) or name in '\n'.join(text)) for p,text in source.items()):
            continue
        yield (row['module'], a, b, short, str(file.relative_to(root.parent)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--inventory', action='store_true', help='check module lists without a TSV')
    mode.add_argument('tsv', nargs='?', type=Path, help='declaration dependency export')
    parser.add_argument('--modules-out', type=Path,
                        help='write all validated library module names for kernel replay')
    args = parser.parse_args()
    root = Path.cwd().resolve()
    try:
        paths, tests = inventories(root)
        if args.modules_out:
            args.modules_out.write_text(''.join(f'{m}\n' for m in sorted(paths)))
        if args.inventory:
            selected = sum(name.startswith('Selector.') for name in paths)
            print(f'{len(paths)} library files: {len(paths) - selected - 1} ordinary modules, '
                  f'{selected} selector modules, and Selector.lean. {len(tests)} test files.')
        else:
            for module, a, b, name, path in sorted(candidates(root, args.tsv, paths, tests)):
                print(f'{module}\t{a}\t{b}\t{name}\t{path}')
    except (OSError, ValueError) as error:
        parser.error(str(error))
