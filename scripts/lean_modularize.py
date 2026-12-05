#!/usr/bin/env python3
"""Convert the Collatz.* import closure of the given modules to the Lean module system.

usage: lean_modularize.py [--check] MODULE...

Every `Collatz.*` file in the import closure of MODULE... that does not start with `module` yet is
rewritten mechanically: a `module` header, each `import X` becomes `public import X`, and the rest
of the file is wrapped in `@[expose] public section` (every declaration public, every definition
body exposed, so importers see exactly what a non-module import showed them; theorem bodies stay in
the private part of the olean, which only the kernel replay needs). Already converted files are
left alone, so the script is idempotent and can be rerun after a new checker is added (e.g.
`lean_modularize.py Collatz.LongStopAL5`). With --check nothing is written; the exit status is 1
if some file of the closure is not a module yet.

The AL pipeline (scripts/gen_al.py --form module) needs its library closure in module form: a
`module` may only import modules.
"""
import os
import sys


def path(m):
    return m.replace(".", "/") + ".lean"


def imports(lines):
    return [l.split()[-1] for l in lines if l.startswith(("import ", "public import "))]


def main():
    args = sys.argv[1:]
    check = "--check" in args
    roots = [a for a in args if not a.startswith("--")]
    if not roots:
        sys.exit(__doc__)
    seen, todo, stack = set(), [], list(roots)
    while stack:
        m = stack.pop()
        if m in seen or not m.startswith("Collatz.") and m != "Collatz":
            continue
        seen.add(m)
        lines = open(path(m)).read().split("\n")
        if not (lines and lines[0].strip() == "module"):
            todo.append(m)
        stack.extend(imports(lines))
    for m in sorted(todo):
        if check:
            print(f"not a module: {m}")
            continue
        lines = open(path(m)).read().split("\n")
        last = max((i for i, l in enumerate(lines) if l.startswith("import ")), default=-1)
        head = ["public " + l if l.startswith("import ") else l for l in lines[:last + 1]]
        out = ["module", ""] + head + ["", "@[expose] public section", ""] + lines[last + 1:]
        with open(path(m), "w") as f:
            f.write("\n".join(out))
        print(f"converted {m}")
    print(f"{len(seen)} modules in the closure, {len(todo)} "
          f"{'not converted' if check else 'converted'}", file=sys.stderr)
    sys.exit(1 if check and todo else 0)


if __name__ == "__main__":
    main()
