#!/usr/bin/env python3
"""The strict rules of the kernel audit for the statements in Palomar/.

    audit_palomar.py       after `lake build` and `lake build Audit`; it builds the modules that
                           `lake build` leaves out

`scripts/Audit.lean` reads the library GroupApproximation only.  The theorems that the
Comparator configurations in Palomar/ select are proved in modules of their own, so they
are read here, one module after the other, because two of them may declare the same name.
The names come from the configurations: a new pair is under the rules as soon as it exists.
Every rule holds without exception, also those that `Audit.lean` only counts for lemmas.
The configurations that `check_palomar_submission.py` calls pending are left out: their
theorems still carry a hypothesis and say so.

The packages in palomar-packages/ are Lean projects of their own, with another version of
Lean, and this environment cannot load them.  Their builds check axioms and statements.
Here the premises in brackets (`[Fact p.Prime]`, `[Nonempty X]`) of their statement files
are printed and counted, so that a reader sees them; that never fails the run.
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from check_palomar_submission import PALOMAR_PENDING_CONFIGS  # noqa: E402

DRIVER = """import {module}
import Audit.Scan
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names : Array Name := #[{names}]
  for n in names do
    unless env.contains n do throwError "{module} does not declare {{n}}"
  let findings ← liftTermElabM <| Audit.declScan env names
  let findings := findings ++
    Audit.axiomScan env names [``propext, ``Classical.choice, ``Quot.sound]
  for f in findings do logError m!"[{{f.tag}}] {{f.decl}}: {{f.detail}}"
"""
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
PREMISE = re.compile(r"\[\s*(?:[^\[\]:]+:\s*)?(?:Fact|Nonempty|Inhabited)\b[^\[\]]*\]")


def load(config: Path) -> dict:
    return json.loads(config.read_text(encoding="utf-8"))


def pairs() -> bool:
    ok, read = True, 0
    for config in sorted((ROOT / "Palomar").glob("comparator*.json")):
        name = config.relative_to(ROOT).as_posix()
        if name in PALOMAR_PENDING_CONFIGS:
            print(f"{name}: pending, not read")
            continue
        data = load(config)
        module, names = data["solution_module"], data["theorem_names"]
        build = subprocess.run(["lake", "build", module], cwd=ROOT, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if build.returncode:
            ok = False
            print(f"::error::[palomar] {name}: {module} does not build")
            print(build.stdout[-6000:])
            continue
        with tempfile.TemporaryDirectory() as folder:
            driver = Path(folder) / "Driver.lean"
            driver.write_text(DRIVER.format(module=module, names=", ".join("`" + n for n in names)),
                              encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", str(driver)], cwd=ROOT, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            ok = False
            print(f"::error::[palomar] {name}: a compared statement breaks a rule of the audit")
            print(run.stdout[:6000])
        else:
            read += len(names)
            print(f"{name}: {len(names)} compared statements, no finding")
    print(f"Palomar/: {read} compared statements are under the strict rules")
    return ok


def packages() -> None:
    folder, hits, read = ROOT / "palomar-packages", 0, 0
    for config in sorted(folder.rglob("comparator*.json")):
        path = config.parent / (load(config)["challenge_module"].replace(".", "/") + ".lean")
        if not path.is_file():
            print(f"{config.relative_to(ROOT)}: its statement file does not exist")
            continue
        read += 1
        text = COMMENT.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), path.read_text(encoding="utf-8"))
        for m in PREMISE.finditer(text):
            hits += 1
            print(f"{path.relative_to(ROOT)}:{text.count(chr(10), 0, m.start()) + 1}: {m[0]}")
    print(f"palomar-packages/: {hits} premises in brackets in {read} statement files, only counted")


if __name__ == "__main__":
    good = pairs()
    packages()
    sys.exit(0 if good else 1)
