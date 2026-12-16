#!/usr/bin/env python3
"""Gate the one-sided-transport ledger against the Lean development.

This is `scripts/check_mf_radical_ledger.py` pointed at
`metadata/ONESIDED_TRANSPORT_LEDGER.md` and
`GroupApproximation/Endpoint/OneSidedTransportAudit.lean`, with one extra
failure mode that the MF-radical package does not need: this manuscript is
still being edited, so a numbered statement can appear in the `.tex` without
anyone noticing that no row covers it.

Four failure modes are checked, all of them silent otherwise:

1. the ledger names a declaration that does not exist (a rename, or a row that
   was aspirational when written);
2. the ledger names a declaration that the audit does not print, so nothing
   checks its axiom closure or its zero-input status;
3. the audit prints a closed endpoint that the ledger does not list, so the
   advertised surface is larger than the ledger admits;
4. the manuscript carries a `\\label` that no row mentions, so a printed
   statement has no ledger entry at all.

A `MISSING` row is the ledger's way of saying that a printed statement has no
proof.  Such a row still names its intended target, and two things are checked
about it: the audit must not print that name under either macro, and the name
must not have become a `theorem`.  Either would mean the row is stale in the
direction that flatters the development.

This is a lexical check, like the other manuscript gates: it resolves names
against `lean_decls.build_index`, which tracks the namespace stack rather than
elaborating.  That is enough for the failures it guards against.
"""

from __future__ import annotations

import re
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lean_decls import DECL_RE, _strip_block_comments, build_index, index_file  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parent.parent
LEDGER = REPO_ROOT / "metadata" / "ONESIDED_TRANSPORT_LEDGER.md"
AUDIT = REPO_ROOT / "GroupApproximation" / "Endpoint" / "OneSidedTransportAudit.lean"
MANUSCRIPT = REPO_ROOT / "non_mf_groups_exist.tex"

ROW_RE = re.compile(r"^\|(?P<paper>[^|]+)\|\s*`(?P<decl>[^`]+)`\s*\|(?P<status>[^|]+)\|\s*$")
AUDIT_RE = re.compile(r"^#audit_closed_axioms\s+(?P<decl>\S+)\s*$")
AUDIT_OPEN_RE = re.compile(r"^#audit_axioms\s+(?P<decl>\S+)\s*$")
AUDIT_MACROS = ("#audit_closed_axioms", "#audit_axioms")
DECL_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
LABEL_RE = re.compile(r"\\label\{(?P<label>[^}]+)\}")

STATUSES = ("closed", "conditional", "MISSING")

# Section labels are cross-reference anchors, not printed statements.
LABEL_SKIP_PREFIXES = ("sec:", "fig:", "tab:")


def ledger_rows() -> list[tuple[str, str, str]]:
    if not LEDGER.exists():
        raise SystemExit(f"missing ledger: {LEDGER}")
    text = LEDGER.read_text(encoding="utf-8")
    try:
        body = text.split("<!-- LEDGER-ROWS -->", 1)[1].split("<!-- END-LEDGER-ROWS -->", 1)[0]
    except IndexError:
        raise SystemExit("ledger is missing its LEDGER-ROWS markers")
    rows = []
    for line in body.splitlines():
        m = ROW_RE.match(line.strip())
        if m:
            rows.append(
                (m.group("paper").strip(), m.group("decl").strip(), m.group("status").strip())
            )
    return rows


def audited_decls() -> tuple[list[str], list[str], list[str]]:
    """Declarations printed by the audit, split by which macro prints them.

    The first list is the closed endpoints (`#audit_closed_axioms`, which also
    rejects a leading binder); the second is those printed with the weaker
    `#audit_axioms`, which permits a displayed hypothesis or a statement over
    caller-supplied data.  The third is macro invocations this scanner could
    not read, which are a failure rather than a skip -- see below.

    ## Why an unreadable macro line is a failure

    `AUDIT_RE` requires the declaration on the SAME line as the macro.  Lean
    does not: `#audit_closed_axioms` followed by the name on a continuation
    line elaborates identically, and so does a line carrying a trailing `--`
    comment.  Both were silently skipped, and a skip is not neutral here.  A
    name the scanner cannot see is absent from `closed`, so check 3 -- "the
    audit prints a closed endpoint the ledger does not list" -- stops firing
    for it, and an unrowed endpoint passes the gate.  That is silent
    under-enforcement in the strictest direction this gate has.

    (The mirror direction fails loudly and always did: a `closed` row whose
    name the scanner cannot see reports "not printed by
    #audit_closed_axioms".  Only the audit-to-ledger direction was blind.)

    Block comments are stripped first, so a macro name quoted inside a module
    docstring is not mistaken for an invocation.
    """
    if not AUDIT.exists():
        raise SystemExit(f"missing audit file: {AUDIT}")
    closed, opened, malformed = [], [], []
    text = _strip_block_comments(AUDIT.read_text(encoding="utf-8"))
    for number, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        macro = next((m for m in AUDIT_MACROS if line.startswith(m)), None)
        if macro is None:
            continue
        rest = line[len(macro):]
        if rest and not rest[0].isspace():
            # `#audit_axiomsFoo` is a different token, not this macro.
            continue
        rest = rest.split("--", 1)[0].strip()
        tokens = rest.split()
        if len(tokens) != 1 or DECL_TOKEN_RE.fullmatch(tokens[0]) is None:
            malformed.append(
                f"{AUDIT.relative_to(REPO_ROOT)}:{number}: `{macro}` names "
                f"{'no declaration' if not tokens else str(len(tokens)) + ' tokens'}"
                f" on its own line, so this scanner cannot see what it audits;"
                f" put exactly one declaration on the same line as the macro"
            )
            continue
        (closed if macro == "#audit_closed_axioms" else opened).append(tokens[0])
    return closed, opened, malformed


def manuscript_labels() -> list[str]:
    if not MANUSCRIPT.exists():
        raise SystemExit(f"missing manuscript: {MANUSCRIPT}")
    text = MANUSCRIPT.read_text(encoding="utf-8")
    labels = []
    for m in LABEL_RE.finditer(text):
        label = m.group("label")
        if label.startswith(LABEL_SKIP_PREFIXES):
            continue
        if label not in labels:
            labels.append(label)
    return labels


def declaration_keyword(name: str, path: Path) -> str | None:
    """The keyword introducing `name` in `path`, or `None` if not found.

    `lean_decls.build_index` records where a declaration lives but not how it
    was introduced.  A `MISSING` row needs the difference: its target is
    allowed to exist as a `def ... : Prop`, and is not allowed to be a
    `theorem`, which would mean the row is stale.
    """
    tail = name.rsplit(".", 1)[-1]
    text = _strip_block_comments(path.read_text(encoding="utf-8"))
    for raw in text.splitlines():
        line = raw.split("--", 1)[0].rstrip()
        if not line or line[0].isspace():
            continue
        m = DECL_RE.match(line)
        if m and m.group("name") == tail:
            return m.group("kw")
    return None


# ---------------------------------------------------------------------------
# Check 5: a `closed` row must not rest on an unproved named proposition.
#
# `#audit_closed_axioms` inspects the HEAD of the elaborated type, so it
# rejects `theorem foo : Hypothesis -> Conclusion` but accepts
# `theorem foo : NamedProp` even when `NamedProp` unfolds to an implication.
# That is by design -- the manuscript's own quantifiers have to live inside a
# named `Prop` for the gate to accept a universally quantified theorem at all --
# but it means the macro cannot tell "quantified over manuscript data" from
# "carrying an undischarged input".
#
# What CAN be checked lexically is the thing that actually goes wrong: a closed
# row whose proposition mentions another named proposition that nothing in the
# development proves.  An unproved `def ... : Prop` is exactly how an open input
# gets a name (`NormalRootDetection`, `PropositionSimple`), so a closed row
# quoting one is a closed row resting on an assumption.
# ---------------------------------------------------------------------------

PROP_DEF_RE = re.compile(r"^def\s+(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)\s*:\s*Prop\s*:=")
PROVES_RE = re.compile(
    r"^(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_'.]*\s*:\s*(?P<prop>[A-Za-z_][A-Za-z0-9_'.]*)"
    r"(?:\.\{[^}]*\})?\s*:="
)
SCAN_DIRS = ("Manuscript", "Leavitt", "Analysis", "Kazhdan", "Criterion", "Sofic", "Endpoint")


def _prop_universe(root: Path, names) -> tuple[dict[str, str], set[str]]:
    """Named `Prop` definitions in the development, and which of them are proved.

    Returned as (body by short name, set of short names carrying a theorem).
    A `Prop` proved in a namespace the ledger does not spell is still proved;
    matching on the short name is deliberate, because over-matching here can
    only make the gate more permissive, never wrongly fail a row.

    A theorem may also write the proposition with its namespace
    (`theorem foo : Bar.NamedProp`).  It counts for `NamedProp` if a declaration
    of exactly that dotted name is among `names`, the full names of the
    development; a wrong or misspelled namespace proves nothing.
    """
    dotted = {n.split(".", i)[-1] for n in names for i in range(n.count(".") + 1)}
    bodies: dict[str, str] = {}
    proved: set[str] = set()

    def prove(written: str) -> None:
        if "." not in written:
            proved.add(written)
        elif written in dotted:
            proved.add(written.rsplit(".", 1)[-1])

    for d in SCAN_DIRS:
        base = root / "GroupApproximation" / d
        if not base.is_dir():
            continue
        for path in base.rglob("*.lean"):
            text = _strip_block_comments(path.read_text(encoding="utf-8"))
            lines = text.splitlines()
            for i, raw in enumerate(lines):
                line = raw.split("--", 1)[0].rstrip()
                if not line or line[0].isspace():
                    continue
                m = PROP_DEF_RE.match(line)
                if m:
                    body: list[str] = []
                    for cont in lines[i + 1 :]:
                        if cont and not cont[0].isspace():
                            break
                        body.append(cont)
                    bodies[m.group("name")] = "\n".join(body)
                    continue
                pm = PROVES_RE.match(line)
                if pm:
                    prove(pm.group("prop"))
                    continue
                # `theorem foo :\n    NamedProp := by` -- the type on its own line.
                if re.match(r"^(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_'.]*\s*:\s*$", line):
                    if i + 1 < len(lines):
                        nxt = lines[i + 1].strip()
                        nm = re.match(r"^([A-Za-z_][A-Za-z0-9_'.]*)(?:\.\{[^}]*\})?\s*:=", nxt)
                        if nm:
                            prove(nm.group(1))
    return bodies, proved


def unproved_props_cited(decl: str, index, bodies, proved) -> list[str]:
    """Named propositions cited by `decl`'s statement that nothing proves."""
    path = index.get(decl)
    if path is None:
        return []
    tail = decl.rsplit(".", 1)[-1]
    text = _strip_block_comments(path.read_text(encoding="utf-8"))
    lines = text.splitlines()
    stated: str | None = None
    for i, raw in enumerate(lines):
        line = raw.split("--", 1)[0].rstrip()
        if not line or line[0].isspace():
            continue
        m = DECL_RE.match(line)
        if not m or m.group("name") != tail:
            continue
        chunk = line
        for cont in lines[i + 1 :]:
            if cont and not cont[0].isspace():
                break
            chunk += "\n" + cont
        after = chunk.split(":", 1)[1] if ":" in chunk else ""
        stated = after.split(":=", 1)[0]
        break
    if stated is None:
        return []
    names = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", stated))
    seen: set[str] = set()
    bad: list[str] = []
    queue = [n.rsplit(".", 1)[-1] for n in names]
    while queue:
        n = queue.pop()
        if n in seen or n not in bodies:
            continue
        seen.add(n)
        if n not in proved:
            bad.append(n)
        queue.extend(
            x.rsplit(".", 1)[-1]
            for x in re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", bodies[n])
        )
    return sorted(bad)


def _self_test() -> None:
    """A proved proposition is recognised under both spellings, and nothing else is.

    Each case is one theorem line; the row under test cites `Named`, and the
    result must be empty exactly when that line proves `Real.Space.Named`.
    """
    definition = "namespace Real.Space\ndef Named : Prop :=\n  True\nend Real.Space\n"
    cases = [
        ("theorem t : Named := trivial", []),
        ("theorem t : Space.Named := trivial", []),
        ("theorem t : Real.Space.Named := trivial", []),
        ("theorem t :\n    Space.Named := trivial", []),
        ("", ["Named"]),
        ("theorem t : Naned := trivial", ["Named"]),
        ("theorem t : Space.Naned := trivial", ["Named"]),
        ("theorem t : Spice.Named := trivial", ["Named"]),
        ("theorem t : Other.Named := trivial", ["Named"]),
        ("theorem t :\n    Other.Named := trivial", ["Named"]),
        ("theorem t (h : Space.Named) : True := trivial", ["Named"]),
        ("def t : Prop := Space.Named", ["Named"]),
    ]
    for line, expected in cases:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "GroupApproximation" / "Endpoint" / "Test.lean"
            path.parent.mkdir(parents=True)
            path.write_text(
                f"{definition}{line}\ntheorem row : Named ∧ True := both\n", encoding="utf-8"
            )
            index = index_file(path)
            found = unproved_props_cited("row", index, *_prop_universe(Path(tmp), index))
            if found != expected:
                raise SystemExit(f"self-test: {line!r}: expected {expected}, found {found}")


def main() -> int:
    _self_test()
    rows = ledger_rows()
    if not rows:
        print("one-sided-transport ledger: no rows found", file=sys.stderr)
        return 1

    index = build_index()
    closed, opened, malformed = audited_decls()
    prop_bodies, proved_props = _prop_universe(REPO_ROOT, index)
    failures: list[str] = list(malformed)

    for paper, decl, status in rows:
        if status not in STATUSES:
            failures.append(
                f"row '{paper}': status '{status}' is not one of {', '.join(STATUSES)}"
            )
            continue

        if status == "MISSING":
            # The row asserts that nothing proves this statement.  The audit
            # must not advertise the name, and the name must not have quietly
            # become a proof.
            if decl in closed or decl in opened:
                failures.append(
                    f"row '{paper}': marked MISSING, but '{decl}' is printed in "
                    f"{AUDIT.relative_to(REPO_ROOT)}"
                )
            path = index.get(decl)
            if path is not None:
                kw = declaration_keyword(decl, path)
                if kw in ("theorem", "lemma"):
                    failures.append(
                        f"row '{paper}': marked MISSING, but '{decl}' is a {kw} in "
                        f"{path.relative_to(REPO_ROOT)}; the row is stale"
                    )
            continue

        if decl not in index:
            failures.append(f"row '{paper}': declaration '{decl}' does not exist")

        if status == "closed":
            bad = unproved_props_cited(decl, index, prop_bodies, proved_props)
            if bad:
                failures.append(
                    f"row '{paper}': claimed closed, but its statement rests on "
                    f"unproved named proposition(s) {', '.join(bad)}"
                )
            if decl not in closed:
                failures.append(
                    f"row '{paper}': claimed closed, but '{decl}' is not printed by "
                    f"#audit_closed_axioms in {AUDIT.relative_to(REPO_ROOT)}"
                )
        else:
            # A conditional row must be printed with the weaker macro AND must
            # not be printed with the closed one: a statement that passes the
            # binder check is not conditional, and calling it conditional in
            # the ledger would understate what is proved.
            if decl not in opened:
                failures.append(
                    f"row '{paper}': claimed conditional, but '{decl}' is not printed by "
                    f"#audit_axioms in {AUDIT.relative_to(REPO_ROOT)}"
                )
            if decl in closed:
                failures.append(
                    f"row '{paper}': claimed conditional, but '{decl}' passes "
                    f"#audit_closed_axioms, so it is closed"
                )

    listed = {decl for _, decl, _ in rows}
    for decl in closed:
        if decl not in listed:
            failures.append(
                f"audit prints closed endpoint '{decl}' but the ledger does not list it"
            )

    # A label counts as covered only when a row quotes it as a whole token.
    # Substring matching would let `eq:moved-markX` cover `eq:moved-mark`.
    covered = {
        token for paper, _, _ in rows for token in re.findall(r"`([^`]+)`", paper)
    }
    for label in manuscript_labels():
        if label not in covered:
            failures.append(
                f"manuscript label '{label}' has no row in "
                f"{LEDGER.relative_to(REPO_ROOT)}"
            )

    if failures:
        print("one-sided-transport ledger: FAIL", file=sys.stderr)
        for f in failures:
            print(f"  - {f}", file=sys.stderr)
        return 1

    counts = {status: sum(1 for _, _, st in rows if st == status) for status in STATUSES}
    missing = [paper for paper, _, st in rows if st == "MISSING"]
    print(
        f"one-sided-transport ledger: OK ({len(rows)} rows audited: "
        f"{counts['closed']} closed, {counts['conditional']} conditional, "
        f"{counts['MISSING']} MISSING)"
    )
    for paper in missing:
        print(f"  MISSING: {paper}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
