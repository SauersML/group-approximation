#!/usr/bin/env python3
"""Builds the files under GroupApproximation/ that GroupApproximation.lean does not reach.

    unimported_build.py I N OUT     the I-th of N parts, I = 0 ... N-1; results in OUT/

`lake build` never compiles these files, so nobody knows which of them still
work.  The parts are unions of connected pieces of the import graph, so no two
machines compile the same file.  The settings are those of the library, warnings
are errors.  A file that fails is built once more with warnings allowed, only to
reach the files behind it; the first, strict result is the one that counts.
OUT/result-I.tsv has one line for each file: module, result, seconds.
"""
import collections, os, re, subprocess, sys, time

ROOT = "GroupApproximation"
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)
STATUS = re.compile(r"^(✔|⚠|ℹ|✖) \[\d+/\d+\] (?:Built|Building|Replayed|Replaying|Ran|Running) (\S+?)(?::\w+)?(?: \((\d+(?:\.\d+)?)(ms|s)\))?$")


def main() -> None:
    part, parts, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    os.makedirs(out, exist_ok=True)
    text = {ROOT: open(ROOT + ".lean", encoding="utf-8").read()}
    for folder, _, names in os.walk(ROOT):
        for name in names:
            if name.endswith(".lean"):
                path = os.path.join(folder, name)
                text[path[:-5].replace("/", ".")] = open(path, encoding="utf-8").read()
    imports = {m: [x for x in IMPORT.findall(t) if x in text] for m, t in text.items()}
    reached, todo = set(), [ROOT]
    while todo:
        m = todo.pop()
        if m not in reached:
            reached.add(m)
            todo += imports[m]
    left = sorted(set(text) - reached)
    parent = {m: m for m in left}

    def find(m):
        while parent[m] != m:
            parent[m] = parent[parent[m]]
            m = parent[m]
        return m

    for m in left:
        for x in imports[m]:
            if x in parent:
                parent[find(x)] = find(m)
    pieces = collections.defaultdict(list)
    for m in left:
        pieces[find(m)].append(m)
    weight = lambda ms: sum(text[m].count("\n") for m in ms)
    bins = [[] for _ in range(parts)]
    for piece in sorted(pieces.values(), key=lambda ms: (-weight(ms), ms[0])):
        min(bins, key=weight).extend(piece)
    mine = sorted(bins[part])
    print(f"{len(left)} files are not reached; part {part} has {len(mine)}, {weight(mine)} lines", flush=True)
    result = {m: ("not reached", "") for m in mine}
    end = time.time() + 4.9 * 3600
    for turn, limit in enumerate((4.0 * 3600, 3600, 1800)):
        limit = min(limit, end - time.time())
        want = [m for m in mine if result[m][0] in ("not reached", "fails")] if turn else mine
        if limit < 60 or not want:
            break
        log = os.path.join(out, f"log-{part}-{turn}.txt")
        with open(log, "w", encoding="utf-8") as f:
            code = subprocess.run(["timeout", "-k", "30", str(int(limit)), "lake", "build", *want], stdout=f, stderr=subprocess.STDOUT).returncode
        failed = []
        for line in open(log, encoding="utf-8", errors="replace"):
            hit = STATUS.match(line.rstrip())
            if not hit or hit[2] not in result:
                continue
            m, bad, secs = hit[2], hit[1] == "✖", (hit[3] or "") + (hit[4] or "")
            if bad:
                failed.append(m)
            if result[m][0] == "not reached":
                name = "fails" if bad else "builds"
                result[m] = (name if turn == 0 else name + ", behind a file that fails", secs)
        print(f"turn {turn}: exit {code}, {len(failed)} fail", collections.Counter(r[0] for r in result.values()), flush=True)
        for m in failed:      # once more with warnings allowed, on the line of the last import
            path = m.replace(".", "/") + ".lean"
            last = list(IMPORT.finditer(text[m]))[-1:]
            if last:
                stop = text[m].index("\n", last[0].end())
                open(path, "w", encoding="utf-8").write(text[m][:stop] + " set_option warningAsError false" + text[m][stop:])
        if not failed:
            break
    with open(os.path.join(out, f"result-{part}.tsv"), "w", encoding="utf-8") as f:
        for m in mine:
            f.write("\t".join((m, *result[m])) + "\n")


main()
