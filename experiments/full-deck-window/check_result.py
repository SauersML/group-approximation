"""python3 check_result.py result.txt   Applies addition-1.md to the output of the run that counts, separately from the word of the program:
each degree from 5 to 64 occurs exactly once, says "passes", and its printed smallest margin is at least 0.00001."""
import re, sys
from decimal import Decimal
rows = [re.match(r"d\s+(\d+) (\S+)\s+smallest margin (-?\d+\.\d+) at v = (\d+\.\d+)", x) for x in open(sys.argv[1]) if x.startswith("d ")]
if None in rows: sys.exit("FAILS: a line cannot be read (or h does not reach 2 l2)")
rows = [(int(m[1]), m[2], Decimal(m[3]), m[4]) for m in rows]
for d, word, margin, v in rows: print(d, word, margin, "at v =", v, "" if word == "passes" and margin >= Decimal("0.00001") else "  <-- FAILS")
ok = sorted(r[0] for r in rows) == list(range(5, 65)) and all(r[1] == "passes" and r[2] >= Decimal("0.00001") for r in rows)
if rows: low = min(rows, key=lambda r: r[2]); print("smallest margin of all:", low[2], "at d =", low[0], ", v =", low[3])
print("PASSES, with addition-1.md" if ok else "FAILS"); sys.exit(0 if ok else 1)
