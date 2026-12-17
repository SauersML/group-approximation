"""Negative control for exact6.py: the glass side is made 2 % larger, so the inequality is false near u = 0 on every graph. Every graph must say NEGATIVE."""
import os
import sys

p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exact6.py")
s = open(p).read()
a = "P = M * at(A, 2 * k, 2) * den - at(B, 2 * k, 2) * top"
assert s.count(a) == 1
s = s.replace(a, "P = 100 * M * at(A, 2 * k, 2) * den - 102 * at(B, 2 * k, 2) * top").replace("b = 2 * bound", "b = 8 + 2 * bound").replace("//1 // 2".replace("//1", "// 1"), "// 1 // 2")
s = s.replace('print("NEGATIVE", ed, neg, flush=True)', "pass")
sys.argv = ["exact6.py", sys.argv[1], os.devnull, "60"]
exec(compile(s, "control", "exec"), {"__name__": "control"})
