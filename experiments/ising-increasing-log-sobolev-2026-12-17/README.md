# Log-Sobolev inequality for increasing functions, Ising model without field

Question behind it: does heat-bath dynamics of every ferromagnetic Ising model without field mix within `C log n` relaxation times? See `research/ising-sweeps-gain-at-most-a-logarithm.md`, Question A.

A sufficient condition without time: for all increasing `g >= 0`,

    Ent(g^2) <= (2/λ) E(g,g),      λ = spectral gap, every vertex updated at rate 1.

Any constant in place of 2 would do. With a field it is false in general (a path with a field, visited from the end). Whether it holds without field is not known to us; these programs look for a counterexample on small graphs.

- `search.py MODE SEED MINUTES`: arbitrary graphs with at most 7 vertices. Modes: `sets` (all up-sets, n <= 5), `traj` (entropy decay from all plus), `conv` (is the entropy log-convex in time), `even`, `four` (two conditions of fourth order near constant functions), `func` (minimisation over increasing functions, n <= 4, needs scipy), `control`, `large`, `all`. All numbers are normalised so that a value below 1 is a violation. In `control`, paths with a field are included; there values below 1 may occur.
- `growth.py SEED MINUTES`: graphs made of blocks (up to 484 states) and arbitrary graphs with at most 7 vertices. `grow` is the largest value of `s a'(s)/a(s)`, where `a(s)` is the mean of the slowest eigenfunction in a field of strength `s`. If it is bounded by an absolute constant, the slowest eigenfunction `φ` satisfies `φ(+) <= n^C Σ_w <φ, σ_w>`.

No violation on small graphs is a hint and no proof. A violation counts only after it has been computed again with high precision.

Status 2026-12-17: programs written, not run yet.
