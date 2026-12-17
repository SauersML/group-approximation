# Ising models with a fixed order of updates: a search on small graphs

Six programs, 17 December 2026, and the output of three of them. They need `numpy`, the last one also `mpmath`, and print what they find. Before, they stood only on two side branches.

Take a ferromagnetic Ising model without a field on 3 to 7 vertices, and renew the spins one at a time by the heat-bath rule, in a
fixed order. Let `F(x)` be the expected value of one spin at the end, if the start is `x`. The programs look for couplings and
orders that make certain quotients large. All of them compare `F` with the correlations in equilibrium between the start and the spin.

- `search-0.py`: the oldest one, in two parts. Output: `output-0.txt`.
  - Hitting times on the complete bipartite graph with `m` vertices on each side, `n = 2m`, all couplings equal to `β`: the time from
    all plus to all minus, in single updates, when whole sides are renewed in turn, divided by the time with a random vertex at each step.
    For odd `m` the quotient grows about like `n`: at `β = 2` it is 0.126 `n` at `m = 15`, and still falls slowly in proportion to `n`.
    For even `m` it grows about like the square root of `n`, near 0.24 times it. Computed up to `m = 16` for `β = 2` and `m = 23` for
    `β = 1`; not proved.
  - The first search for the effect of a single flip and for the start "all plus". For sequences of updates on 6 vertices a single flip
    counts up to 1.405 times as much as in equilibrium.
- `search-1.py`: the effect of a single flip; the value of `F` at the start "all plus", divided by the sum of the correlations; the
  effect of one spin when some others are fixed to plus; the joint third-order correlation of `F` with two spins, in a field. It prints one example in which a single flip
  counts for more than in equilibrium. The last part compares with updates at random times.
- `search-2.py`: a later version, with other quotients, and with groups of spins that are set to the same value at the start.
- `search-3.py`: a search on ten connected graphs with all couplings between 0.15 and 2, away from the trivial equalities. For
  sequences of updates no quotient came out above 1. For updates at random times, and for the slowest mode of that process, it printed ten
  values above 1. `search-5.py` checked them. Output: `output-3.txt`.
- `search-4.py`: it recomputes known examples from their printed values, and tests a third inequality, for a start in equilibrium
  given that some spins are plus. It found no violation. But it also counted the case of no given spin, where both sides are equal,
  so this search had no direction.
- `search-5.py`: three parts. Output: `output-5.txt`.
  - It recomputes the ten values with 60 digits. Six were rounding errors: all six are below 1. Four stay above 1, all for the
    effect of a single flip divided by its correlation in equilibrium: 1.0000015 and 1.0000030 on stars with 3 and 4 leaves, 1.118
    and 1.134 on the tree with two neighbouring centres and two leaves at each. So with updates at random times, at different rates,
    a single flip can count for more than in equilibrium.
  - A search for larger values of this quotient went above 1 on all five graphs that it tried. The largest value is 1.151, on the
    star with 3 arms of length 2. These values are in ordinary floating-point numbers.
  - It repeats the search of `search-4.py` without the case of no given spin. The largest value is 1 to nine digits; no violation was
    found on six graphs.

`search-1.py` prints couplings rounded to three digits, so a small coupling can appear as 0.0. An example has to be recomputed from
its printed values before it is quoted.

The search is random and uses floating-point numbers. A largest value that it finds is a lower bound for the true maximum, up to
rounding, and never an upper bound. The programs prove nothing. The findings of `search-1.py`, `search-2.py` and `search-4.py` are as their
author reported them; those of `search-0.py`, `search-3.py` and `search-5.py` are read off the output.
