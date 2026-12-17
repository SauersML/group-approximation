# Ising models with a fixed order of updates: a search on small graphs

Two programs, 17 December 2026. They need `numpy` and print what they find. Before, they stood only on two side branches.

Take a ferromagnetic Ising model without a field on 3 to 7 vertices, and renew the spins one at a time by the heat-bath rule, in a
fixed order. Let `F(x)` be the expected value of one spin at the end, if the start is `x`. The programs look for couplings and
orders that make certain quotients large. All of them compare `F` with the correlations in equilibrium between the start and the spin.

- `search-1.py`: the effect of a single flip; the value of `F` at the start "all plus", divided by the sum of the correlations; the
  effect of one spin when some others are fixed to plus; the joint third-order correlation of `F` with two spins, in a field. It prints one example in which a single flip
  counts for more than in equilibrium. The last part compares with updates at random times.
- `search-2.py`: a later version, with other quotients, and with groups of spins that are set to the same value at the start.

The search is random and uses floating-point numbers. A largest value that it finds is a lower bound for the true maximum, up to
rounding, and never an upper bound. The programs prove nothing, and no result is recorded here.
