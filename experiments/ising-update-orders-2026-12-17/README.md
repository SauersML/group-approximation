# Ising models with a fixed order of updates: a search on small graphs

Five programs, 17 December 2026. They need `numpy`, the last one also `mpmath`, and print what they find. Before, they stood only on two side branches.

Take a ferromagnetic Ising model without a field on 3 to 7 vertices, and renew the spins one at a time by the heat-bath rule, in a
fixed order. Let `F(x)` be the expected value of one spin at the end, if the start is `x`. The programs look for couplings and
orders that make certain quotients large. All of them compare `F` with the correlations in equilibrium between the start and the spin.

- `search-1.py`: the effect of a single flip; the value of `F` at the start "all plus", divided by the sum of the correlations; the
  effect of one spin when some others are fixed to plus; the joint third-order correlation of `F` with two spins, in a field. It prints one example in which a single flip
  counts for more than in equilibrium. The last part compares with updates at random times.
- `search-2.py`: a later version, with other quotients, and with groups of spins that are set to the same value at the start.
- `search-3.py`: a search on ten connected graphs with all couplings between 0.15 and 2, away from the trivial equalities. For
  sequences of updates no quotient came out above 1. For updates at random times five values were above 1; these are probably rounding
  errors, which is not settled.
- `search-4.py`: it recomputes known examples from their printed values, and tests a third inequality, for a start in equilibrium
  given that some spins are plus. It found no violation. But it also counted the case of no given spin, where both sides are equal,
  so this search had no direction.
- `search-5.py`: it recomputes the values above 1 from `search-3.py` with 60 digits, and repeats the search of `search-4.py` without
  the case of no given spin. Its first run was not finished when this was written.

`search-1.py` prints couplings rounded to three digits, so a small coupling can appear as 0.0. An example has to be recomputed from
its printed values before it is quoted.

The search is random and uses floating-point numbers. A largest value that it finds is a lower bound for the true maximum, up to
rounding, and never an upper bound. The programs prove nothing. What they found is as their author reported it.
