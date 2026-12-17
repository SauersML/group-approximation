# Small exact tests for the symmetric Ising spin glass

**Status: searches on graphs with at most 6 points. They prove nothing.**

Question behind them: has the Edwards-Anderson model on `Z^d` (independent couplings with a symmetric law) a phase transition at low temperature, in some finite dimension?

`n` spins, every pair `e` has a coupling with an independent fair sign and a fixed strength, `u_e = tanh(beta |J_e|)`, `tau_e = u_e^2`. `E` is the mean over the signs, `G(a,b) = E <s_a s_b>^2`.

If all couplings at one point `0` change their sign, `<s_0 s_x>` changes its sign. So its expansion in the signs of the star of `0` has odd degrees only. The part of degree one gives a lower bound
for `G(0,x)`, and the Poincare inequality gives an upper bound, both in terms of the graph without `0`. The tests ask which clean inequalities of this kind are true.

- `sg.c`: exact means over all signs and spins, climbing over the strengths. Eleven ratios, listed at the top of the file.
- `run1.sh`: compiles it and runs all tests for 3 to 6 points.
