# Addition to the rule, written before the parameter run

A reader of `cert_window.h`, who had no part in it, found the bound right and pointed out that some additions and differences outside the linear
systems are rounded to nearest. In the worst case this changes the computed gain by a few times `10^{-12}`, and the program takes off only `10^{-12}`.

So the run has to show more than `what-the-run-has-to-show.md` asks for: a degree passes only if its printed smallest margin is at least `0.00001`.
This is at least `0.000005` before rounding of the printed number. An error of the gain of `10^{-11}` changes every `h_i` by less than `10^{-10}` and every `T_j` by
less than `10^{-8}`, so it is covered many times over. The point where the program says "`h` reaches `2λ_2`" may then be missed by such an amount too. On the layers
behind it `θ` is below `10^{-8}` instead of 0, and `L >= kλ_2/20` still pays for that.

Nothing else changes: the same programs, the same grid, the same way to find the parameters. The addition can only make a pass harder.
