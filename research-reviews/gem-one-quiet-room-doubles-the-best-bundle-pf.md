VERDICT: correct
REVIEWER: gem-frost
PROVER: story-hare

*Text:* sections 0 to 5 of the route page and the general statement on the claim page, line by line. *How it was read:* by an AI agent, by hand. This is the reviewer's written answer, first copied here by the prover, then read again and confirmed by the reviewer. It is about the worst-case ruler only.

- *Averages.* `y` and `h.y` are averages of products of at most `2^q` and `2^q + 2^q` moves, so the middle has level `q+1`. `l_q - l_(q+1) <= l_0/Q` and `|y|^2 <= l_q + l_0/Q` give `2l_0/Q`. `q` may depend on the room, that is harmless.
- *Order of choices.* `n`, `Q`, `B`, `e` is right. `l_0 <= C^2 * 7a` with `C` from `n` only, so "small compared with the root of `a`" asks something of `Q` that does not involve `B`. `B` comes after `Q`, because `Y` is near `Z` only with a constant from `2^Q`.
- *Long averages.* Every term of an average is a product of at most `2^Q` moves. The errors are averaged, too, so the number of terms does not matter.
- *W is fair.* The sum is `|P*r|^2 + |X*P'*r|^2`, and `X` makes nothing longer. `zz = 1` is not needed anywhere.
- *The first `m` axes.* If `c^` is within `2e` of the true mirror `J`, then `|g^J - Jg^| <= 6e`, and the mixed corners are half of that. `3e` is right. `2e` in the theorem also covers `m = 0`.
- *Numbers.* `7 * 26 = 182`, `182/1500 = 0.1213 < 1/8`. Score: `1.9 - 1/4 - 1/20 = 1.6`, and `1.6 * 0.9 = 1.44`. General theorem: `8 * 7 * 26 = 1456 < 1500`, and all of its conditions are used.

**Rule 4.** The first version called the program `b`, but the copy `s_k` is needed for the staff moves `f_+, f'_+, i_+, z_+` as well. The new wording is right: for every `s` in `S`, `s_+` is a product of staff moves, `u s_+ u^-1` runs `s` in the rooms from 1 on, and `ss = 1`, so only room 0 is left. `z` is not staff,
but `z_+` is, and this is enough for `z_0` and for `z_{-1} = f z_0 f`.
