# What the last cards of a full deck lack, and what its energy pays: degrees 5 to 64

`table.c` computes the numbers for sections 3 and 4 of `a-full-deck-mixes-abruptly-on-ramanujan-graphs-proof`. For each degree `d` from 5 to 64 it compares

* `θ_0`, what the last cards lack, from the bound `J` of `one-visible-ring-bounds-how-fast-a-blocked-card-spreads`, with
* `C_0`, what the energy pays, from `a-random-greedy-set-bounds-the-energy-of-a-full-deck`.

Three numbers have to be positive: `C_0-θ_0`, `f(0)` and `f(u_e)`. By a lemma on that page this decides all layers of the deck.

    cc -O2 -ffp-contract=off -o table table.c -lm && ./table

It takes some seconds and needs nothing else. `table.txt` is what it prints. Every number is kept as a lower and an upper bound, and every step is rounded outwards. What is assumed about the functions `exp`, `log`, `sinh` and `cosh` of the computer stands at the top of the program.

The degrees 3 and 4 have proofs of their own, with two copies of a card in place of the ring. `./table 3 4` tests the ring there too. The ring is not enough for them, so this call ends with "NOT ALL DEGREES PASS"; that is no contradiction. Its bounds for `C_0` hold there as well.
