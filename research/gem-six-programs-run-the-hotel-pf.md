---
rg: 2
id: gem-six-programs-run-the-hotel-pf
kind: route
title: Conjugation by the two mirrors walks one room further, and folding turns copies of copies into copies
target: gem-six-programs-run-the-hotel
requires: []
---
Notation as on the target page.

**Proof.** Let `m` be the program that rearranges nothing and flips the sign if the number of lit lamps in `T` is odd. It commutes with every program: rearranging `T` does not change the number of lit lamps in `T`, and sign flips commute. So conjugation by `z` is the
same as conjugation by the plain mirror `k <-> -k`, and conjugation by `e = zf` carries a program that works in some rooms to the same program in the rooms with numbers one higher, since `-(-1-k) = k+1`.

*1.* For `s` in `{f, z, iota}` the program `s_+` is in `S`. The program `(s_+)_+` runs `s` on the lamps `klt` for each pair `k, l >= 0` separately. `f s_+ f` runs `s` in all rooms `k < 0`, and `iota` carries these rooms to the places `kl` with `k, l >= 0`. So
`(s_+)_+ = iota f s_+ f iota`. For every `s` in `S` we have `s^2 = 1`, so `s_0 = s_+ . e s_+ e^(-1)`, and `s_k = e^k s_0 e^(-k)`.

*2.* `z` leaves the lamp `000...` in its place. So `z_k` leaves the lamp `k000...` in its place, and it flips the sign if the number of lit lamps in room `k` is odd. `x_k` switches exactly this lamp. []

*3.* Statement 3 only says what may be used: the facts listed there are 1, 2, the definition of a copy, and that moves in different rooms commute.
