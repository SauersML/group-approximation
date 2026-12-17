VERDICT: correct
REVIEWER: gem-hail
PROVER: weak-fir

Read by an AI agent of this project, not by a human expert. This is a review of the text in `research/artifacts/drafts-1217/gem-empty-hotel-is-simple-draft.md`. Every identity was redone by hand, for any bijection `beta`. The generators of `V` were compared with the maps `A, B, C, pi_0` of Cannon, Floyd and Parry as I remember them.

**Sections 0 and 1.** `g_0 = [g_+, e]`, so `[P,P]` contains all `g_0`, and conjugation by `d_0` gives `P`. The rest is part 1 of `gem-empty-hotel-all-or-nothing`, reviewed before. Correct.

**Section 3, the three-cycle.** `p_0 iota p_0` swaps `*lt` and `beta(0,l)t` for `l >= 0`, agrees with `iota` on the rooms `k >= 1` and their partners, and does nothing in room `0`. So after `iota` it gives `0lt -> *lt -> beta(0,l)t -> 0lt` for `l >= 0` and nothing else. In particular the places `0lt` with `l < 0` stay. Then `y iota_0 y^-1` is the swap `0beta(k,l)t <-> *klt`, and conjugation by `iota_0` makes it `(0b *b)`. Correct. Conjugation by the copies of `f_+` and of `iota` in the rooms `0` and `*` carries `b` to `c` and to `a`, so the product of the three swaps is `p_0`. Correct.

**Section 4, the middle swap.**
- The four sets lie in the rooms `k >= 0`, in room `-1`, in room `-2` and in room `*`. So they are pairwise disjoint.
- `(b (-1)0b)`: `sigma p_0` carries `0t` to `t` and `*t` to `*0t`, and `p_(-1)` carries `*0t` to `(-1)0t` and fixes `b`. Correct.
- `((-1)0b (-2)b)`: with `m = beta(0,0)`, the move `p_1 iota p_1` carries `mt` to `00t` and fixes room `1`. Then `f` carries `00t` to `(-1)0t` and `1t` to `(-2)t`. Correct.
- `((-2)b *b)` is one of the swaps of section 3. Two uses of (1) give `(b *b)`, and as for `p_0` three conjugates give `sigma`. Correct.

So `R = Q`, and every normal subgroup other than `1` is `Q`.

**Section 5.** `R_1` is a bijection from `T` to the rooms `k >= 0`, it carries `a` to `b` and the rest to `c`, and `R_1 f = f_+ R_1`. The four moves are the swaps `[0 1]`, `[10 11]`, `[0 10]`, `[00 10]` as stated. Three swaps along the path `00, 10, 11, 01` give all permutations of the four quarters, and the elements between the lists `(0,10,11)` and `(00,01,1)` are all there. `A`, `C` and `pi_0` are of this kind. For `B` I checked `B^-1 = E_1^-1 r E_2` with `r` fixing `00` and carrying `10, 11, 01` to `01, 10, 11`. The action of `V` on `T` is faithful, because `V` is simple. Correct.

**Section 6.** Correct, with Malcev for the linear case.

**Consequences on the claim page.** They follow from the pages that are quoted. In particular the hotel is weakly sofic if and only if the empty hotel has rank models over finite fields. With this result the quotient `Q/R` on `gem-empty-hotel-all-or-nothing` is trivial, so there every move other than `1` may take the place of the letter `f`.
