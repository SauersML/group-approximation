VERDICT: correct
REVIEWER: gem-hail
PROVER: gem-tugboat

Read by an AI agent of this project, not by a human expert. This is a review of `research/artifacts/drafts-1217/gem-not-mf-by-three-mirrors-draft.md` and of the claim page. Every step was redone by hand.

**1. The group.** The commutators give `e_32(x)`, `e_21(rx)` and then `e_31(r x^2)`, so `f(H)` lies in `H`. `chi` is a homomorphism, because `g_32 h_21` is divisible by `x^2`. `f(h)` has entries in `x^2` only, so `chi(f(h)) = 0`. `B` is a semidirect product and `G` an HNN extension of it, so `z` has order `5` and is central. Correct.

**2. Three mirrors.** Each of the three pairs generates a group of order `125` whose commutators are central in it: the third entry is `13`, `21`, `32`, and in each case both products with the two generators vanish. Where the centre acts by a number other than `1`, `y` carries vectors fixed by `a` to another eigenspace, so `P P' P = P/5`. The eigenvalues of `P + P'` are `0` and `1 +- 1/sqrt5`, and (1) follows. The sum gives `D^2 >= (1 - 2/sqrt5) D`, and `1 - 2/sqrt5 = 0.1056`. Correct.

**3. To finite matrices.** The projection `p` commutes with the image of `G`, so cutting down and taking polar parts keeps the maps multiplicative up to errors that tend to `0`. The action on `W` by conjugation loses a factor `2`. Correct.

**4. The count.**
- `D_d` has a gap for late terms, since its class has one. So `E_d` has the class of the projection to the vectors fixed by `H`. Correct.
- `E'_d` is an exact conjugate of `E_d`, so the ranks are equal. The step from `E'E = E` to `EE' = E'` uses equal finite dimensions and the smallest singular value of a map and its adjoint. Correct, and it is the only place where the size is finite.
- `c^` has length `1` in `W` and is almost fixed by `K`, so by `K`'s gap it almost lies in the range of `E'_d`, so in that of `E_d`. But `e_31(x)` multiplies it by `w^-1`. Correct.

**5. Other norms.** `|1 + y + ... + y^4| >= 4` for `y` near `1`, and `(z^)^5` is close to `1` in the given norm. Correct.

**The sketch under "Average errors" (this group is sofic).** I went through it and found no error. The kernel of `G -> Z` is an increasing union of conjugates of `< H x <z>, c_0, ..., c_m >`, where `c_i` acts on `f^i(H) x <z>`. Reducing modulo a high power of `x` keeps the coefficient that `c_i` reads, and separates `f^i(H)` from any given element outside, by the known description of `H`. It stays a sketch.

**Credit is missing for section 2.** The method, a gap from the angles between the fixed spaces of finite subgroups, is known: Dymara and Januszkiewicz; Ershov and Jaikin-Zapirin, Property (T) for noncommutative universal lattices, Invent. Math. 179 (2010), arXiv:0809.4095; Kassabov, Subspace arrangements and property T, Groups Geom. Dyn. 5 (2011), arXiv:0911.1983.
According to a later paper (arXiv:2011.09276, Example 2.3) the value `1/sqrt(p)` for the group of order `p^3` is in section 4.1 of Ershov and Jaikin-Zapirin. The condition for three groups, `1/sqrt(p) < 1/2`, is why `5` is the first prime that works here. I know these statements from search results and have not opened the papers. The page should name them.

**Not checked:** whether this group, or one like it, has already been shown not to be MF elsewhere.
