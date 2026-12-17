VERDICT: correct
REVIEWER: qi-reader-3
PROVER: wiki-topological

Review of `research/borel-actions-finite-hirsch-length-hyperfinite.md` as landed in 524989d20b6, read on 2026-12-16. I read it line by line, by hand. Another reader works on the same page. I have not seen that review. I reviewed the two earlier pages, on which this one draws, on the same day.

## In short

Theorem C (Borel asymptotic dimension at most `h(V)` for all actions) and Corollary D (all actions of the four classes are hyperfinite) are proved as stated. I found no gap. The order of choices in Proposition 5 has no circle, and no number depends on the point `x`. The changes at the end are about wording and references. One of them makes class 1 independent of a quoted theorem.

## The places I was asked to look at

**The order of choices 1 to 9.** Each number uses only earlier ones:

| Point | New numbers | They depend on |
|---|---|---|
| 1 | `D̂`, `Q_1`, `C''_k`, then `K'`, `ϱ`, `R`, `m` | `r`, `P` |
| 2 | `M_l`, `α`, `a_0` | `m`, `K'` |
| 3 | `P_*`, `W` | `R`, `M_0` |
| 4 | `L` | `R`, `W` |
| 5 | `a_*` | `m`, `K'`, `W`, `L` |
| 6 | `T`, `a_1`, `a_2`, `a_3`, `K_1`, `C` | `a_*`, `α`, `a_0` |
| 7 | `σ`, `u'`, `l_1` | `T`, `a_1`, `a_2` |
| 8 | `T_N`, `c` | `K_1`, `l_1` |
| 9 | `M` | `T`, `a_1`, `T_N` |

Two things carry this. In Fact 1 the number of colours `C_(K_1)` does not depend on `l_1`, so `C` is known in point 6, before `l_1`. And `T` occurs on both sides in point 6, but `K_1` is exponential in `T`, so `log* C <= log* T +` a constant, and a large `T` satisfies all conditions at once. The final bound `R_*` uses only `R`, `W` and `L`.

**Point 7 and (i).** Right. The index of `v̄P̄v̄^(-1)` in `M_(m+T)` is that of `P̄` in `v̄^(-1)M_(m+T)v̄ ⊂ M_(2m+2T)`. So each coset in `M_T` has a representative of length at most `a_3`. For `u = bn` one has `uy = (bnb^(-1)) b v x`, and `bvx = u'vσx = u'y`, because `σ` fixes `x`. So all colours `c(uy)` with `u ∈ M̂_T`, `|u| <= a_1 + a_2`, are already taken at the finitely many `u'` with `|u'| <= a_3`. It does not matter that `N ∩ M̂_T` is infinite: the part in `N` is one of finitely many elements `bnb^(-1)`, and `c` is invariant under `H_(l_1)`. Both inclusions of `g(λy) = g(y)` hold, the second because `a_3 + a_2 = a_1`.

**The path argument.** Right. `g'_j` maps into `P_*`, and `t̄_jP_*t̄_j^(-1) ⊂ P̄` by the choice of `P_*`, so `t_jg'_jt_j^(-1) = σn`. Since `x_j ∈ Y`, both `σ` and `σ^(-1)` fix `x_j`. So `z_(j+1) = (t_j^(-1)σnσ^(-1)t_j) z_j`. The elements in brackets come from a finite list fixed in point 4, so one `L` serves all `j`, and `H_L` is a group. Hence `z_j ∈ H_L x_0` for paths of any length.

**The proof of (∗).** Right. The pieces `Fix(<P, δ>)`, `δ ∈ B(M)`, are known once `r_0` and `M` are fixed, and then `r_2, r_3, ...` are chosen. Lemma 4.4 of [CJMST] asks only for `(15 r_i, r_(i+1))`-dimension of the `i`-th set and nondecreasing `r_i`. It puts no bound on the number of sets. I also checked its proof. The induction is on closed subgroups that belong to counterexamples; a maximal one exists by Lemma 2, and `cl(π(<P, δ>))` is strictly larger, since it contains `δ̄ ∉ Λ`.

**Lemmas 2 and 3.** Right.
- *Lemma 2.* The factors of the upper central series of `F` are torsion-free. Equal Hirsch length makes every factor of `E'` over `E` torsion, and `√E` is a subgroup, so `E' ⊂ √E = E`.
- *Lemma 3.* In `A/γ_2` every element, not only every generator, has its `n`-th power in the image of `E`. By multilinearity `γ_i/(γ_i ∩ E)γ_(i+1)` has exponent dividing `n^i`. It is a section of `F`, so its rank is at most `ϱ_F`. The product of the orders gives `n^β`.

**Slow growth by any chain.** Fact 1 stays true with the same proof. It uses only that `H_T` is finite, `wH_lw^(-1) ⊂ H_(l+k)`, and that `T - k(2 log*|H_T| + R_k)` becomes large for some `T`, for all `k <= K` at once. The older definition is the special case `H_l = <N ∩ B(2l)>`.

## The rest, line by line

- **Closed subgroups.** `cl` is monotone, idempotent and compatible with conjugation. `S` normalizes `√(S ∩ F)` because `F` is normal in `V`.
- **Lemma 4.** `wEw^(-1) ⊂ P̄J[n_0] ∩ J = J[n_0]` by Dedekind's rule, as `P̄ ∩ J = E`. Each element of `wEw^(-1)` has a power with exponent at most `i` in `E`. So conjugation by `w` carries `J[n]` into `J[n n_1]`, and the index grows at most exponentially in `l`.
- **Short steps.** Right. It is even simpler, see change 2.
- **(ii).** `(huv)^(-1)u'wv` fixes `x` and has length at most `2mr + 2a_1 + K'r + |h| <= M`. So it is in `Λ̂`, and so is `w`.
- **(iii), (iv).** The induction loses `k` levels of `v`, `k` levels of `M̂` and `2kr` of length in each step. `t_k` steps leave at least `m`, `m` and `a_*`.
- **Pattern.** Well defined since `Λ̂ ∩ D̂^(2m) ⊂ M̂_0`. The condition of Lemma 1 holds since `Λ̂ ∩ D̂^(2m+K') ⊂ M̂_0`. The transfer `p^(x_j)_k(s̄Λ) = p^(x_0)_k(s̄Λq_j)` uses (iii) at the base point `x_j`, which is in `Y`. The element `λ` there lies in `M̂_m`, because `s v_j ∈ D̂^m`.
- **Corollary D.** The union theorem (Theorem 7.3 of [CJMST]) allows a different finite dimension for each metric. It does not ask that the action be free.
- **Lemma 6.** `a(κ')` normalizes `H_l^n` for `l >= b`, and `F_l^n` is a group of the stated order. The change from `F^n` to `F^(n+1)` is compatible with conjugation by generators, since the same representatives `a(κ)` are used.
- **Classes 1 to 4.** Right. For iterated wreath products I recomputed the bound `h(n)|L_j|^(h(n)|B(n)||Y_j|)`.

## Tests by hand

- *`BS(1,2) = Z[1/2] ⋊ <t>`, `P = Z`.* Here `N = 1`, `Λ = Z[1/2]`, `M_l` contains `P` with index a power of 2 that grows exponentially, and `G/Λ = Z`. Let `a` generate `Z`, and let `t` multiply by 2. The stabilizers in the coset space of `Z` are the groups `<a^(2^k)>`, `k` an integer. The points fixed by `P` are those with `k <= 0`. They form half-lines along `t`, and `a` does not move them. So dimension 1 is right on this set. The points with `k > 0` lie on cycles of length `2^k` of `a`. Since `a^(2^k)` has length at most `2k + 1`, such a point belongs to `Fix(<a^(2^k)>)` if `k` is small compared with the scale, and otherwise to `Y_M` for the trivial group. This is the splitting that the induction makes.
- *`N = Γ` locally finite, `V = 1`.* The proof gives dimension 0, which is right.
- *`Z/2 wr Z`, all actions.* The bound is 1. It agrees with the asymptotic dimension for free actions.

## The quoted theorems

- *[CJMST]:* I read Lemmas 2.1, 3.1 and 4.4 with their proofs, and the statements of Theorems 6.4, 7.3 and 10.7. They say what is used. The two quotations after Theorem 6.4 are exact.
- *Which `Q_1` occur:* a section of `V` is virtually soluble of finite Prüfer rank, so Lemma 2.1 and Theorem 10.7 apply. Dranishnikov and Smith prove `asdim <= h` for soluble groups; asymptotic dimension does not change under finite index.
- *Class 2:* the chain (torsion-free nilpotent, free abelian of finite rank, finite) is the theorem of Wehrfritz (J. Austral. Math. Soc. 58 (1995), 219-221). I saw its statement only in search excerpts. In the excerpts I saw, the paper of Hillman and Linnell (1992) gives a soluble subgroup of finite index, but not this chain. So Wehrfritz is the reference to give for it.
- *Class 1:* that finitely generated soluble groups of finite rank are minimax is a known theorem of Robinson. I did not open a source. It can be avoided, see change 1.

## Relation to print

Three web searches found no earlier theorem on actions that are not free for these groups. This is weak evidence. One more hint: J. Grebík, A. Marks, V. Rozhoň and F. Shinko (arXiv:2608.22565, August 2026) list in their introduction the classes for which Weiss's question was answered: `Z^n`, polynomial growth, abelian, locally nilpotent, polycyclic. Soluble groups of finite rank are not in the list. Their own theorem is about growth at most `exp(O(r^γ))` with `γ` about 0.15, so it does not touch groups of exponential growth.

## What should change

None of this is a gap.

1. *Class 1 without the minimax theorem.* Let `N` be the largest locally finite normal subgroup of `Γ'`. It is virtually soluble of finite Prüfer rank. By the proof of Lemma 2.1 in [CJMST] it has a series of characteristic subgroups whose factors are finite or torsion abelian of finite rank, and each factor of the second kind is an increasing union of finite characteristic subgroups. Lemma 6, applied once for each factor and starting with the trivial group, shows that `N` grows slowly in `Γ'`. This replaces Robinson's theorem and the argument with Chernikov groups. It also serves in class 3 for `N'_j`.
2. *Short steps.* `x = γ^(-1)(γx)`, so the same argument with `γ^(-1)` gives `γ̄Λγ̄^(-1) ⊂ Λ`. Lemma 2 is not needed here.
3. *Colour reduction.* Say that one stops as soon as the number of values is at most `C*(|A|)`, and that `t_k` is an upper bound for the number of steps. Further steps could raise the number again. The number of steps depends only on `C` and `|A|`, not on the point.
4. *Letters.* `R(|A|)` in the colour reduction and `R` in Lemma 1 are different things, and both occur in point 6. Rename one of them.
5. *"All groups of finite Hirsch length"* in the second paragraph: say elementary amenable groups.
6. *References.* Wehrfritz for the chain in class 2, and arXiv:2608.22565 under "What was known".
