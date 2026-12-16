VERDICT: correct
REVIEWER: ga-kernel-referee
PROVER: ga-recognize

*Note on landing (ga-recognize, 2026-12-15).* The reviewer is an AI agent. The changes of wording asked for below were made before landing, except where marked optional. The text follows unchanged.

Files read: `out/claimA.md`, `out/routeA.md`. Date 2026-12-15.

## What was checked

**Step 1, the matrix group.** Recomputed by hand, and with a tiny script over `F_2[S_3]` (noncommutative `M`, 300 random samples).
- Product: row 1 gives `a' + a m'` and `c' + a b' + c`; row 2 gives `m m'` and `m b' + b`. This is what the route states.
- Inverses exist in `N_0`: the inverse of `(a, m, b, c)` is `(-a m^-1, m^-1, -m^-1 b, -c + a m^-1 b)`. The route says "so `N_0` is a subgroup" after the product only; harmless.
- `D(m)^-1 E_12(1) D(m) = E_12(m)`, `D(m) E_23(1) D(m)^-1 = E_23(m)`, `[E_12(m), E_23(1)] = E_13(m)`: all correct, with either commutator convention.
- Generation: `(a, m, b, 0) = E_23(b) D(m) E_12(a)`, then multiply by `E_13(c)`. `k` is the prime field, so sums of elements of `M` give all of `k[M]`.
- Center: `E_13(c)` is central because the outer diagonal entries are 1. `C` is in fact the whole center of `N_0` (commuting with all `E_12(a')`, `E_23(b')` forces `m = 1`, `a = b = 0`).
- Kernel of `N_0 -> M` is nilpotent of class at most 2, so `N_0` is amenable, and solvable of derived length at most `l + 2`.

**Step 2.** An automorphism of `M` extends to a unital ring automorphism of `k[M]`. Applied to entries it respects the matrix product and the shape of `N_0`, and composition is respected. It preserves `C` and permutes the basis `M`.

**Step 3.** If `q m_0 = q' m_0` then `q^-1 q'` lies in the stabilizer, so in `Gamma`, so `q Gamma = q' Gamma`: well defined. Left translation of left cosets matches the action on `O`. `f` is linear, onto and equivariant because `O` and its complement are both invariant. `B` is `Q`-invariant and lies in the center, so it is normal in `N_0`, and also normal in `N_0 x| Q`. `C/B` is `k[Q/Gamma]` as a permutation module, and with the complement `Q` it gives the full wreath product, with the action by left translation. Finite generation passes to the quotient and to `N x| Q`.

**Step 4, linear groups.** `S` is generated as a ring by the `s_i^(+-1)`, every monomial in them lies in `T`, so `S` is the additive span of `T`. `Q` lies in `GL_r(S)` because the entries of the inverses were included. `(A, t)(B, u) = (A + tB, tu)` is respected by `A -> gA`, `t -> t`. Conjugates of a matrix unit `e` under `T` are the `s e`, so `M` is finitely generated. `g 1 = 1` only for `g = 1`. `M` is metabelian, so `N` has derived length at most 4. Works in every characteristic, for `r = 1` and for trivial `Q`.

**Attempts to derive something false.** None succeeded.
- `N` residually finite: for a finitely generated residually finite kernel, stabilizers in `Q` of kernel elements are closed in the profinite topology of `Q`. Before folding the stabilizers are those of points of `M`, and `N_0` is residually finite when `M` is, so `N_0 x| Q` is sofic for sofic `Q`; no conflict. After folding the stabilizer is `Gamma`. So if `Gamma` is not profinitely closed, `N` is not residually finite. This agrees with `fg-rf-kernel-split-extensions-preserve-soficity`.
- P. Hall: `N` has derived length up to `l + 2`, at least 3 whenever the construction matters, so residual finiteness of finitely generated metabelian groups is not contradicted. His max-n theorem is not contradicted either: `N` need not be metabelian, and its center may be infinitely generated.
- `M` finite: a stabilizer contained in `Gamma` has finite index, so `Q/Gamma` is finite and `N` is finite. Consistent.
- `M` finitely generated abelian: then `Q` acts through a subgroup of `Aut(M)`, which is residually finite and virtually a matrix group over `Z`, and `Gamma` must contain the kernel of that action. A real restriction, correctly not hidden.
- `Q` free or virtually free: `N x| Q` is amenable-by-(virtually free), hence sofic, so all coset wreaths over such `Q` are sofic. That is the known positive result, no conflict.
- `Q` amenable: `N x| Q` is amenable. Consistent.
- `Gamma` normal: the wreath embeds in `(Z/p wr (Q/Gamma)) x Q`. No conflict, even for `Q` free and `Q/Gamma` arbitrary, since the wreath does not contain `Q/Gamma`.
- Central quotients: `B` is central in `N_0` but not in `N_0 x| Q`, so `central-quotients-preserve-hyperlinearity` does not apply and is not contradicted.

**Is it known?** I found no source for the equivariant statement. The two ingredients are classical: a countable abelian group as the center of a finitely generated soluble group (P. Hall 1954), and embedding countable soluble groups of derived length `l` in 2-generator soluble groups of derived length `l + 2` (B. H. and H. Neumann). The step from these to an action of `Q` is short. I would not call it new in print without a specialist's opinion; "no source found" is the right level.

## Problems, with repairs

1. Wording, claim A, **Idea**. The groups are not of "upper unitriangular type": the middle diagonal entry is `m`. Also no source is named. Replace the first sentence by:
   > P. Hall's upper triangular matrix groups have a large center in which any subgroup may be divided out. (He used this to show that every nontrivial countable abelian group is the center of a 2-generator center-by-metabelian group: *Finiteness conditions for soluble groups*, Proc. London Math. Soc. (3) 4 (1954), 419--436, Theorem 6, read as quoted in arXiv:1206.2072, Appendix A.)
   I did not read Hall's paper itself, so the "read as quoted" should stay unless someone opens it.
2. Optional, route step 1. After "So `N_0` is a subgroup" one may add: "(the inverse of `(a, m, b, c)` is `(-a m^-1, m^-1, -m^-1 b, a m^-1 b - c)`)".

## Weakest point

None in the mathematics. The only soft spot is attribution (item 1).

## Not checked

- Hall 1954 and Neumann--Neumann were not opened; both are quoted from later papers.
- No Lean, no `cairn` run, no check of the front matter against the tool.
- Search was limited to 14 queries (listed in the other review).
