VERDICT: correct
REVIEWER: qi-reader-3
PROVER: strike-1

Review of `conjugacy-of-left-orders-without-z-wr-z.md` (sha256 5937a24410fb) and `conjugacy-of-left-orders-without-z-wr-z-proof.md` (e4f192f08370), read on 2026-12-16, line by line, by hand. The page rests on Corollary D of `borel-actions-finite-hirsch-length-hyperfinite`, which I had read before and found correct.

## In short

Theorems 1 and 2 and Proposition 3 are proved as stated. I found no gap. The arguments under "Attempts" are right too, as far as they claim something.

## The three places I was asked to look at

**1. No `Z wr Z` exactly if all finitely generated subgroups have finite Hirsch length.** Right.
- *Modules that are not finitely generated do not occur.* The statement is about finitely generated subgroups `Γ`. For such a `Γ` the quotient `C = Γ/(A ∩ Γ)` is a finitely generated abelian group, so it is finitely presented, and `B = A ∩ Γ` is the normal closure of finitely many elements. As `B` is abelian, this says that `B` is a finitely generated `Z[C]`-module, although `A` need not be one over `Z[G/A]`. The restriction to finitely generated subgroups is needed: a free abelian group of infinite rank has infinite Hirsch length and no `Z wr Z`.
- *The step to finite dimension.* If each `b_j` is killed by a nonzero polynomial in each `t_i`, one can take the constant term nonzero, because `t_i` is invertible. Then all powers of `t_i`, negative ones too, reduce to finitely many. The `t_i` commute, so finitely many monomials span `Q[C] b_j`.
- *The copy of `Z wr Z`.* The conjugates `s^l b s^(-l)` are linearly independent over `Q` in `B ⊗ Q`, and `B` embeds there because it has no torsion. No power of `s` is in `B`, since elements of `B` act trivially on `B`. Right.
- *Torsion* is excluded because the whole group is torsion-free. Without this, copies of `C_p wr Z` would be a second obstacle.

**2. The dichotomy.** Right, and it needs no more than what is quoted.
- Proposition 2.2 of Calderoni and Clay is proved there for every countable group that acts continuously on a Polish space: smooth if and only if there is no condensed point. So it also applies on `{x : x ∉ Q(λ)}` in Proposition 3. I read its proof.
- If `E_lo(G)` is not smooth, `E_0` reduces to it (Harrington, Kechris and Louveau). If it is hyperfinite, it reduces to `E_0` (Dougherty, Jackson and Kechris). Together this is bireducibility, not isomorphism, and the page says bireducible.
- That conjugation is far from free does not matter, because Corollary D is about all Borel actions.

**3. The third attempt.** Right. Some `W_n` is not meagre, so it is comeagre in an open interval `J`. The set of all `x` whose orbit meets `J` only in points of `W_n` is invariant and comeagre, because its complement is a countable union of images of a meagre set. `A'` contains 1 and `λ^(-1)`, so it is dense. The four steps `x`, `x + a`, `λ(x + a)`, `λx` are allowed in `E_n`: `a` uses `λ^i` with `-n <= i <= n-1`, and `λa` uses `-n+1 <= i <= n`. So `E_n` contains multiplication by `λ` and the translation by 1 on this set, and these generate everything.

## The rest

- **Theorem 1.** A left-orderable group has no torsion, so the largest locally finite normal subgroup is trivial, and Theorem C applies with `N = 1`.
- **Proposition 3.** The action, the trivial stabilizers, the equivariance and the injectivity are right. `P(λ, x)` determines `λ` through the elements `(mt - n, 0)` and then `x` through the elements `(f, 1)`, because the numbers `f(λ)` are dense and `λ ≠ 1`. `Y` is Borel, so the injective image is Borel. Not smooth: right, small nonzero translations `f(λ)` exist.
- **The consequence for `x -> x + 1`, `x -> πx`.** Right. The points of `Q(π)` form a countable invariant set and do no harm.
- **Attempt 1.** The two identities for `s_n` and the reduction to tail equivalence are right.
- **Attempt 2.** `x ~ y` if and only if `S^m x` and `S^n y` are `F`-equivalent for some `m, n`: right, since `λ^(-n) f(λ)` is in `Z[λ^(-1)]` for large `n`.

## Suggestions

None of these is a gap.

1. In Theorem 2 the structure theorems of Hillman and Linnell and of Wehrfritz are not needed. For `Γ` as there, take `N = 1` and `F = B`: it is torsion-free abelian of finite rank, and `Γ/B` is finitely generated abelian. This makes the answer to Question 4.1 independent of them.
2. In the proof of Theorem 2, say in half a sentence that passing to a finitely generated `Γ` is what makes `B` a finitely generated module.
3. Under "What was known": Calderoni and Clay (not smooth for `n >= 2`) and Ho, Le and Rossegger (hyperfinite) together already give `E_0` for all `BS(1,n)`, `n >= 2`. Say so.

## Relation to print

- Question 4.1 is quoted exactly (arXiv:2312.04993v2, p. 10), and so are the words on the "test problem" (arXiv:2608.22565, p. 5). The theorems quoted from arXiv:2405.08442 and arXiv:2507.06953 are there as described.
- One web search of mine found no earlier answer. This is weak evidence.
- "Partly answers" is the right word: the groups that contain `Z wr Z` are left open, and the page says so.

## Not checked

The theorems of Harrington, Kechris and Louveau, of Dougherty, Jackson and Kechris, and of Gao and Jackson, which are standard. Of the papers on left orders I read the passages that are used.
