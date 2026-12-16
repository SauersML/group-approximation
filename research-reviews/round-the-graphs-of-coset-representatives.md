VERDICT: correct
REVIEWER: ref-arith
PROVER: ga-recognize

One fresh reader (an AI agent, not peer review), 16 December 2026. The text below is the reader's own. All repairs named in it were adopted before landing.

## First reading

# B. Finite index

This part: correct. No repair is needed.

**What I checked.**

- *Down.* Flexibly implies very flexibly (trivial). Ioana's Lemma 3.3 (countable groups, finite index) and Lemma 3.2 (2) (property (tau)) say exactly what is used. His Definition 1.2 is the definition of the page.
- *Kazhdan pair.* Applied to f - f_0 it gives κ||f - f_0|| <= max ||hf - f||: right.
- *Step 1.* h(v,w) = (ρ(h)v, ρ(h^t)w) is an action since h -> h^t is an automorphism of N. |hS Δ S| is twice the number of v with ρ(h^t)σ(t)v different from σ(t)ρ(h)v, and this is small, since both are close to σ(th) = σ(h^t t). On S Δ S' we have |f - f_0| >= 1/2, so the factor 4 is right.
  *Lost points:* if v is not a first coordinate of S Δ S' and σ(t)v is not a second coordinate, then over v and over σ(t)v the set S' has exactly the one point of S. So at most 2|S Δ S'| points v are lost. A_i is N-invariant, u_i is injective on it, and u_i(ρ(h)v) = ρ(h^(t_i))u_i(v).
- *Step 2.* t_i t_j = t_k c with c in N is right because N is normal. Both maps are t_i t_j-equivariant; I recomputed the displayed formula, and h^(t_k c) = h^(t_i t_j). A_ij and B_ij are N-invariant with small complement. u_k(ρ(c)v) = ρ(c^(t_k))u_k(v) lies in U, so U* is invariant under all u_j.
- *Step 3.* ρ(h)u_j = u_j ρ(t_j^-1 h t_j), then u_i u_j = u_k ρ(c_ij) at a point of U*, then t_k c_ij t_j^-1 h t_j h' = t_i h t_j h'. Right.
- *Order of quantifiers.* T, the t_i, the c_ij are fixed before n; only finitely many "small" statements are combined for each n; the last statement is for each fixed γ. Right.
- *Conclusion.* H_1 is isomorphic to G_1, both have (T), and H contains H_1 with finite index. Right in both directions.
- *Claim page.* The examples GL(d,Z), the extension by the inverse transpose, and finite index subgroups are right. "Going down is false without (T)" is right also for flexible stability, by Ioana's Lemma 3.2 (1), since the example is amenable.

# What I did not check

- The proofs of the cited theorems: Thom's Theorem A and his Remark on E_g/mZ, Theorem 3.16 (2) of arXiv:2303.04843 (with Furman and Bader, Furman, Sauer), Ioana's Theorem D, Lazarovich, Levit, Minsky, Leemann and de la Salle, the congruence subgroup theorem. I only compared the statements with their use.
- The sentences about Kun (arXiv:1606.04471), Dinur and Meshulam (arXiv:1909.08507) and Benjamini and Ellis (arXiv:1409.7587): no text of these was in the folders. As far as I know Kun's theorem is about labelled sofic approximations, so "finite pictures" there should be "finite pictures with labels".
- Novelty and the search statements; I made no web search.
- No computer calculation was made ("not run"). The example in C is a written argument by me and has had no second reader.
