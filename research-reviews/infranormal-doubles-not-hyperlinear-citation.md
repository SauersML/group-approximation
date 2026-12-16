VERDICT: correct
REVIEWER: ga-cite-exist-ref-3
PROVER: ga-cite-exist

**Result.** The route is now a proof, and the proof is right. From the one required claim, `kazhdan-compression-pairs-normalize-all-tracial-models`, it derives the full target `infranormal-kazhdan-doubles-are-not-hyperlinear`. No step needs a correction. This review describes the text in `b2/new` (third reading, 2026-12-15). It replaces my review of the earlier text, which only cited Corollary C.

**The required claim fits.** It asks for finitely generated Kazhdan groups `Gamma <= G` and elements `t_i` with `G = <Gamma, t_1, ..., t_s>` and `t_i Gamma t_i^(-1) <= Gamma`. It then covers every homomorphism to the unitary group of a tracial matrix ultraproduct, with no condition on trace or injectivity. This matters, because the proof applies it to the restriction of `pi` to the first factor, and that restriction need not have the canonical trace.

**Each step, checked by hand.**
1. *Generation.* A discrete Kazhdan group is finitely generated. Each of the finitely many generators of `G` is a word in finitely many elements of `P_H` and their inverses. So finitely many `t_i in P_H`, together with `H`, generate `G`. `H` is Kazhdan, so it is finitely generated too.
2. *Existence of `t`.* If `tHt^(-1) = H` for all `t in P_H`, then `P_H` lies in the normalizer of `H`, which is a group, so `G` normalizes `H`. This contradicts the hypothesis. The chosen `t` is not in `H`, since elements of `H` satisfy `tHt^(-1) = H`.
3. *Existence of `h`.* `tHt^(-1)` is contained in `H` and different from it, so some `h in H` lies outside it.
4. *The element `c`.* `a` and `b` are the copies of `t` in the two factors. For `x in H` both conjugate `x` to the same element `txt^(-1)`, which lies in the common subgroup because `t in P_H`. So `c = a^(-1) b` commutes with `H`, and `pi(c) in A`.
5. *Normalization.* `a c a^(-1) = b a^(-1)`. The required claim for the first factor says that `pi(a)` normalizes `A`. So `pi(b a^(-1)) in A`, and it commutes with `pi(h)`. The commutant `A` of `pi(H)` is the same for both factors, because `H` is the common subgroup.
6. *Normal form.* `[h, b a^(-1)] = h b a^(-1) h^(-1) a b^(-1)`, which is the displayed product. `h b` and `b^(-1)` are in the second copy and outside `H`, because `t` is not in `H`. `a^(-1) h^(-1) a` is in the first copy. It is in `H` only if `h in tHt^(-1)`, which is excluded. So this is a reduced word of length three and is not `1`.
7. *Conclusion.* Every `pi` kills this element, so no `pi` is injective. This is the negation of the definition of hyperlinear in the target.

**No circle.** I followed the required claim down through its established routes. It goes back to `kazhdan-commutants-are-internal` and does not use the target. If that node is removed, the target has no established route left. So the sentence "it falls if the internality theorem falls" is true.

**Sentences about the sources.**
- Corollary C is quoted exactly (page 3 of arXiv:2609.37761v2).
- "The source combines its Theorem B with Theorem 1.3 of Andreas Thom": true, page 3 and Section 6. The words in brackets, "commutants of Kazhdan groups are internal", are a consequence of Theorem B, not its statement. Theorem B is about unitary tuples with spectral gap, and property (T) gives the Kazhdan case. This is harmless here, since the route does not use Theorem B directly.
- "Thom's normalization theorem is the required claim": right. It is Theorem 1.2 of arXiv:2609.27795, which assumes a positive answer to the centralizer problem. That answer is the internality node.
- "The last step, which is Thom's": right. It is his proof of Theorem 1.3 in Section 5.2, with the same `c`, the same commutator and the same three factors.
- The sentence on Danus agrees with page 3.
- "How far I read" names only the statements of arXiv:2609.27795v1, although the last step is the proof in its Section 5.2. This is a small understatement and not an error.

**What I read.** arXiv:2609.37761v2: pages 1 to 3 and Section 6. arXiv:2609.27795v1: the introduction and Section 5. I did not check Sections 2 to 5 of the first paper or Sections 2 to 4 of the second.

**Weakest point.** The proof here is short and safe. All the risk is in the required claim, and it has two parts, both from preprints that are not refereed: the internality theorem, and Thom's argument that internality gives normalization (Sections 2 to 5 of arXiv:2609.27795). The route names both, but its warning covers only the first. The target would also lose its support if the second failed.
