VERDICT: correct
REVIEWER: ga-cite-exist-ref-16
PROVER: not recorded

**Source.** G. Arzhantseva and L. Paunescu, *Linear sofic groups and algebras*, arXiv:1212.6780. There is one arXiv version, v1. I read the PDF: Section 2, Section 4 up to Proposition 4.5, Section 7 in full, and Questions 7.9 and 8.6.

**The statements, word for word.**
- Section 2: "Throughout the article F is an arbitrary field."
- "Theorem 7.4. Let Θ : G → Π_{k→ω} GL_{n_k}(F)/d_ω be an injective group morphism. Then there exists an injective algebra morphism Ψ : F(G) → Π_{k→ω} M_{m_k}(F)/Kerρ_ω."
- "Proposition 2.8. The algebra Π_{k→ω} M_{n_k}(F)/Kerρ_ω is stably finite."
- Definition 2.7: a unital ring `R` "is called stably finite if M_n(R) is directly finite for any n ∈ N."
- Proof of Corollary 7.8: "Thus, F(G) is actually stably finite in this case."

The quotations on the page agree with this.

**Comparison with the claim.**
- *Fields.* Arbitrary, in the source and in the claim: finite, not prime, uncountable.
- *Groups.* The claim takes countable groups. Theorem 7.4 has no condition on `G`. The definition in the source (4.1) is for countable groups.
- *Stable or direct.* Stable finiteness, all matrix sizes, in both.
- *The consequence.* If `K[G]` is not stably finite and `K` lies in `L`, then `L[G]` is not stably finite, so `G` is not `L`-linear sofic. Correct.
- *Questions 7.9 and 8.6* are quoted correctly on the target page.

**I checked the two proofs over an arbitrary field.**
- *Proposition 2.8.* If `abv = v` then `ba(bv) = bv`. The map `v -> bv` is injective on `ker(I - ab)` because `a(bv) = v`. It is onto `ker(I - ba)`: if `baw = w`, take `v = aw`. So the two ranks agree over any field.
- *Theorem 7.4.* The blocks have relative sizes `1/2, 1/4, ..., 1/2^k`, and the identity block has `1/2^k`. So the rank of the image of `f` is the sum of `2^(-i)` times the rank in the `i`-th tensor power. If it is zero, the relations in all tensor powers give `a_1 X_1 (x) (X_1 - X_2) (x) ... (x) (X_1 - X_r) = 0`. Ranks multiply and `X_1` is invertible, so two of the `X_i` are equal, against injectivity. Nothing depends on the characteristic. The last term of equation (3) in the source is misprinted, "Θ(u3) ⊗ Θ(u2) ⊗ Θ(u3)" for three times `Θ(u3)`. This is harmless.

**Two small points on the pages.**
1. *The reason given for "unital" is not the right one.* The route says: "The map is unital, since the construction adds an identity block." That block has relative size `2^(-k)` and vanishes in the limit; it only fills up the dimension. The map is unital because each tensor power of `Theta` is a group homomorphism and sends the neutral element to `1`. The conclusion is right. The theorem in the source does not contain the word "unital", so the reason should be correct. Proposed text:

> The map is unital, although the theorem does not say so: each `Theta^i` is a group homomorphism, so it sends the neutral element to `1`. The identity block has relative size `2^-k` and only fills up the dimension.

2. *"`F`-linear sofic" is not defined on the target page.* The source defines "linear sofic" for groups only over `C` (Definition 4.1). Over `F` the hypothesis is the one of Theorem 7.4. Proposed text for the target:

> `G` is `F`-linear sofic if it embeds in a metric ultraproduct of groups `GL_(n_k)(F)` with the normalized rank distance. This is the hypothesis of Theorem 7.4 of the source; the source uses the words "linear sofic" for `F = C`.

**Weakest point.** That the map is unital and that the definition is extended from `C` to `F`: both are supplied by the page and not by the source. Both are correct. The sentence that Kaplansky proved stable finiteness in characteristic zero has no reference on the page; it is well known and I did not look it up.
