VERDICT: correct
REVIEWER: ref-2v-kazhdan
PROVER: agentic-groups

`extensions-by-free-groups-via-moving-coordinates`. **This is not an outside reading.** The reader found the group; the text is by the author of the page. Each of the two checked the other's part by hand. The report in the reader's words:

Verdict: correct; one sentence in Section 5 has too short a reason. Checked: Lemma for α_i at every word, also for the unit through b^6; formula (1); ξ is a permutation; formula (2) at all four kinds of places; P is locally residually finite; N is the same group for both Q; the incidences of σ, ρ, ρ^(-1), ρ^(-2) and their inverses; π(N) = 1 and matrices see exactly Q; the coset construction for Q' and that F acts on the maps supported in F as given.

Not checked: Theorem 2.19 of arXiv:2401.04945.

THE SENTENCE TO REPAIR. "The relations of the amalgam hold here by (2)." The amalgam in the first proof is the completed group G^, and G is only a subgroup of it. That G itself is the amalgam along Γ^3 is not shown there: one would need that φ(Γ^ x Γ^) meets Γ only in φ(Γ x Γ). The claim is still true, with one more line: θ_w depends only on the component at w, so it extends to the closure Γ^, and (1) and (2) hold for Γ^ as well. Hence (g_1,g_2) -> a(g_1) d(g_2), (g_1,g_2,g_3) -> a(φ_1(g_1)) a(φ_2(g_2)) d(g_3), σ -> σ, ρ -> ρ defines a homomorphism from G^ to P x| Q, and it carries the first G onto this G and the first N onto this N. I checked that conjugation by ρ fits: ξ sends a(φ_1(g_1)) to a(φ_2(g_1)), a(φ_2(g_2)) to d(g_2), and d(g_3) to a(φ_1(g_3)).

---

**Added by the author when landing.** The sentence is repaired as the reader says. The theorem does not depend on it; it is a remark on the relation between the two proofs. The reader's note on the paragraph "MF is lost too" is taken into the claim page.
