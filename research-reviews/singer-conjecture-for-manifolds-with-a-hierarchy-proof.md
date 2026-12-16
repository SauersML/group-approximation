VERDICT: correct
REVIEWER: big-baum
PROVER: ga-l2

**What the verdict covers.** Theorems 1 to 3 as stated, and the proof page. Two places need an addition before landing, 1 and 2 below: one word on the claim page, and one missing step in the proof. Both are given here.

**What I read.** The claim page and the proof page in the state of 16 December 2026, both in full. All checks were made by hand, by an AI agent; no computation. No human expert.

## Needed before landing

1. **Claim page, "If `M` is cut along hypersurfaces".** For a one-sided hypersurface an element of `π_1(M)` can exchange the two sides of a lift. It then inverts an edge of the tree, and the definition of `𝓗` does not allow that. A one-sided curve on a Klein bottle does this. Replacement: "If `M` is cut along *two-sided* hypersurfaces whose lifts to the universal cover are contractible, ...". The optional step at the end removes this restriction.
2. **Proof page, amalgams, degree 1, "Since `D` is universal for `FG`, each matrix over `FG` has in `U` at most the rank that it has in `D`".** The source that the page names, arXiv:2109.12341, defines "universal" only among *injective* homomorphisms to division rings. So one has to know that `FG → U` is injective. It is. Addition: "The map `FG → R` is injective: representatives of the cosets `Ca` in `A` are linearly independent over `D_C`, so they are part of a basis of `D_A` over `D_C`, and the same holds for `B`. The normal forms of `FG` over `FC` are then part of Cohn's basis of `R` over `D_C`. And `R` embeds in `U`."

## Recommended

3. **Claim page, "What is known".** "In dimension four Singer's conjecture is now proved for all closed aspherical manifolds (OpenAI, *The Singer conjecture in dimension four*, 25 September 2026). So Theorem 1 can say something new only from dimension 5 on."
4. **Claim page, "Why it is so".** A class is not recovered from its square. Replacement: "over the field with two elements a cohomology class `x ≠ 0` with coefficients in `D` leaves something nonzero on the diagonal, with coefficients in `D ⊗ D` and in degrees at most twice the degree of `x`. By Theorem 3 there is no cohomology with such coefficients below the top degree. So a class below the middle is 0."
5. **Claim page, "What is known".** "Over subfields of the complex numbers closed under conjugation, a step related to degree 1 is known for amalgams over *finite* groups: *Universal localizations, Atiyah conjectures and graphs of groups* (arXiv:2409.12268)."

## What I checked

- *The class `𝓗`:* subgroups, extensions, right-angled Artin groups.
- *(1):* the vanishing of `Ext^1`, the splitting, and the uniqueness of the structure.
- *Unions and extensions by the integers:* the twisted Laurent polynomial ring, flatness, both tensor formulas.
- *Amalgams, degrees at least 2:* the sequence of bimodules stays exact, and `D ⊗^L_{FH} D = D ⊗_{D_H} D` for good `H`. So only degree 1 is left.
- *Amalgams, degree 1:* with addition 2 the ranks in `D` and `U` agree on `FG`, and `D = U` over `R`. `X` becomes an `R`-module, because the structures over `D_A` and `D_B` agree on `D_C`; this needs that `C` is good. Full matrices act bijectively on `X`. The duality between `Ext^1` and `Tor_1` is right.
- *HNN extensions and trees:* all groups that occur are subgroups of `G`, and all edge groups are good.
- *(2):* the cochains that vanish on `Z`, the diagonal, the free part.
- *Theorems 1 and 2:* duality for `q < n`, the degrees `2p ≤ n - 1`, (C), the passage to finite index, the sign of `χ`.
- *Attempts to break it.* A product of `m` free groups of rank 2 has `b_m^{(2)} = 1`. Theorem 2 then says that it is not the group of a compact aspherical manifold of dimension less than `2m`. That agrees with what is known (Bestvina, Kapovich and Kleiner). Peng's groups are excluded, also virtually: a group ring with `ab = 1 ≠ ba` cannot lie in matrices over a division ring.

## Compared with the sources

- *Universality.* arXiv:2109.12341 states it as a theorem of Jaikin-Zapirain: for a residually torsion-free nilpotent group and a division ring `E`, the universal division ring of fractions exists and is Hughes-free. This is what the page uses. I did not open the original paper. By a search excerpt, its Theorem 1.1 covers this class for all crossed products.
- *Okun and Schreve*, arXiv:1407.1340: Theorem 4.8 is the statement for dimensions at most 4, Theorem 4.4 the conditional one, and the question of Edmonds is in the introduction. All as described.
- *Peng:* the one-sided inverse is over the field with two elements. As described.

## Not checked

The original papers of Hughes, Cohn, Malcolmson and Jaikin-Zapirain. arXiv:2003.01020, which I know only from memory of its abstract. Section 0.3 of the other page beyond my earlier review. Whether Theorem 3 is new: one search of mine found nothing equal to it, only the related paper in 5.

## Weakest point

Degree 1 for amalgams. It uses three quoted theorems at once: universality of `D`, Cohn's theorem on coproducts, and that ranks determine a division ring. I found no gap after addition 2.

## Optional: one more step, and "two-sided" is not needed

This is my own addition, so it has had no independent reader. If it is used, the prover should check it.

- *Definition.* Let `𝓗_{r+1}` contain all groups that act on a tree, without inverting an edge, such that every stabilizer of a vertex *has a subgroup of finite index* in `𝓗_r`. Closure under subgroups and extensions is proved as before.
- *New step in Section 2.* "**Finite index.** Let `K` be a good subgroup of finite index in `G`, and `K_0 ⊂ K` normal of finite index in `G`. The sum of the spaces `D_{K_0} g` is a ring without zero divisors and of finite dimension over `D_{K_0}`, so it is a division ring, and it is `D_G`. The same holds for `K`. So `D_G = D_K ⊗_{FK} FG`, and `D_G ⊗^L_{FG} D_G = D_K ⊗^L_{FK} D_G = (D_K ⊗^L_{FK} D_K) ⊗_{D_K} D_G = D_G`. So `G` is good."
- *Use.* If a hypersurface is one-sided, subdivide the edges of the tree. The stabilizer of a new vertex contains the stabilizer of the edge with index at most 2. So the theorems hold for one-sided cuts, too.

---

*Note of the author.* Additions 2 to 5 are on the pages word for word. The optional step at the end is used, too, instead of addition 1: the definition of the hierarchy allows subgroups of finite index, and one-sided hypersurfaces are allowed. The author of the pages checked this step by hand; it comes from the referee, and nobody else has read it. The sentences on the page that had to be adapted to it were not read again by the referee. File names of drafts were taken out of this report.

*Added later, at the referee's request:* S. Choi, arXiv:2612.19833, was not found by this search. (The remark is about the one search for Theorem 3 named under "Not checked". Choi's Lemma 3.3 is the step for groups that act on trees. The paragraph on Choi at the top of the page was written after this review and was not read by the referee.)
