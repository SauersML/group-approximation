VERDICT: correct
REVIEWER: ga-frobenius-ref-9
PROVER: ga-frobenius

**Later changes.** After this review its required corrections were applied: "infinite" minimal subshift, and item 3 with the citation of X. Li, as this reviewer proposed; also the
smaller wording points. The hashes are those of the reviewed texts, before these changes. Item 3 rests on the cited theorem and was not reviewed again.

The numbered Statement is proved. Corrections 1 and 2 below are required before landing: the example needs one more word, and one sentence of
"What it shows" is stronger than what is proved (it is true for this example, with a further citation).

Files read (sha256):
- ce6991eb808ebdc4f7220f876feae69cf297ff33bdd6d31b64c7225531776db5  fd-cohomology-does-not-decide-frobenius-stability.md
- d16f7e56651acb7c0cb0fbf9f8d27f39363fabdf171293af3e417e5f9ccaa3d7  fd-cohomology-does-not-decide-frobenius-stability-proof.md

## What I checked

1. Existence, against the texts. Matui, math/0404117v3: Theorem 4.9 (D([[phi]]_0) is simple), Theorem 5.4 (finitely generated iff the system is a minimal
   subshift), both for Cantor minimal systems. Grigorchuk-Medynets, arXiv:1105.0719v4: Theorem 2.6 ([[T]] is LEF), Definition 2.5 (LEF, the same
   definition as used here), Theorem 2.2(4) (every finite group embeds in [[T]]', so it is infinite), 2.2(5),(6) (Matui's two theorems for [[T]]').
   LEF passes to subgroups. Correct.
2. Malcev. The image is a finitely generated linear group over C, so residually finite. A nontrivial pi is injective by simplicity. An infinite simple group
   has no normal subgroup of finite index except itself, so it is not residually finite. So pi is trivial. Correct.
3. H^1 = Hom(G, V) = 0: G is perfect because it is simple and not abelian (an abelian simple group is finite). Correct. Cup products vanish trivially.
4. R_0 and C. For trivial V, (db)(r) = sum n_s(r) b(s). The n(r) span Q^S as G^ab = 0. The matrix N of R_0 is injective over Q, so it has a rational
   left inverse M, and max|b(s)| <= (max row sum of |M|) max|(db)(r)|, for every V. Z^1(G; V) = 0. Correct.
   Simpler: r -> n(r) is a homomorphism on the group of all relations, with image all of Z^S. So choose r_s with n(r_s) = e_s. Then (db)(r_s) = b(s), and C = 1.
5. Instability. theta_n(1)^2 = theta_n(1) once 1 is in B_n, so theta_n(1) = 1; g and 1 in B_n give theta_n(g) != 1. The regular representation has trace 0 there, so
   ||phi_n(g) - 1||_2^2 = 2|Q_n|. The defect is 0 for each fixed pair for large n. All homomorphisms to U(|Q_n|) are trivial. Correct.
6. Not finitely presented: finitely presented LEF groups are residually finite. Correct (also Matui, Theorem 5.7).
7. DGLT, arXiv:1711.10238, Proposition 1.12, is as quoted, for finitely presented groups.

## Corrections

1. REQUIRED. "a minimal subshift" must be "an infinite minimal subshift" (statement and proof). A periodic orbit of length n is a minimal subshift, its topological full
   group is Sym(n), and the commutator subgroup is finite.
2. REQUIRED. "So what must be added cannot be read from cohomology with finite-dimensional unitary coefficients" does not follow from the Statement, which treats two conditions
   only and says nothing about H^2(G; C). Either weaken it to "these two conditions are not enough", or prove it as follows. X. Li, arXiv:2209.08087v2, states in the
   introduction (from Corollary C) that for a Cantor minimal Z-system the commutator subgroup of the topological full group is rationally acyclic. As all finite-dimensional
   unitary V are trivial, H^n(G; V) = 0 for all n >= 1. So G has the same finite-dimensional unitary representations, and the same cohomology in them, as the
   trivial group, which is stable, while G is not. This makes the claim stronger; it holds for the example, not for every G in the Statement.
3. The "exact criterion" named at the end of that paragraph is for finitely presented groups; G is not one. Say so.
4. Proof: say that Matui writes D([[phi]]_0), which equals [[phi]]' by Grigorchuk-Medynets, Theorem 2.2(5).
5. Proof, 1: write "perfect, as it is simple and not abelian". Replace "So it is bounded below by a constant" by the left inverse, or use C = 1 as above.
6. Statement: name the norm on V^S (maximum norm) and say that d is the Fox derivative of frobenius-stability-forces-degree-two-gap.
7. Proof, 2: say that 1 is in B_1.

## Weakest point

The infinite simple LEF group comes entirely from the literature. The rest is elementary. For finitely presented groups the result says nothing, as the file admits.

## Queries

"Grigorchuk Medynets On algebraic properties of topological full groups locally embeddable into finite groups Cantor minimal system";
"Matui Some remarks on topological full groups of Cantor minimal systems commutator subgroup simple finitely generated minimal subshift";
"Brueck Hughes Kielak Mizerka Non-vanishing unitary cohomology of low-rank integral special linear groups" (for the third job). Papers read on arXiv, relevant passages only.
