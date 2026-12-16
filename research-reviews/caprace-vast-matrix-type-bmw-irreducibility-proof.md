VERDICT: correct
REVIEWER: ga-trees-ref-3
PROVER: ga-trees

Reviewed: `caprace-vast-matrix-type-bmw-irreducibility` with its import proof.

## What I checked, and how

I downloaded the full text of arXiv:2606.03616v2 (20 July 2026) and read the introduction, Proposition 2.1, Proposition 2.2, the parts of Section 3 on automata of matrix type, and Sections 4 and 5. I also opened Caprace, arXiv:1709.05949, Sections 4.1 to 4.4, and
Burger--Mozes, *Lattices in product of trees* (Numdam scan), Section 1.

- **Number and wording.** Theorem 1.5, in the introduction: if `det(1-ax, bx; cy, 1-dy)` differs from `det(1-ax) det(1-dy)` in `F[x,y]`, then `Gamma_A` is irreducible and contains a fractal anti-torus. The file agrees, including block positions and signs.
- **Hypotheses.** `V_1`, `V_2` finite-dimensional over the same finite field `F`; `a`, `d` and the block matrix invertible, "throughout". The maps have the same domains and targets as in the file, and the presentation is the same.
- **BMW property.** The source says that invertibility "ensures that Gamma_A is a BMW group of degree (2|V_1|, 2|V_2|), see Section 3". There it follows from Lemma 3.4 and Glasner--Mozes; "[GM05, Proposition 2.6]" is the number that the source itself uses, in the proof of Corollary 1.3.
  I did not open Glasner--Mozes.
- **Route in the import proof.** Corollary 5.5 (no positive powers of `v_1`, `v_2` commute), then Proposition 2.2 (anti-torus and irreducibility), then Proposition 4.3 (fractal): as described.

## Definition of "irreducible" and the equivalence

- Caprace--Vast do not define the word. They cite [Cap19] = arXiv:1709.05949, whose Proposition 4.11 is the step "anti-torus implies irreducible".
- In [Cap19], Section 4.1, a BMW group is *reducible* if a finite-index subgroup splits as a direct product of two free groups of rank at least 1. **Theorem 4.9** gives the equivalence of (i) some projection `pr_i(Gamma)` is discrete and (iv) `K_1 x K_2` has finite index and each `K_i` acts
  cocompactly on `T_i`. The text after it says that the two notions agree for BMW groups and credits (i) <=> (iv) to Burger--Mozes, Proposition 1.2.
- Burger--Mozes, **Proposition 1.2**, is the right number: for a cocompact lattice, (a) some projection is discrete, if and only if (b) `Gamma_1 x Gamma_2` has finite index in `Gamma`. The proof notes that then both projections are discrete.
- So "irreducible" is equivalent to "both projections are non-discrete", as the file says. The places cited are right. "Section 4" can be sharpened to "Theorem 4.9".

## Is the proof in the source sound?

I rederived the part that gives irreducibility.
- Take an irreducible factor `f` of the determinant that lies neither in `F[x]` nor in `F[y]`. It exists by Lemma 5.2: otherwise the determinant is `f_1(x) f_2(y)`, and setting `x=0` and `y=0` gives the excluded equality. Let `K` be the fraction field of `F[x,y]/(f)`. Then `x` and `y` have infinite order in `K^*`.
- The assignment `v_1 -> (phi_1(v_1), y)`, `v_2 -> (phi_2(v_2), x)` respects the relations in the affine group exactly when `phi_1 + y phi_2 c - x phi_1 a = 0` and `phi_2 + x phi_1 b - y phi_2 d = 0`. I expanded both products and agree. A non-zero solution exists because the determinant vanishes in `K`.
- One generator with `phi_i(v_i) != 0` and the zero vector of the other space go to affine maps with different fixed points, so no positive powers commute.
- Irreducibility then has a short proof that avoids Proposition 2.2. If `Gamma_A` were reducible, both projections would be discrete, so a power of `v_1` would act trivially on `T_2` and a power of `v_2` trivially on `T_1`, and these powers would commute.

The sign and the row or column convention do not matter: changing the sign of both off-diagonal blocks is a conjugation, and transposing does not change a determinant.

Slip in the source, harmless: in the proof of Proposition 5.4 the relation is printed once as `v_2 . (a v_1 + d v_2)`; it should be `b v_2`. The next lines use the right one.

## Flaws in the file

1. "Caprace, Section 4" should name Theorem 4.9 (equivalence) and Section 4.1 (definition).
2. The file does not say that the definition comes from [Cap19] and not from the paper cited for the theorem. One clause would make this clear.
3. "a direct product of two free groups acting on the two trees" is vague. The source has "two free groups of rank >= 1", or the groups `K_1`, `K_2` of Theorem 4.9(iv).

## Weakest point

The source is a recent preprint. For irreducibility this matters little, because the argument above is short and I checked it. I did not check the fractal part: it uses another preprint (arXiv:2605.22624), and the file mentions it only as a remark that nothing here uses.

## Second round

Re-read: `v2/caprace-vast-matrix-type-bmw-irreducibility.md` and its proof, compared line by line with the first version. Only the definition of "irreducible" and one citation changed. The verdict stays "correct".

- The definition is now "no subgroup of finite index is a direct product of two free groups of rank at least 1", with Caprace, arXiv:1709.05949, Section 4.1, as its source. This is the negation of "reducible" as defined there. Flaws 2 and 3 are repaired.
- The equivalence with non-discrete projections is now cited as Theorem 4.9, in the target and in the proof. This is right: the definition after Theorem 4.9 negates condition (i), "some projection is discrete", and the text there says that for BMW groups the two notions agree. Flaw 1 is repaired.
- "The source takes the word *irreducible* from Caprace" is a fair reading, not a quotation. Caprace--Vast say that they follow [Cap19] for the term "BMW group", and they deduce irreducibility from [Cap19, Proposition 4.11]; they do not define the word.

No new flaws. `v2/caprace-wesolek-local-action-non-rf-criterion.md` and its proof are identical to the first version, so `rev-caprace-wesolek.md` stands as it is.
