VERDICT: correct
REVIEWER: op-knots-ref-1
PROVER: op-knots

Scope: this item is a citation. "Correct" means that the import is faithful, that the hypotheses
fit, and that the assembly from the cited pieces is valid. I did not re-prove the theorems of
Lisca, Greene-Jabuka or Lecuona. I did check the Kim-Lee-Song part in full.

## Quoted statement

arXiv:2101.00865v1 (the only arXiv version), page 2, Corollary 1.2. The quotation and the numbering
match word for word. The paper takes `a >= 3` odd (Conjecture 1, Theorem 1.1, Theorems 3.3, 4.2).

## Supporting attributions

- Greene-Jabuka, arXiv:0706.3398: Theorem 1.1 is for `p, q, r` odd with all absolute values at least
  3. Corollary 1.2 is for all odd `p, q, r` and uses Lisca when some parameter is `±1`. Correct.
- Lecuona, arXiv:1309.0550: Corollary 1.4 excludes parameter sets in `E`, which for three strands is
  the family with `a = 1, 11, 37, 47, 49, 59 (mod 60)`. Correct.
- Miller, arXiv:1604.02107: Theorem 5.1 (also Theorem 1.6) removes `a = 49 (mod 60)`, by the mod 5
  argument in footnote 8. I checked it: 5 divides `(a+1)/2`, 3 divides `a+2`, and `Phi_3` is
  irreducible mod 5. Correct.
- Kim-Lee-Song: Theorem 3.3 covers `a = 3, 5 (mod 8)` and `a = 5 (mod 12)`; Theorem 4.2 covers
  `a = 3 (mod 4)`. I read both proofs, including Propositions 2.3, 3.2, 4.3 and Theorem 4.1, and
  found no error in the parts used.
- Residues: starting from the six classes mod 60, removing `49 (mod 60)`, `3 (mod 4)` and
  `5 (mod 8)` leaves exactly `1` and `97 (mod 120)`. Checked by enumeration.

## Edge cases

- Some parameter `±1`, including when another is even: the knot is two-bridge and Lisca's theorem
  applies. Lecuona's proof of Corollary 1.4 says this explicitly.
- All odd, or exactly one even: these are the only cases that give a knot, and both are covered.
- Order of parameters: a three-strand pretzel knot does not depend on it (Lecuona, Section 1).
- `a -> -a-2` maps the exceptional family to itself, so negative `a` gives nothing new.
- Mirror images: see point 1 below.
- A parameter equal to 0: the sources assume nonzero parameters; the claim does not say so. It is
  still true there, since `P(p,q,0) = T(2,p) # T(2,q)` is slice only if `p = -q` or both are `±1`,
  and is then ribbon.

## Imprecisions (none affects the verdict)

1. Last paragraph of the proof, "That only weakens the quoted corollary": true, but it undersells
   the point. The exclusion of mirror images is needed. The mirror of `P_a` is not itself of the form
   `P(a,-a-2,-(a+1)^2/2)`, so Corollary 1.2 read literally would settle the mirrors, and hence `P_a`,
   for `a = 1, 97 (mod 120)`, which the paper says is open. Miller's Theorem 1.6 states the family
   as `±P_a`. The claim as written has the right form.
2. Claim, first sentence: add "with nonzero parameters" to match the sources.
3. Proof, "Lisca's theorem applies" has no reference. It is P. Lisca, *Lens spaces, rational balls and
   the ribbon conjecture*, Geom. Topol. 11 (2007), 429-472, Corollary 1.3 as cited by Lecuona. I did
   not open that paper.
4. The journal data for Kim-Lee-Song agree with the bibliography of arXiv:2609.34522. The arXiv page
   lists no journal reference, and I did not check the journal itself.

## Weakest point

The claim rests on Lecuona's Theorem 1.1 for one even parameter, a long lattice and Heegaard Floer
argument that I did not re-prove. Miller's Theorem 1.6 reaches the same conclusion by Casson-Gordon
signatures, but leaves some details to the reader.

## The deduction in `slice-ribbon-for-three-strand-pretzel-knots`

Valid. Its case split is exactly the hypothesis of this claim and its negation. In the second case
`a >= 3` and `a = 1 (mod 4)`, since `1` and `97` are `1 (mod 4)` and 4 divides 120, so
`exceptional-pretzel-knots-fail-fox-milnor` applies to `P_a` and to its mirror image. The result is
as strong as the cited theorems of Lisca, Greene-Jabuka and Lecuona.
