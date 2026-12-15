# A two-factor amalgam on the actor kernel

Direct proof replacing polynomial representations and the 37 choices. The key is **not** to require the amalgam to carry the actor action: lift only the actor kernel, and check every translate of the finite relator list. The conclusion concerns the actual kernel of the cover. Local comparison: checkout 3044fcd1, `affine-fp2.md`, `deform-judge.md`, `fp2-localtest.md`, `virtual-wreath.md`. No priority claim.

**Theorem.** Let Γ act on X with infinitely many orbits on ordered pairs in X². Let B be any of

* the restricted direct sum A^(X), A any nontrivial group, with Γ permuting sites;
* Sym_fin(X) or Alt_fin(X), with Γ acting by conjugation by its permutations of X.

Put W = B ⋊ Γ. If E is FP₂(k) over any field and π:E → U is onto a finite-index subgroup of W, then **ker π surjects onto the free group of countably infinite rank**. In particular this group is a retract of the kernel, so E contains F₂. The statement holds for integral FP₂, and also when E is a finite-index subgroup of an FP₂ source. No faithfulness, transitivity, bounded valence, finite generation of stabilizers or splitting of π is needed. The pair hypothesis is equivalently infinitely many orbits of unordered distinct pairs: infinitely many vertex orbits already imply infinitely many unordered pair orbits for infinite X.

## A lifting observation

For a finite free marking F → E with kernel R take a finite list L ⊂ R spanning R_ab ⊗ k as kE-module. As usual FP₁ gives finite generation, and FP₂ gives this list by the marked Cayley graph exact sequence 0 → R_ab ⊗ k → (kE)^d → kE → k → 0 and Schanuel comparison. Retain all rose edges; H₀ over the integers is free, so universal coefficients applies in every characteristic. Expand finite module generators in actual relator classes. Equivalently F/⟨⟨L⟩⟩ → E has kernel with vanishing first homology over k.

Suppose F₀ ≤ F contains R and θ:F₀ → P kills **every F-conjugate** of each member of L. If θ(R) is free, then θ(R)=1. Indeed the surjection R_ab ⊗ k → H₁(θ(R);k) vanishes on a k-spanning family, so its target is zero. A nontrivial free group cannot have this property. Neither an action of F on P nor equivariance of θ is required.

## Finite marks and a missing star

E is finitely generated, hence U and W are, hence Γ is and X has only finitely many Γ-orbits: the base components of finitely many generators have finite supports, whose Γ-translates must cover X since B moves or uses every site. In particular X is countably infinite. Write C for the normal core of U in W and Λ = C ∩ Γ; this is a finite-index subgroup of Γ contained as pure actors in U. It has finitely many vertex orbits.

Include generators of Λ among a finite generating list for U. Also include the following pure base templates for each infinite Λ-orbit, with representative r:

* For lamps fix g ≠ 1 in A, choose s ≠ r in the same Λ-orbit, and use g_r g_s⁻¹. This belongs to C because conjugation moving r to s is by an element of C, so the two lamps agree modulo C.
* For permutations use a 3-cycle through r with two other sites in its Λ-orbit. The infinite simple Alt_fin(X) has trivial image in W/C, so this belongs to C as well (also for alternating B).

Complete the list by arbitrary generators of U and mark E by lifts plus finitely many generators sent to 1, correcting any old generators by words in the lifts. Take F,R,L as above. Write the image of each letter, positive or negative, as bγ in W, with b in B and γ in Γ. For any word w, collect actors on the right: its base factors are the b terms acted on by the actor prefix preceding each letter. Let D(w) be the union of the supports of these factors, **before** cancellations. Use fixed word spellings for L.

Declare a pair forbidden if both sites occur in a common Γ-translate of some D(ℓ), ℓ ∈ L, or of a single letter support. This symmetric relation is a finite union of Γ-orbits on X². The set of points in finite Λ-orbits is finite and Γ-invariant (a finite Λ-orbit implies a finite Γ-orbit). Pairs meeting this set have only finitely many Γ-orbits, by finite vertex orbit count and finiteness of the set. Thus infinitely many allowed pair orbits remain between points in infinite Λ-orbits. Taking the first endpoint to one of finitely many Γ-orbit representatives, there is a point y with infinitely many distinct allowed partners Z, all in infinite Λ-orbits; discard y itself. No translated support under consideration meets both {y} and Z. This is a star of missing pairs, not an assumption of an infinite independent set.

## The amalgam and the lift

For S ⊂ X write B(S) for the base elements supported in S. Set

    P₁ = B(X − {y}),   P₂ = B(X − Z),   D = P₁ ∩ P₂,
    P = P₁ *_{D} P₂,    q:P → B  the fold induced by inclusion.

The fold is injective on each factor. Its kernel acts freely on the Bass–Serre tree T of P (vertex stabilizers are conjugates of the factors), so all subgroups of that kernel are free. We do not need q to be onto in advance.

Let F₀ = ker(F → Γ). For a word w of actor product 1 define θ(w) by multiplying its collected base factors in P, each in whichever factor contains it, unambiguous on D. This makes sense because the single-letter supports and all their translates avoid crossing the star. Cancelling inverse letters deletes inverse factors: for bγ the inverse base part is γ⁻¹ acting on b⁻¹, and the prefix after the positive letter includes γ. The same holds in reverse order. Thus the rule respects free reduction. Concatenating actor-trivial words concatenates their lists, giving a homomorphism θ:F₀ → P. Its fold equals the original base image.

In fℓf⁻¹, f arbitrary in F, all collected factors of the middle word lie in a **single** factor of P, since their support union is the translate of D(ℓ) by the actor of f. They multiply to 1 there, by injectivity of the fold on that factor. The prefix and suffix lists cancel because ℓ has trivial actor. Thus θ kills every required conjugate. Since θ(R) lies in ker q, the lifting observation gives θ(R)=1. We have a map from E₀ = ker(E → Γ) onto K = θ(F₀) with q(K) = U ∩ B, carrying ker π **onto** N = K ∩ ker q. Surjectivity onto N follows simply by lifting any n ∈ N to E₀ and folding. This is the only map needed from the source.

## Why N has infinite rank

For any x ∈ Z the translated template at x belongs to K: use a word in the pure Λ marks conjugating the marked template. Its image a belongs to P₁ − D since it uses x and cannot meet y. Likewise the translated template at y gives b ∈ K ∩ (P₂ − D). For lamps their folds commute (at each site both are powers of the same g), so [a,b] belongs to N and is nontrivial by amalgam normal form. For permutations the fold of ab has finite order m, so (ab)^m is a nontrivial reduced word in N. In both cases N is nontrivial, free, and normal in K.

Consider the connected graph N\T with fundamental group N. K acts on it by normality. **Every edge has infinite K-orbit.** Indeed the edges of T are pD, and the assignment NpD ↦ q(p)D into B/D is well-defined and K-equivariant via q. The index [B:D] is infinite: for lamps use different single-site lamps on Z; for permutations D fixes y and B has infinite orbit there. As q(K)=U ∩ B has finite index in B, all its orbits on B/D are infinite (each stabilizer is its intersection with a conjugate of D).

If N were finitely generated, the nonzero cycle space H₁(N\T;k) would be finite dimensional. In a graph these classes are actual finite edge cycles with no boundaries from degree two. The union of their supports would then be a finite nonempty K-invariant edge set, by taking a vector space basis, a contradiction. Thus the rank is infinite, and at most countable since E is countable. Lifting a free basis gives a section onto a free subgroup of ker π. This proves the theorem.

## Variants and limits

* The finite-index source assertion uses restriction of a finite-through-degree-two projective resolution, since the larger group ring is finite free on restriction; integral FP₂ implies FP₂ over ℚ. A finite-index subgroup of the kernel itself still surjects onto a free group of countably infinite rank by taking the image under the displayed epimorphism and Nielsen–Schreier. The kernel cannot be finitely generated, perfect, or amenable. No conclusion that E itself surjects onto a free group follows from this argument.
* A target commensurable with W is covered by restriction to a common finite-index subgroup. If a target has a finite normal subgroup with quotient W (or a finite-index subgroup thereof), compose with that quotient; the original kernel has finite index in the composite kernel. More generally the same conclusion for the original kernel holds for an amenable normal subgroup in place of the finite one: the image of the original kernel is normal in the free quotient of the composite kernel, with amenable quotient, hence nontrivial. A nontrivial normal subgroup of a free group of infinite rank has infinite rank, for instance conjugate a fixed nonidentity word by fresh basis letters and use that any finitely generated subgroup only uses finitely many letters.
* The same support proof works for the mixed base A^(X) ⋊ Sym_fin(X) or A^(X) ⋊ Alt_fin(X) with the natural Γ-action: support is the union of lamp and permutation supports, B(S) is a subgroup, and the permutation templates and index argument apply unchanged. A larger group merely **containing** a shuffler or wreath subgroup is not covered by restriction to infinite index.
* If the action is regular and Γ infinite, ordered pair orbits are indexed by differences, so the earlier two virtual results follow. In a transitive action Γ/H the condition is infinitely many H-double cosets. Having an infinite underlying set alone does not give a missing pair after the finite list. With finitely many pair orbits the method is silent; no converse is claimed. For a non-finitely generated W the hypotheses on the source are impossible. Finite-support base, exact relators, and all conjugates in the lifting observation matter. Nothing here forces a free subgroup in an arbitrary hidden kernel absent such a target.
* Alternative attempts: a Γ-invariant partial graph product for lamps would require controlling its whole fold kernel or enough free projections. For shufflers a Γ-invariant long-range pairing can have many coincident interactions on site neighborhoods; infinitely many pair orbits need not supply separated metric balls. The asymmetric cut avoids both problems. The missing symmetry is paid for precisely by checking all F-conjugates, and the infinite arm Z upgrades one reduced relation to infinite free rank even for lamps of order two.
