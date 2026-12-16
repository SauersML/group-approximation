---
rg: 2
id: reflexive-banach-spaces-have-fixed-point-property
kind: claim
title: "In a reflexive Banach space every map of a closed bounded convex set to itself that does not increase distances has a fixed point (OpenAI)"
---
**ESTABLISHED (literature import)** by `reflexive-spaces-have-fixed-point-property-via-openai`. The theorem is due to
OpenAI, [*Fixed Points of Nonexpansive Maps in Reflexive Banach Spaces*](https://github.com/openai/math/tree/main/preprints/Fixed-Points-of-Nonexpansive-Maps-in-Reflexive-Banach-Spaces-September-24-2026), 24 September 2026.

**In plain words.** A map that never moves two points further apart need not have a fixed point, already on simple sets in some Banach
spaces. If the space is reflexive and the set is closed, bounded and convex, it always has one.

**Statement.** Let `X` be a real reflexive Banach space and `C` a nonempty closed bounded convex subset.
1. If `F : C -> C` satisfies `||F(a) - F(b)|| <= ||a - b||` for all `a`, `b`, then `F` has a fixed point.
2. If `S` is a family of such maps that commute pairwise, then they have a common fixed point, and the set of common fixed points
   is the image of a map `C -> C` of the same kind that leaves it pointwise fixed.

**History, as told in the paper.** Part 1 was known for uniformly convex spaces (Browder; Goehde), for sets with
normal structure in reflexive spaces (Kirk), for reflexive subspaces of `L_1` (Maurey), for reflexive spaces with a 1-unconditional
basis (Lin) and for uniformly nonsquare spaces (Garcia-Falset, Llorens-Fuster and Mazcunan-Navarro). Every reflexive space has some
equivalent norm with this property (Dominguez Benavides); new is that every equivalent norm has it. In `L_1` weakly compact convex
sets are not enough (Alspach). Hanebaly had proposed proofs of the same assertion earlier; the paper notes that a recent text still calls the question open.

**What it gives us.** Part 2 holds for abelian groups: if an abelian group acts on `C` by isometries, which need not be affine, it
has a common fixed point. For affine isometric actions of any group on such a `C` this is the older theorem of Ryll-Nardzewski. For
nonabelian groups and maps that are not affine the paper says nothing, but solvable groups follow by induction on the derived length
(our remark). Let `N` be the commutator subgroup of `G` and `R` a map as in part 2 from `C` onto the fixed points of `N`. The maps
`c -> g(R(c))` with `g` in `G` commute pairwise, because `N` is normal and fixes the image of `R`. By part 2 they have a common fixed
point, and it is a fixed point of `G`; the fixed points of `G` are again such an image of `C`.

**Not said.** The converse, that spaces with this property are reflexive, is not claimed. It is false: P.-K. Lin gave `l_1` an
equivalent norm with this property (2008; not from the paper).
