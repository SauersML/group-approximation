# The wall at exponent two

**The picture.** Between hyperbolic groups and groups with quadratic Dehn function there is no group at all. And exactly at
this gap nearly all decidability is lost.

Think of a finite presentation as a finite description of a space. Its Dehn function measures how much area is needed to fill
a loop of length `n`. If the area grows slower than `n^2`, the group is hyperbolic, and one algorithm solves the word problem
for all such groups. From `n^2` on, given a construction of Wagner, one cannot even decide whether the group is trivial, and
no other property of a large natural kind is decidable either. What remains is what one can read off without the word
problem, such as the abelianisation.

This is strange at first, because each single group behind the wall is tame. Its word problem is in NP, and one number `K`
with "area at most `K n^2`" would make everything about the word problem computable. But this number is hidden. It cannot be
computed from the presentation.

## Definition

Let `𝒞` be a class of finitely presented groups. A problem is **solvable on `𝒞`** if some algorithm gives the right answer
for each finite presentation of a group in `𝒞`. The algorithm is told that the group lies in `𝒞`. It is not told why.

A **Markov property of `𝒞`** is a property that some group in `𝒞` has, while some other group in `𝒞` embeds in no group in
`𝒞` with this property. Examples: trivial, finite, abelian, amenable, free, torsion-free, hyperbolic, residually finite.

## First theorems

**All or nothing** (`killing-one-word-collapses-a-rel-hyperbolic-overgroup`). *Let `𝒞` be closed under free products and
under passing from a group to finitely presented groups hyperbolic relative to it. Then either the word problem is solvable
on `𝒞` by one algorithm, or no Markov property is solvable on `𝒞`.*

The proof is one construction. Given a group `Γ` and a word `c`, make every generator equal to a long product of conjugates
of `c`. If `c` is trivial, everything collapses. If `c` is not trivial, small cancellation shows that `Γ` survives, inside a
group that is hyperbolic relative to `Γ`. The collapse is an old idea of Rabin, and the version with small cancellation was
used by Coulon and Gruber for periodic groups. What is useful here is that it does not disturb the geometry.

**The wall** (`no-markov-property-is-decidable-at-quadratic-dehn-function`, given the construction in a preprint of Wagner).
*For `d ≥ 2`, no Markov property is solvable on the class of finitely presented groups with Dehn function at most `K n^d` for
some `K`. For `d < 2` these groups are hyperbolic, and the word problem and triviality are solvable.*

For `d ≥ 10` published theorems are enough (`adian-rabin-exponent-ten`). To reach `2` we use the construction of Wagner. It
turns a machine that recognises the relators of a group into a finitely presented group with small Dehn function that
contains the first one. We take a machine with two doors. The first lets one fixed long word through. The second lets one
generator through, but only if a given computer program halts. If the program does not halt, the second door has no effect,
and the Dehn function is quadratic. If it halts, the generator dies, and then everything does.

## Open problems

1. **CAT(0) groups.** These groups act properly and cocompactly on nonpositively curved spaces, and they have quadratic Dehn
   functions. Is the word problem solvable for all of them by one algorithm, from the presentation alone? Is triviality? We
   do not expect that our groups are of this kind. For automatic groups the answer is yes, by a search for an automatic
   structure.
2. **How hidden is `K`?** Let `K(N)` be the largest constant needed for the groups with quadratic Dehn function and a
   presentation of length at most `N`, with a suitable normalisation. No computable function bounds it. Does it grow as fast
   as the busy beaver function, or faster? Deciding whether a finite presentation has quadratic Dehn function at all is
   another question of this kind. What is its place in the arithmetical hierarchy?
3. **Other walls.** Take another scale of finiteness or geometry: conjugator length, filling length, growth of the
   homological Dehn function, distortion. Where is the wall for each? Is there a natural class with solvable word problem by
   one algorithm that is not closed under relative hyperbolicity, and with some decidable and some undecidable Markov
   properties?

## Who can use it

- *Topology.* A closed manifold of dimension at least `4` can have any finitely presented group as fundamental group. Its
  Dehn function is the isoperimetric function of the universal cover. So a bound of the form "discs of area at most `K n^2`,
  for some `K`" does not make simple connectivity decidable. A bound with a known `K` does.
- *Complexity theory.* The classes are promise problems in which each instance is in NP and the advice is one number.
- *Computer algebra.* Programs that prove hyperbolicity search for a certificate. For quadratic Dehn functions there can be
  no complete system of certificates that also gives the constant.

## What was known

Rabin and Adian: no Markov property is decidable for all finitely presented groups. Coulon and Gruber: the same among groups
with `x^n = 1`, for suitable large `n` ([arXiv:1705.09651](https://arxiv.org/abs/1705.09651)). Gromov: Dehn functions below
`n^2` are linear. Olshanskii and Sapir: for quadratic Dehn functions the conjugacy problem can be unsolvable
([arXiv:1809.00280](https://arxiv.org/abs/1809.00280)), and the isomorphism problem is unsolvable
([arXiv:2012.10417](https://arxiv.org/abs/2012.10417)). Wagner: groups with quadratic Dehn function that contain infinite
torsion groups, and the general construction ([arXiv:2010.05381](https://arxiv.org/abs/2010.05381),
[arXiv:2509.17841](https://arxiv.org/abs/2509.17841)). On 2026-12-16 we searched the web, arXiv and Zenodo and found no
earlier statement of the two theorems above. We claim no priority.
