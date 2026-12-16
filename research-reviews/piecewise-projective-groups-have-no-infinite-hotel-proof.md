VERDICT: correct
REVIEWER: ref-hotel
PROVER: ga-arithmetic

**Verdict.** Both pages are correct as they stand now. The proofs of the theorem and of the two corollaries are complete. Nothing must be changed.

"Claim" is `piecewise-projective-groups-have-no-infinite-hotel.md`, "proof" is `piecewise-projective-groups-have-no-infinite-hotel-proof.md`. I read them twice completely. By the author's count the final version has 7894 characters (claim) and 12206 characters (proof). All checks were done by hand, without programs. The reviewer is an AI agent.

**The first reading** found no gap in the proofs, but gave the verdict "gap" for three faults of wording (1 to 3 below) and named nine smaller points. All twelve are repaired. The second reading checked the changed places and found nothing false in them.


# Faults of the first reading, all repaired

Line numbers are those of the version read first.

1. *Claim, line 22 ("In words"): repaired.* It said that commuting copies of the element `a` on a line move disjoint sets of points. This is false: `x -> x+1` is a commutator in the affine group, its conjugates `x -> x+k` commute, and each moves every point. The text now asks that the copies of the whole group `P` commute.
2. *Claim, line 5 (title): repaired.* The same fault. The title now speaks of copies of a group, and of commutators that are trivial in all but finitely many copies.
3. *Proof, line 84: repaired.* `p` and `q` must be greater than 1.
4. *Claim, line 22, last sentence: repaired.* "Not germs or rotation numbers" is gone; the proof uses translation numbers.
5. *Proof, section 6: repaired.* The example with two groups now has the version with `n` groups.
6. *Claim, line 26: repaired.* The exact border on the line is now stated.
7. *Claim, lines 24 to 29: repaired.* The page now says that the copies of the whole group must commute, with an example.
8. *Claim, line 31: repaired.* The reason why `F` has no finitely generated perfect subgroup except the trivial one is given.
9. *Claim, line 39: repaired.* The map is now called `g`, it is the identity outside `[0,1]`, and the conclusion is stated for permutations of the nodes that induce `g` on the ends.
10. *Proof, line 5 (title): repaired.* "Of its own" is gone.
11. *Proof, line 52: repaired.* The index 0 is now introduced.
12. *Proof, line 64: repaired.* The text now says that the two factors of `a_oo` commute.


# Check of the changed places

- *Title and "In words".* What they say is (2.1) and the theorem. "In each room" is meant for the rooms in which `a` is not trivial.
- *The border on the line.* An orientation-preserving homeomorphism `h` of the line and `h^n`, `n >= 1`, move the same points. So `phi(a_k)` is trivial exactly if its `n`-th power is, and `phi(a_oo)` and its `n`-th power have the same support. If `a^n` is in `[P,P]`, the statement for `a^n`, with the inequality, gives the one for `a`. If no such power is in `[P,P]`, the image of `a` in `P/[P,P]` has infinite order, and it stays non-trivial in the rational vector space made from this group; a linear map to the rational numbers gives the homomorphism to the translations. The translations are a tame group. Correct.
- *The copies of the whole group commute.* With `b_k = b_oo = b` all other hypotheses hold. As `P` is not abelian, there is `a != 1` in `[P,P]`. Correct.
- *`F`.* All generators are the identity to the left of `p`, so they fix `p`. The slope to the right of `p` is multiplicative, and a generator whose support begins at `p` has a slope different from 1 there. Correct.
- *Attempts.* The matrix of `g` has determinant 2. If `g` agreed on an interval with an element of `PSL_2(Z)`, the two matrices would be proportional and 2 would be a square of a rational number. Correct.
- *Proof, (2.1) and section 3.* The two additions are right.
- *Section 6 with `n` groups.* The rotation that adds 1 in place `i` maps the arcs with number 0 in place `j != i` to such arcs, so it commutes with the map of `B_j`. Where two of the maps both act, both are `f`. The commutator of the map of `B_i` with its rotation is `f` or its inverse on the arcs with two different numbers in place `i`, and its conjugates reach all arcs. Correct. For the projective line with the rotations of `PSO(2)` all maps are piecewise projective.


# Check of the proof

## Cyclic order, and the examples

Permutations of a finite set that keep its cyclic order are the rotations of this set, for two elements the group of order two. So `Z(h)` is cyclic, and only the identity has a fixed element. This also holds if `supp(h)` is empty or the whole circle.

The examples are tame. A projective piece is the identity or has at most two fixed points, for any ring of real numbers. If an analytic piece has infinitely many fixed points, they accumulate at a point of the piece, and the map is the identity on the piece, as this is compact and connected. The condition at the end points and at infinity is needed, and it is stated.

## Section 1

- **(1.1)** `Z(b)` is abelian, so `D_1` acts trivially on `Comp(b)`, preserves each component and fixes the end points. There are finitely many components, so these are all boundary points. Correct.
- **(1.2)** `I` is connected and contains no boundary point of `supp(b)` for `b in B_2`. This gives `I` in `J`, and the exchanged argument `J` in `I`. *Each* element of `B_1` and `B_2`, not only of the commutator subgroups, moves all points of `I` or none; (1.3) needs this. If `I = M`, then `B_1` acts freely, so it is abelian and `D_1` is trivial. Correct on the line and on the circle.
- **(1.3)** Step by step:
  - The component of `supp(d)` at `x` is exactly `I`.
  - The stabilizer `K` of `I` is the kernel of the action on `Comp(d)`, because only the identity of `Z(d)` fixes a component. So `B_1/K` is cyclic and `D_1` lies in `K`.
  - `K` acts freely on each `I_i`, by conjugation with `t` and (1.2). So the induced groups are abelian.
  - `d` moves the points of all `I_i` in the same direction, as `t` commutes with `d` and preserves the orientation. So the coordinates with `d(y) = y+1` exist.
  - The translation number does not depend on the coordinate, as two such coordinates differ by a map that commutes with the translation. It is additive on commuting elements. Its sign is the direction, by the periodic function `k(y) - y`.
  - `r_j(t k t^-1) = r_i(k)` holds, so the sum `r` over the whole orbit is invariant under `B_1`. `K/K'` is central in `B_1/K'` with a cyclic quotient, so `B_1/K'` is abelian and `r(u) = 0`.
  - As `r_1(u) != 0`, another summand has the opposite sign. Correct. On the line the orbit has one element, which is the contradiction.
- **(1.4)** `v` fixes the boundary points of `supp(u)` by (1.1), so a component of `supp(uv)` that meets `supp(u)` lies in it. The three cases (`v` fixes `x`; same direction; opposite directions) are complete. In the third, `u` and `v` have the same direction on `tI`, and both preserve `tI`. Correct.

## Section 2

`I` is the component of `supp([P_0,P_0])` at `y`, for each `k`. If `P_k` and `P_l` induce the same group of permutations of `Comp(u_0)`, the element `s` of `P_l` with `sI = tI` commutes with `u_k`, so `u_k` has the same direction on `I` and on `tI`, against (1.3). So `k -> M_k` is one-to-one, and there are only finitely many subgroups. Correct. It is used that the groups commute in pairs, which is a hypothesis.

## Section 3

- `b -> b_oo b_k^-1` is a homomorphism: correct. `a_k` and `a_(k)` are in the commutator subgroups of the images.
- Each `k` with `a_k != 1` gives a component of `supp(a_oo)` in `supp(a_k)`. If infinitely many `k` had the same component, a point in it would be moved by infinitely many `a_k`, against (2.1). Correct.
- The inequality on the line, and for perfect `P` on the circle: correct. There `P_k` acts trivially on the components, so `tI = I`.
- The inequality is stated only in these two cases. This is right, as the proof does not give it in general on the circle.

## Section 4, Corollary 1

- I used the criterion as it stands in `nonhyperlinear-by-copies-of-a-perfect-group.md`. (H4) contains both commutation hypotheses, (H0) gives `a in [P,P]`, and (H3) with the definition of `a_o` gives that `a`, `a_o`, `a_k` are conjugate in `G`. So `phi` is trivial on `A`.
- Central extensions: `psi(A)` is central, so abelian. `P_k` lies in `A`, as the maps go from `P` to `A`. So `psi(a_k)` is in the commutator subgroup of an abelian group, and `psi(a) = 1`. Then `psi(c) = 1`. Correct.
- The case `P = A` is included. The group of all lifts is a central extension by the integers, and a smaller group of lifts is a central extension of its image. Correct.

## Section 5, Corollary 2

`phi(s)` and `phi(s_o)` commute, have square 1 and are conjugate. On the line both are trivial; on the circle they lie in a cyclic group with at most one element of order two. So they are equal, `z_o = z u` with `u` central, and `c = 1`. Correct. Only (H2) is used.

## Section 6

Correct, see above. So commuting commutator subgroups on the circle need not have disjoint supports, and (1.3) cannot be replaced by such a lemma.

## The other sentences of the claim page

- *Theorem and corollaries as stated:* true.
- *"Commutators", on the circle:* true. The group of rotations is divisible, so its homomorphisms separate the elements of `P/[P,P]`, and it is tame.
- *"Finitely many pieces", and the map `b -> b_oo`:* true. The copies of `F'` on the intervals `(k,k+1)` satisfy all hypotheses, and `F` contains commuting copies of `F'` on the intervals `[1-2^-k, 1-2^-(k+1)]`.


# Attempts to break the theorem

1. *Section 6 as a hotel with two rooms, `p = 2`, `q = 3`.* Let `a_1` be `f` on the arcs `(0,j)` and its inverse on `(1,j)`, and `a_2` the inverse of `f` on `(i,0)` and `f` on `(i,1)`. The product is the identity on `(0,0)` and `(1,1)`, and moves the points of the other four arcs. So the two copies cancel on some arcs, but not on all, as (1.4) says.
2. *More rooms on the same arcs.* With `n` pairwise coprime numbers one gets `n` rooms that share every arc. Infinitely many rooms would need infinitely many arcs, so the maps would not be tame. This is what (2.1) says.
3. *Two rooms with the same group of permutations.* An element of one room carries `I` to `tI` and commutes with the other room, so the other room has the same direction on both, and the sum of its translation numbers cannot be 0. No example.
4. *One room permutes the arcs and the other does not.* The second has only one summand in (1.3), so the commutators of the two rooms do not act on a common interval.
5. *The line, solvable groups.* Copies of the affine group on the same interval do not commute as groups. Commuting groups whose commutators share an interval would act freely there, so they would be abelian there.
6. *`a` outside `[P,P]`.* Rotations on the circle and translations on the line break the statement. So the hypothesis is sharp, as the page says.
7. *Lifts to the line.* These groups are not tame. Corollary 1 treats them as central extensions.


# What I did not check

- the commits that are named, and who asked for what;
- arXiv:2610.25415 and `almost-symmetries-of-a-sofic-group-are-sofic`;
- `thompson-v-is-sofic`, `lodha-moore-not-sofic-from-thompson-f-not-sofic`, and the web search;
- the text of the older criterion in `lamps.tex`; I know it only from the description in `nonhyperlinear-by-copies-of-a-perfect-group.md`;
- the paper of Brin and Squier; the reference is right as far as I remember it.
