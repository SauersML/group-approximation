VERDICT: correct
REVIEWER: ref-hotel
PROVER: ga-arithmetic

**Verdict.** Both texts are correct as they stand in the third version, which I read completely again. The proofs of the lemma, the theorem and both corollaries are complete. Nothing must be changed.

**What the earlier readings found.** No reading found a gap in the proofs. The first found five sentences of the claim page that were false as written: the title and the `distinct_from` line (Thompson's `F` does contain infinitely many commuting copies of `F'`, and one element shifts them all), the examples without "orientation-preserving", "the same holds" in Corollary 2, and rooms described as intervals. The second found one: in "In words" the lemma was stated without its finiteness condition, which is false (example 2 below); my own first proposal had left this condition out too. All six are repaired, and the smaller points are in.

"Claim" is `piecewise-projective-groups-have-no-infinite-hotel.md`, "proof" is `piecewise-projective-groups-have-no-infinite-hotel-proof.md`. All checks by hand, no programs.


# Changes since the second reading

- *Claim, line 24.* The condition "If all maps have finitely many pieces" is there, and the sentence is now the lemma. "An interval of its own in which it moves every point, with fixed points at the ends" is what the proof shows for each room in which the guest does something. The count of fixed points is right: a piece on which `a_oo` is the identity contains no such interval, and each other piece has at most two fixed points.
- *Claim, line 29.* "if `a != 1`" is there. Right.
- *Proof, line 17.* The local coordinate is now used near a fixed point, together with the piece being compact and connected. This is a complete argument in short form: infinitely many fixed points in a piece accumulate at a point of the piece, `h(x) - x` is zero near it, and the set of such points is open and closed in the piece, so `h` is the identity there.
- *Proof, line 55.* (H2) now belongs to `A`. Right.


# What I checked

## The claim page

- *Title and line 7.* True. Commuting copies have disjoint supports, and an element that preserves each of them and acts non-trivially in infinitely many has infinitely many components in its support.
- *Setting and examples.* Subgroups of tame groups are tame. Projective pieces are the identity or have at most two fixed points, for any ring of real numbers. Piecewise linear maps of the line are projective on each piece; those of the circle are covered by the analytic case. The condition at the end points and at infinity is needed for analytic pieces, and it is stated. The groups of Monod, of Lodha and Moore, `F` and `T` have finitely many projective pieces.
- *Corollaries.* As stated, true and proved.
- *"Both hypotheses are needed".* A group that is not perfect has a non-trivial homomorphism to the circle group, because this group is divisible; the rotations are a tame group, as each support is empty or everything. The copies of `F'` on the intervals `(k,k+1)` satisfy all hypotheses, and all `a_k != 1` if `a != 1`. `F` contains infinitely many commuting copies of `F'`, on the intervals `[1-2^-k, 1-2^-(k+1)]`.
- *What this does not say, what is known.* Right as warnings. `F` and `T` are subgroups of `V`, so the preprint on `V` covers them, and it makes the hypothesis "`F` is not sofic" false.

## The lemma

- Hoelder's theorem as quoted is correct. The circle case follows from the line, as the lifts of a free action on the circle act freely on the line.
- (1) A group that commutes with `b` permutes the finitely many components of `supp(b)`; on the line trivially, on the circle through a cyclic group, also for two components. A perfect group acts trivially, preserves each component and fixes its end points, and these are all boundary points.
- (2) `I` is connected and has no boundary point of `supp(b)`; this gives `I = J`, also if `I` is all of `M`.
- (3) `B_1` preserves `I` with two, one or no end points, acts freely on it, and is abelian there, so trivial. Contradiction.

## The theorem

- Passing to the image of `phi`, and the homomorphism `a -> a_oo a_k^-1`: correct.
- (*): `a_k` maps `U_k` to itself, `a_(k)` is the identity there, and `a_oo = a_(k) a_k`. By continuity it holds on the closure.
- If `W_k` is everything, all other copies are trivial. Otherwise `W_k` has one or two end points in `M` (half-line, circle without a point, bounded interval), `a_oo` fixes them, and `C_k` lies in `W_k`. Different `k` give different components.

## Corollary 1

- 1.1 of the other proof is correct, so the theorem applies to `L = G`. The elements `a`, `a_o`, `a_k` are conjugate in `G`, so `phi(a) != 1` would give infinitely many `phi(a_k) != 1`.
- Central extensions: `psi(A)` lies in the centre, so it is abelian and perfect, so trivial. Then `psi(z_o) = 1`, and `z_o x = c x z_o` gives `psi(c) = 1`.
- The group of all lifts is a central extension by the integers; a smaller group of lifts is a central extension of its image.

## Corollary 2

- `phi(s)` and `phi(s_o)` commute, have square 1 and are conjugate. On the line both are trivial; on the circle they lie in a cyclic group with at most one element of order two. So they are equal, `z_o = z u` with `u` central, and `c = 1`.
- "Orientation-preserving" is needed for this proof: two reflections of the circle in perpendicular axes commute, are conjugate by a quarter turn and are different.


# Attempts at a counterexample

1. *Diagonal actions on finitely many intervals:* a commuting perfect group fixes each interval, and Hoelder finishes.
2. *Diagonal actions on infinitely many intervals:* blow up the dyadic points of `(0,1)` to intervals; one copy of `F'` acts in the same way in all of them, a second copy permutes them. They commute and their supports overlap. So the lemma needs tameness. It does not touch the lemma as stated.
3. *Full support on the circle:* two commuting perfect groups would both act freely, so both are trivial.
4. *All lifts of `T`:* the centre has full support but is not perfect. For two commuting perfect groups of lifts with non-trivial images in `T` the supports are disjoint on the line too, because a perfect group has no non-trivial homomorphism to the integers. If one image is trivial, that group is central, so trivial.
5. *Equality:* `A = F'`, rooms `(1,2), ..., (n,n+1)`, `supp(a)` connected, all other copies trivial: both sides are `n`. The bound is sharp.
6. *One room is everything:* `A = T` on the circle, `a_1 = a_oo = a`, all others trivial: the left side is 1 for `a != 1`.
7. *Interlaced rooms:* `A = F'` in room 1 on `(0,1)` and `(2,3)`, in room 2 on `(1,2)`: the right side only grows.
8. *`A` infinitely generated:* the direct sum of copies `P_k` of `F'` on disjoint intervals, `a_k` the component in `P_k`, `a_oo = a`. Infinitely many `A_k` are non-trivial, but for each `a` only finitely many `a_k`. This fits the theorem.


# What I did not check

- `lamps.tex`: I know the older criterion only from line 27 of `criterion.md`. Corollary 2 is correct as stated; that the older form contains (H2) in this form I take from there.
- The pages `thompson-v-is-sofic` and `lodha-moore-not-sofic-from-thompson-f-not-sofic`, and the web search.
- The paper of Brin and Squier: the reference is right as far as I remember it.
