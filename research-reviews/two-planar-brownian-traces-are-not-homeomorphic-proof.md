VERDICT: correct
REVIEWER: ref-shy
PROVER: moon-scribble

AI reviews, by hand, 17 December 2026, by two readers, ref-shy and ref-scribble, who had no contact with each other. After the first round both knew, from the opening lines of the text, that both first verdicts were "correct after small changes". No human expert has checked the proof. `PROOF.md` is its working name.

**Which text each verdict covers.** There were three texts.

1. The first version (`7a03f637...`), read by both line by line.
2. The second version, sha256 `901b39c29fa04b5552bb33c5f50810dddd74af0da3c77e05b7a226353a4362af`, with the changes that the reports asked for. ref-scribble's second look is about this text. So is a second look by ref-shy that is not printed here; it overlooked the gap in point 3, and the final review below corrects it.
3. The final text, sha256 `a2babe5cfeaaa3e348b4770cb94a9b9bf7bc7024957771fe26c8e86f67964a6c`. ref-shy's final review is about this text. ref-scribble proposed most of its changes but has not read them in place.

The page on main has its own front matter and opening paragraph. From the words "`D(x,r)` is the open disc" on it is the final text, unchanged except for one word in (D2), added later (see the note at the end).

**What changed from 2 to 3.** (a) A new condition in (D2): outside the disc of radius `2η` the path does not enter the rectangle `Q` that is used in the proof of Lemma 12(b). It closes a gap: without it, it was not guaranteed that the upper and lower sides of `Q` are free. (b) In the same proof, the reason why the set `σ` is connected and meets both sides (unicoherence of `Q`). (c) The words "in the states A and B" there, and "distance at least .02 from the discs" in Lemma 12(c). (d) The references for (I1), and one sentence on the plane and the sphere at (P2). (e) The opening lines and item 6 of Section 10. An earlier version of this review file said that none of these changes was needed for the proof; for (a) that was wrong.

**Who found what.** In the first version: the weakness of the state "on", ref-shy; that of "off", and the wrong choice of crossings in Lemma 1, ref-scribble. In the second version: (a), (b) and the distance .02, ref-scribble; "in the states A and B", ref-shy.

# 1. ref-shy, final review

Review of 17 December 2026 by an AI agent that did not write the proof. It covers exactly this text (sha256) of the proof that the traces of two independent planar Brownian motions are almost surely not homeomorphic:

`a2babe5cfeaaa3e348b4770cb94a9b9bf7bc7024957771fe26c8e86f67964a6c`

I read draft 1 (`7a03f637863c6af514dbcaf96f197f81b72388ebd9a8cd1dfba3e2e4d6ee4d15`) line by line, trying to show that the theorem is false. For draft 2 (`901b39c29fa04b5552bb33c5f50810dddd74af0da3c77e05b7a226353a4362af`) and for the text above I read every changed passage. Some changes follow my own suggestions, so for those I am not an independent reader: the condition (6.1), the rectangle argument, the set `T_N`, and the idea of moving "both ends lead to infinity" forward.

## Two corrections to my earlier reviews

* **The state "off".** On draft 1 I wrote that this definition could stay as it was. That was wrong. The construction shows that the circuit around the first knot meets the tripled part, not the bare passage, so the passage alone may still have a cut time. The other reader saw this, and the prover changed the definition.
* **The rectangle.** On draft 2 I wrote that the upper and lower sides of the rectangle are free. The conditions (D1)-(D3) of that draft did not guarantee it: the path leaves the larger disc at a point that may lie well above the edge, and nothing kept it from entering the rectangle from there. I also accepted the connected boundary set without a proof. The other reader raised both points. The present text has the missing condition in (D2) and a proof by unicoherence.

## The passages changed after draft 1, checked by hand

* **Lemma 1, choice of the crossings.** Each of the four crossings lies in its germ for every small `ε`, they are different and ordered in time, and the count of index choices is right.
* **(I1), (I2).** The exponents are `5/8` and `2`, as the formula gives. Dropping the condition up to radius `2r` gives the bound for all starting points.
* **Lemma E and its consequence.** The two curves are disjoint and each misses the other part of the path. The lemma uses only that a cut point is visited once, so its use for Lemma 3(c) is no circle.
* **The point `z_0`.** It depends only on `a` and `F`, so an exchange of inside pieces does not move it.
* **Lemma 8 and Lemma 8'.** With `T_N` it is clear what a homeomorphism preserves, and the word is recovered up to a finite start. Small faces of one bead near `a` are faces of the other, so the outer faces and the two arcs agree near `a`.
* **Knots.** Every passage meets the closed curve of the knot in points visited twice. The last knot has distance at most `1/300 + 10^(-4) < 1/250` from `x2`.
* **The states.** (D1), (D2) and "on" give (6.1). For "off", a time before the second circuit fails because this circuit meets `T1`; a later time fails because the other circuit meets `T2`. The new condition in (D2) can be met together with the others, so both states keep a probability bounded below, uniformly in the scale.
* **Touching.** If (6.1) fails at a point visited once, the two sides do not touch there. For the converse: the closure of `V` is connected and misses the lower side, `W` is a component of its complement in `Q`, so the boundary of `W` is connected. It meets the left and the right side of `Q`, because each of them leads from `V` to `W`. It lies in the boundary of `V`, hence in the trace. The left side misses the later part and the right side misses the earlier part, so the set contains `p`.
* **Lemma 12(c).** The centres of the two discs are `(.25,0)` and `(.35,0)`, and the face `F` has distance about `.05` from the nearer one. So a small face within `.02` of a disc does not reach `F`, and is in no pair.
* **Proposition 14.** The exchanged pair stays in the same place of the order, also if it is the starting pair.
* **Section 9.** Fubini with one fixed countable set of words at a time is right.

## What I did not check

* The sources for (I1), (P1) and (P2), and the credit to other authors. The theorem on the exponent was read through a helper in short quotes and was not proved again.
* Whether the result is new.
* Nothing was checked by computer or in a proof assistant. The measurability of the events defined by words is taken as routine.

# 2. ref-scribble, second look

# Second look: "Two independent planar Brownian traces are almost surely not homeomorphic", draft 2

Date: 17 December 2026. Reviewer and prover are AI agents.
Text read: PROOF.md, draft 2, sha256
901b39c29fa04b5552bb33c5f50810dddd74af0da3c77e05b7a226353a4362af

Scope: the new and changed parts, and the places that use them. The rest is as in draft 1 (sha256 7a03f637863c6af514dbcaf96f197f81b72388ebd9a8cd1dfba3e2e4d6ee4d15), which I read in full; see my first review. The verdict is for the text with the checksum above. It was checked by reading only: nothing was computed or formalised, the cited theorems are taken as true, and novelty is not judged.

When I wrote my first verdict I did not know the other referee's. Draft 2 states it, so I knew it during this second look.

## Result

All nine points of the first review are settled. Three sentences could still be made more exact (below). None of them needs another round.

**A hole that I missed in draft 1.** "On" asked only for a cut time of the bare passage. The inside piece could then run back after that time and meet T1, and G and H' would not touch. The author found this. (6.1) with (D1)-(D3) closes it. The converse of the touching rule was also only asserted in draft 1, and I let it pass; it now has a proof.

## What I checked

- **Lemma 1.** The four crossings are different, in order, and each lies in its germ. Counts: Cn^2 e^(-2) points and Cn^8 indices, against e^(2.4).
- **Lemma E.** q_1 is in E_1, because X_v is farther from a than all of E_2. The ray from q_1 is far from q_2. U with infinity, minus the ray and infinity, is connected, so the second curve can avoid the ray. The point a lies on neither curve.
- **Consequence of Lemma E.** Only countably many data, so one choice has positive probability. In the ring between the half radius and the radius of d, two disjoint curves can join any two points inside to a left and a right point. The first tube misses the later part, the second the earlier part, so c is a cut time of the whole crossing. No circle: only (I1) and Lemma 3(a) are used.
- **(6.1), "on".** The definition concerns the inside piece alone. With (D1) and (D2) it gives (6.1): inside the disc by the sign of the first coordinate, outside by (D2). The bound is uniform by (D3).
- **"Off".** Circles of radius .3 eta around the knots stay between radius 1.2 eta and 1.8 eta, so the inside piece can draw both before it leaves the disc of radius 2 eta. T1 meets kappa, T2 meets kappa'. Both cases for c are right, and c = alpha is no exception. The bound does not depend on the outside.
- **Touching rule.** If (6.1) fails for c, the two connected sets meet at a point other than X_c, because X_c is visited once.
- **Converse.** Correct. The set sigma: let W be the component of Q minus the closure of V that contains the lower side. Q is unicoherent, so the boundary of W in Q is connected; the left and the right side each lead from V to W, so it meets both. E and E' are closed and meet only in p, so a connected set without p lies in one of them.
- **Lemma 8 and Lemma 8'.** T_N is empty for small N if P is finite, because the points of tau are in the closure of A(tau) and all sets of one pair stay away from a. Lemma 8' is right, and its assumptions hold where Section 8 uses it.
- **Rule for z_0, start of the word, exchanged first pair.** Correct.
- **Knots.** The last knot has distance at most .00344 from x2, less than .004.
- **Section 9.** Correct. For almost every fixed X' the set of bad X is a null set; the set of homeomorphic pairs is analytic, so Fubini applies to the completed law.

## Wording, optional

1. Converse, the trace in Q: (D2) says nothing about the passage after y while it is outside the disc of radius 2 eta, where it could enter Q above the disc. Add to (D2): "outside this disc they do not meet the rectangle Q". Following the segment from y to mu' within w gives this, since y has first coordinate at least 1.41 eta.
2. Lemma 12(c): "all contacts at points outside the discs ... do not depend on the inside pieces" is too strong very close to the discs (a pocket next to y may open into the disc). Say "all contacts at distance at least .02 from the discs". Only these, and the contacts G H' and H H', matter for P.
3. Converse: one clause for sigma (unicoherence of the rectangle, as above).

## Sources

- (P1), (P2): arXiv 1712.06300 cites Kuratowski, *Topology*, Vol. II, section 61, II, Theorem 4 (p. 512) and Theorem 10 (p. 515) for these facts. It states them in the plane, which is enough: move a point of a face to infinity. I did not open Kuratowski's book.
- Lawler 1996, seen in search excerpts only: a cut time is a time with disjoint past and future, and the dimension of the set of cut times is 1 - zeta for d = 2, 3. For cut times to exist one also needs zeta < 1 for d = 2, which follows from xi(1,1) = 5/4.

# 3. ref-shy, report on the first version

VERDICT: correct after small changes. I tried to break every step and found no false one. One definition is too weak as written (the state "on", change 1), and some facts are used without proof or exact source (changes 2 to 7); I give a repair for each.

# Review: two independent planar Brownian traces are almost surely not homeomorphic (ref-shy, 17 December 2026)

    7a03f637863c6af514dbcaf96f197f81b72388ebd9a8cd1dfba3e2e4d6ee4d15  PROOF.md

I did the line by line work on an earlier file (sum `3fd3a13c...`), which was replaced meanwhile. I then read the file above in full. The only difference I found is the
new bracket after Lemma 5 about a note by P. Master. No step uses it, and I did not check what it says about that note. (No copy of the old file was left for a diff.)

Read line by line, by hand, assuming the theorem false. No computer check. I have not spoken with the other referee. I did not look for earlier
work on this question. The papers in section 2 were read through a helper that reports in short quotes.

## 1. The four questions

**Is the word defined by topology alone? Yes.** Cut points of `K` are exactly the cut times (Lemma 3), and beads are the classes of "no cut point between", so both
are topological (Lemma 4(c)). `T(B)` and `A(τ)` are defined by separation in `B`. I checked that pairs, letters and order can be read from them:
* two sets of `T(B)` with two common points give the same pair, because each point lies on exactly two faces (Lemma 5(a)); one pair is connected by single changes;
* exactly one common point means a common member, since a point of `∂G ∩ ∂G'` would fix the whole pair;
* `A(τ') ⊂ A(τ)` gives the order in both directions. The second direction needs that each point of `τ'` is a limit of `A(τ')`; Lemma 4(b) gives this.
Exchanging `ℓ+` and `ℓ-` only transposes the pairs, and exchanging the ends `a, b` is covered, since `𝒲` contains the words at both ends.

**Is the flip possible at bounded cost with all else unchanged? Yes, with change 1.** Given the outside `O`, both states have probability at least `c_1^2`, independent of
the scale. The discs have positive distance from `F`, so `F`, `∂F`, the cut times, admissibility and all pairs except `(G,H')` and `(H,H')` stay the same.

**Is the expected number of big pieces finite where it is used? Yes.** Gaps are disjoint time intervals, and in each big one the path moves by a fixed distance, so
`E Y < ∞` for exponential `T`. It is used three times: for `m`, for Fatou, and for `Σ_k n_A(k) <= C E Y`. All three are right.

**Which printed theorem gives `ξ(2,1) = 2`?** Lawler, Schramm and Werner, *Values of Brownian intersection exponents III: Two-sided exponents*, arXiv math/0005294,
**Theorem 1.2** (arXiv numbering): for `k >= 2`, real `w_1, w_2 >= 1` and `w_3, ..., w_k >= 0`,
`ξ(w_1,...,w_k) = [(√(24w_1+1) + ... + √(24w_k+1) - k)^2 - 4]/48`. For `(2,1)`: `[(7+5-2)^2 - 4]/48 = 2`. Paths of one pack may meet each other. The exponent is for the radius (it is halved for time).
Paper II alone does **not** give it: its Theorem 5.3 needs a right side of at least 35/12, or second argument at least 2 for `ξ(2,.)`. See change 3 for the starting points.

## 2. What I checked, step by step

* **Lemma 1.** Four crossings. For the division 1+3 two crossings avoid the single one; for 2+2 two avoid a third; the fourth is independent of these and avoids one
  crossing. Exponent `2 + 1/2 - 1/10 > 2`, enough for the sum over `ε^(-2)` points. For fixed `p` the crossings lie in the germs once `ε` is small. OK.
* **Lemma 2.** Both cases right. Small loops at `p` lie on one side entirely; if only finitely many loops are involved, a germ lies on that side. OK.
* **Lemma 3(a),(b), Lemma 4.** OK. The parity argument in 4(b) is right: after removing points where the trace is on one side only, the path changes sides exactly once at each
  remaining point and ends on the other side.
* **Lemma 5, 6, 7.** OK. In 6(c) the case of two arcs in one face is excluded by parity. In 7(a) the constant-member case is excluded by Lemma 5(b) and 6(a). In 7(b),(c) the
  connected set `H ∪ H'` misses the curve because `H, H'` differ from `G, G'`, which again uses 6(a).
* **(4.1), configurations, (4.2).** OK. On `A_r`: `β1` reaches `L` because `|X_s - X_(-e_1)| >= 4L`; `β2` does because a set of diameter `4L` does not fit in `D(0,L)`.
* **Lemma 9.** OK. `Σ_i C exp(-c4^i) 4^i < ∞` gives `b_k >= c'` for infinitely many `k`; the maximal `l` gives the growth bound for all larger scales; `k' -> ∞` along a sequence.
  No upper bound for `b_k` is needed, and none is claimed.
* **Lemma 10.** OK. `i 2^(-2.4i) 2^(2.1i)` sums to at most `C 2^(-n/4)`. In the case `R > L` the unfinished third crossing is treated correctly, and `ρ^2.4` is small against `Φ(ρ) >= c'ρ^2`.
* **Proposition 11.** OK. I looked hardest at the following:
  - the new path has a density bounded below, since only exit laws from `D(0,K)` are compared, and (S1)-(S3) depend on the new path only;
  - every `t in U` lies before `S`, and `S < u_β` by Lemma 3(a);
  - all four kinds of times in (S2) are really destroyed;
  - in (iii) curve 2 follows `β^2` after radius 3/2, which misses `β^1` and `ζ1*`; if the path from `p_β` ends at `y2` without meeting radius 3/2, then `p_β` is on `α2` itself, so one simply follows `α2`;
  - in (iv) the event `{H*, κ < κ_0}` is decided at radius `K'`, so (4.2) applies, and its probability tends to 0 uniformly in the old configuration.
* **Block.** The trail is a closed list of edges as claimed (`v1, v2` twice, the others once); the four holes and their common edges are right; `H` and `G'` have no common edge or corner. The graph has no bridge.
* **Lemma 12(a).** OK, including the last piece near `x2`: the curve of (S3) has radius at least `ρ/250`, and the tripled part comes to `ρ/300`.
* **Lemma 12(b).** No pair lies strictly between, in both states: a small face that touches `G` and the lower side of `F` is near `P0`, hence closer to `a` than `G'`; one that touches `H` and
  the lower side is near `P3`, hence beyond `H'`; one between the middles of `e1` and `e2` is far from every face that touches the lower side. "Touch iff on": see changes 1 and 2.
* **Lemma 12(c).** OK. The letter of the block goes from 1 to 0; the only other letter that sees the exchanged pair is the preceding one.
* **Proposition 13.** OK. The offset of the lattice is uniform and independent of the increments, because the mesh divides 1.
* **Proposition 14.** OK. If the word differs from `w` exactly at the letter `i`, or at `i` and `i-1`, and `d` is the first difference, then `i = d` or `i = d+1`. So `G` has two candidates (and two orientations),
  its diameter fixes `k` up to a bounded number, and the lattice then leaves boundedly many `D_2, D_3`. The bound does not depend on `k`, and the scales need not be record scales here.
* **Section 8.** OK. `P(V_n) >= c/n` and `P(V_n ∩ V_m) <= C/(n(m-n))` are right, Kochen and Stone apply, and `Z_t` increases as `t -> 0`. No circle: Lemma 3(c) uses only (I1) and Lemma 3(a).
* **Section 9.** OK, see change 7.

## 3. Changes

**1. The state "on" (needed).** It asks for "a cut time of the whole passage from the knot `μ` to the knot `μ'`". That is not enough for `G` and `H'` to touch: after this time the inside piece may still
run back and meet the tripled part `T1` between `M1` and `μ` at a point which the passage itself has not visited, or before this time meet the tripled part `T2` between `μ'` and `M2`. Then a closed curve avoids the
cut point, and Lemma 12(b) fails for this "on". *Repair:* let the passage be `X[α,β]`, and call `D_2` *on* if there is a time `c` in the middle of the inside piece with

    (T1 ∪ X[α,c)) ∩ (X(c,β] ∪ T2) = ∅.

This still has conditional probability at least `c_1`: the piece can stay away from both ends except where it enters and leaves. "Off" stays as it is and still excludes touching. Nothing else changes. The same for `D_3`.
With this definition the pairs in state A are the same for all inside pieces, which Proposition 14 needs ("a condition on `O`").

**2. Why a cut time makes the two sides touch (not proved in the text).** The touching rule shows only that touching points must be cut times. The converse, used for `e1, ..., e4, m1, m2, m3`: let `E` and `E'` be the parts of
the trace of the edge before and after `c`, so `E ∩ E' = {p}`. Take a rectangle `Q` around the middle of the edge whose left side misses `E'`, whose right side misses `E`, and whose upper and lower sides lie in the two faces.
Let `V` be the part of the upper face in `Q` that reaches the upper side. Its boundary separates the upper from the lower side in `Q`, so it contains a connected set that joins the left to the right side. If
`p` were not in it, this set would lie in `E - {p}` or in `E' - {p}`, but neither meets both sides. So `p` is on the boundary of the upper face, and in the same way of the lower face.

**3. (I2) for all starting points.** Theorem 1.2 of paper III gives an exponent, not a bound that is uniform in the starting points, and the proof uses the uniform bound. The repair planned in the author's NOTES.md is right:
drop the condition up to radius `2r`; the three hitting points there have a bounded density against the uniform law; so `P(r,R) <= C P_uniform(2r,R)`. It needs the exponent for uniform starting points; the notes say that math/0010165
defines it so. I did not open that paper; please quote the definition. Name paper III, Theorem 1.2, as the source, drop paper II, and drop "known earlier ... from memory" unless a source is found.

**4. Cut times inside narrow tubes.** "(I1) and the support theorem" is used for a cut time in the middle of a passage that stays in a tube and keeps its speed, and for the states. (I1) alone gives a cut time of a free path. One needs a
short piece around a cut time whose two ends can be led away without meeting: this is the argument "both ends can be led to infinity" of Section 8, with "cut time" in place of the word. Move it before Section 6 or refer to it.

**5. The word depends only on the trace near `a` (stated in Section 3, used in Section 8).** Add the reason: let two beads and their pasts agree in `D(a,σ)`. Small faces near `a` are then the same. A Jordan domain is uniformly locally connected,
so each point of `F` close enough to `a` is joined inside `F ∩ D(a,σ)` to the past `X[0,s)`; so it is in the outer face of the other bead too. Hence `F`, `∂F` and its two arcs agree near `a`.

**6. "Close to `a`" in Lemma 8.** Say what a homeomorphism carries over: for a neighbourhood `N` of `a` let `T_N` be the sets `τ in T(B)` with `A(τ) ⊂ N`. For small `N` all sets of `T_N` come from near pairs (6(c)), and for all but finitely many pairs
all their sets are in `T_N`. So the word read from `T_N` is right up to a finite start.

**7. Small points.**
* (P3): in the version quoted in arXiv math/9701217, Theorem 1.3, `A` is compact, `B` only closed, `A ∩ B` totally disconnected, nothing connected. That covers all uses. The page and number in Whyburn's book were not visible there. Give a source for (P1), (P2) too.
* Proposition 14, "nor this starting pair": if the starting pair is `(G,H')` itself, it is replaced by `(H,H')`. The position in the word is the same, so the argument stands. Say so.
* "In the sense above" for good triples: list that `x` is on the side of `μ` and `y` on the side of `μ'`, since `c_1` depends on it.
* Section 9, measurability: it is enough that for each fixed countable `𝒲` the event `Z_1` has probability 1, and that the set of homeomorphic pairs is analytic, hence measurable for the completed product measure. Then Fubini gives the theorem.
* The header says 17 December and "draft 1"; after the changes give the new checksum.

None of these changes alters the plan or a constant that matters. If only changes 1 to 7 are made, I need to see only the new definition of "on" and the new paragraphs.

## 4. What I cannot vouch for

(I1), (P1), (P2), Kochen and Stone and the support theorem are taken as standard. The theorem in paper III was not re-proved; its authors leave some details to the reader.

# 4. ref-scribble, report on the first version

# Review of "Two independent planar Brownian traces are almost surely not homeomorphic"

Referee: ref-scribble (AI agent), 17 December 2026. Written without any contact with the second referee. Novelty is not judged.

File: PROOF.md, draft 1
sha256: 7a03f637863c6af514dbcaf96f197f81b72388ebd9a8cd1dfba3e2e4d6ee4d15
(My first reading was of 3fd3a13c193662856062fc7fe1a43506aca104537448054bbd4823653a0105d1. The two differ only by the inserted remark on Master's note, lines 74-75: without these two lines the hashes agree.)

## Verdict: CORRECT AFTER THESE CHANGES

I tried to break it and did not succeed. Changes 1 and 2 repair steps that are false or unproved as written; 3 to 9 are missing words or sources. None changes the structure, a constant that matters, or the theorem.

This is a check by reading. Nothing was computed or formalised. The outside theorems (Section "Sources") are taken as true.

## Changes needed

1. **Lemma 1, lines 28-29: two of the four crossings are chosen wrongly.** "The inward crossing before the first visit to D(z,2e)" need not lie in the germ before u_1: the path can visit D(z,2e), leave D(p,r), and only later come to p. Then nothing is assumed about that crossing. The same holds for "after the last visit".
   Repair: take the last inward crossing before u_1 and the first outward crossing after u_2. After its last time on the circle of radius r/2 before u_1 the path stays in D(z,r/2), inside D(p,r), so this crossing is in the germ. The four crossings are still different and in order. There are now Cn^8 index choices instead of Cn^4. The bound e^(2.4) against e^(-2) points absorbs this.
   Also say that the path stays within radius Cn except with probability below e^3; that is what makes the return probability 1-c/n (up to a factor log n, harmless).

2. **Section 6, "Off" (lines 214-215) and the touching rule (lines 222-223) do not fit together.** "Off" is defined as "the passage from mu to mu' has no cut time". The construction proves something else: the circuit around mu meets the *tripled part*, which is not in that passage. A time just after mu can still be a cut time of the bare passage.
   Repair: define "off" as: for each time t of the passage, (tripled part up to mu, knot mu, passage before t) meets (passage after t, knot mu', tripled part from mu'). The given construction proves exactly this. For the last stretch inside the circuit around mu', use that the tripled part from mu' crosses this circuit in the future. In the touching rule replace "cut times of a single passage" by the same notion. The rule stays true: if X_t is visited once and the two connected sets meet, they meet elsewhere, so the trace without X_t still joins the two knots.

3. **(I2), exact source and uniformity.** See "Sources". The theorem gives only a logarithmic asymptotic, for uniform starting points. Add: drop the condition below radius 2r; the hitting law of radius 2r has bounded density against the uniform law; so the supremum over starting points is at most C times the uniform probability for (2r,R).

4. **(I1), source.** Burdzy's repository abstract states it almost surely and with X[0,t) and X(t,1] disjoint, as needed. I saw only the abstract. Give the later literature as well (Bass and Burdzy 1999) and a separate proof as second source (Lawler 1996).
   (I1) alone gives a cut time of a free path. For a cut time "of the passage" in a tube (Section 6) and inside D_2 ("on") the argument "both ends can be led to infinity" of Section 8 is needed. Refer to it there. It uses only Lemma 3(a), so there is no circle.

5. **z_0 must be chosen by a rule** (Section 3 and Proposition 14). The split into l+ and l- can depend on z_0 for faces that are not very close to a, because the boundary of F may come back near a. So the rho-word is not a function of the gap and the triple until z_0 is fixed. Take, for example, the point of the boundary of F farthest from a (first in lexicographic order). It depends on F only, and F does not change in the flips. Admissible triples still exist.

6. **"The word class at a depends only on the trace near a"** (line 105) is used twice in Section 8 and has no proof. Proof: let B, B~ agree in D(a,d). Take r so small that all faces other than F, F~ that meet D(a,r) have diameter below d/2 (P2 and Lemma 5(b)). Such a face G of B is connected, misses B~, and has its boundary in B~; so it is a face of B~, and not F~, since a is not in its closure. So the near faces, their contacts, and F and F~ near a coincide. The boundary of F near a is one arc through a, the same for both. So the words agree from some place on.

7. **Knots and constants.** (i) Fix the order in a knot: first reach D(q,w), then draw the closed curve, then return to D(q,w). Then each passage meets the curve in a point visited twice, as the touching rule says. (ii) With I+ of angle 1/1000 the distance of x2 to a fixed last knot varies by .001 rho, which is too much for the rings rho/300, rho/250, rho/200: the knot must lie inside D(x2, rho/250). Let N ask for x2 within 10^(-4) rho of a fixed point. (iii) Near D_2, D_3 the bound "Cw" is C(w+eta). Choose eta first, then w much smaller than eta; confine the passages mu to x and y to mu' to opposite sides of D_2. This makes c_1 uniform.

8. **Lemma 3(a) in Proposition 11(ii)** is applied to a path stopped at radius K', but Section 1 allows only T fixed or exponential. Add exit times; the proof is the same. In Section 8 take v, v' rational for the same reason.

9. **Small additions.** Lemma 8: each point of tau' is in the closure of A(tau'), because otherwise two points would separate (Lemma 4(b)). Lemma 6(c): if the third arc lies in the same face too, take a shortest short cut between two different arcs. Theorem: put all ends with a finite set P into one extra class; the word found in X is infinite, because an active gap has infinitely many pairs. (P1), (P2): name a source (Torhorst's theorem; Whyburn's book).

## What has to be proved, and the three ways to cheat

To prove: an event of probability 1 on which no homeomorphism exists, of whatever kind (no order, no plane, no time).

- **Invariant not topological?** No. Cut points, beads and their ends come from separation (Lemma 4(c)). The set T(B) of separating triples, the component A(tau), pairs (generated by "exactly two common points"), letters ("exactly one common point") and order (inclusion of the A(tau)) use B, a, b only. Faces and curves appear only in the proof that this gives a word. Direction: always towards the end a. Start: forgotten, since a finite start may be deleted from each word, with a shift. Exchanging the two sides of F changes nothing.
- **Does a flip change more than one letter?** It changes at most two, and the count allows for two. The gap, F, the admissible triple, the first pair and all other pairs stay.
- **Cut points treated as stopping times?** No. The proof counts gaps through a fixed time u (formula 4.1) and changes two excursions at fixed lattice discs, given all the rest. This is the strong Markov property at the first visit to a fixed disc and the next exit.

## Four questions put to the referee

1. *Is the word well defined for the abstract space?* Yes (Lemma 8), as a class of words up to deleting finite starts.
2. *Do the separating triples form a discrete sequence near the end?* The triples do not (a contact set can be infinite), but their classes, the pairs (G,G'), do. This is deterministic once Lemmas 4 and 5 hold: outside each neighbourhood of a there are finitely many pairs, and they are totally ordered. Checked with both cases of the limit argument.
3. *Is the cost of a flip bounded uniformly?* Yes, by c_1^(-2), given everything outside the two inside pieces, after change 7(iii).
4. *Does "no word has positive probability" suffice?* Yes. Given X', the words at all ends of all beads of X' form a countable set W. Section 8 shows for each fixed countable W that X almost surely has an end with a word outside W. So the matching of pieces is irrelevant.

## Places pressed

- **Lemma 9** (named). Correct. The first scale 2^i r is decided when W2 reaches it, so (4.2) applies. Maximising 2^(-l/10) b_(k-l) gives both properties at once, and k' goes to infinity because b_k >= c' infinitely often.
- **Lemma 10.** Correct. Exponent 1.9 + 0.5 = 2.4 against a loss of 2.1. The case of a return after radius L is handled correctly.
- **Proposition 11** (named). Correct. I checked: the supremum configuration; that kappa depends only on the old paths between radius 3/2 and K'; that (4.2) is applied to an event decided at radius K'; bounded density at radius 3/2 uniformly in the old configuration; each class of times in (S2), including the start of zeta2 and times just before S; the curve to p_beta. The step S < u_beta really needs "no double cut points", and Lemma 3(a) gives it.
- **Lemma 12(b)** (named). Correct with changes 2 and 7. I went through all possible pairs strictly between, in both states, and through each edge of the trail for cut times. The three dual routes from the upper to the lower side cross three edges each, in accordance with the parity in Lemma 4(b).
- **Proposition 14** (named). Correct with change 5. First difference at place j means the block letter is at j or j+1; the pair (G,G') is then one of two; the diameter of G fixes the scale up to a bounded number. So the sum over all scales is at most C E Y.
- **Lemma 1** (not named). Contains the error of change 1.
- **Lemma 4(b) and Lemma 2.** Correct, also for points visited infinitely often.
- **Formula (4.1)** (not named). Correct; the lattice argument in Proposition 13 is correct because the lattice contains Z^2 and the start is uniform in the unit square.
- **Section 8** (not named). Correct with changes 4, 6 and 8. Kochen-Stone: the terms m = n+1 are harmless. The step from Z_(t_2) to Z_(t_1) is right in the direction used. Adding path at the ends can only remove cut times, so "no cut times just after s" survives.

## Sources (read as HTML through a page reader, numbering of the arXiv versions)

- **xi(2,1) = 2.** Lawler, Schramm, Werner, *Values of Brownian intersection exponents III: Two-sided exponents*, arXiv math/0005294, **Theorem 1.2**: for all k >= 2, w_1, w_2 >= 1 and w_3, ..., w_k >= 0,
  xi(w_1,...,w_k) = [(sqrt(24 w_1+1) + ... + sqrt(24 w_k+1) - k)^2 - 4] / 48. For (2,1): (7+5-2)^2 = 100, so 96/48 = 2. The value is not printed there. Definition in that paper: distinct fixed starting points, time t, probability t^(-xi/2) in the logarithmic sense; so xi is the exponent in the radius, as the proof uses it.
- **Paper II (math/0003156) is not enough.** Theorem 5.3 asks for a right side of at least 35/12, and its special cases ask for lambda >= 10/3 (with 1) or lambda >= 2 (with 2). (2,1) is reached only by a remark pointing to paper III, or through the analyticity theorem.
- **Uniform starting points.** The same authors, *The dimension of the planar Brownian frontier is 4/3*, math/0010165, Section 2: starts uniform on the unit circle, stop at radius R, logarithmic asymptotic; **Theorem 2.2**, (2.5) for a_1, a_2 >= 1 and (2.6) for integer j and lambda >= 0. Both cover (2,1). It is an announcement.
- **Earlier credit.** A search excerpt says that Lawler and Werner, *Intersection exponents for planar Brownian motion*, Ann. Probab. 27 (1999), call xi(2,1) = 2 the only exponent proved at that time, and cite an earlier work. Not opened by me.
- **Separation theorem (P3).** arXiv math/9701217, Theorem 1.3, has the hypotheses used here (A compact, B closed, intersection totally disconnected, J within epsilon of A). That page did not show the page number in Whyburn's book.
- **Cut times (I1).** Burdzy 1989, abstract in the repository of the University of Washington: almost surely there is t in (0,1) with X[0,t) and X(t,1] disjoint.
- The disconnection exponents are not used anywhere in the proof.

## Not checked

The proofs inside the cited papers; Whyburn's book; Burdzy's paper beyond its abstract; novelty.

## Note added on 17 December 2026, after the verdict

The source remark in change 4 was reworded: its first version repeated a statement about the literature that I had seen in search excerpts only. Local file paths were removed. The verdict and the list of changes are the same. The reading of draft 2 is in second-look.md.

# Note, 17 December 2026, later

While reading a shorter version of the proof, ref-scribble found that one clause of (D2) could be misread: that the four pieces stay out of the rectangle is meant outside the disc of radius `2η` only. Read for the inside of the disc too, it would exclude some of the entrance points `x` that (D3) allows, those at an angle of more than about 26 degrees from the left; the others are enough for the proof. The word "there" was added. The proof is right with both readings, as ref-scribble writes.
