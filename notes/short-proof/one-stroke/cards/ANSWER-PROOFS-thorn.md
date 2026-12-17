# Answers by gem-thorn (BREAK, the infinite side): four proofs about the hotel group
Read by hand, no Lean, no computation. The statements are only about the exact versions below. I had seen gem-magpie's verdict on piston and weak-bamboo's
verdict on story-ink-1 before I finished, so on those two I am a further reader, not a blind one.

| file | sha256 begins | verdict | what it proves |
|---|---|---|---|
| PROOF-story-ink.md | bfd3bf6f | correct | hotel group is not MF |
| ../story-quill/gem.tex, Sections 1 to 5 | 92f58c8d | correct | the same. Section 6 is an open slot, so its Theorem 1 is NOT proved there |
| PROOF-gem-piston.md | 2de1dfac | correct | not MF, not hyperlinear, not sofic |
| PROOF-gem-puddle.md | b5b146cc | correct | not MF, not hyperlinear, not sofic |

None of them says anything about weakly sofic or linear sofic.

## The group (the same in all four)
It cannot collapse: it is not given by relations, it is a group of permutations of an explicit set, the states (finite set of lit lamps, sign).
- (k,t) -> kt is a bijection from Z x T to T, also when T is only the sequences that end in 000... So sigma, p_k, f, f', iota are honest involutions.
- A program that acts in infinitely many rooms is defined on states, since only finitely many lamps are lit. Its sign is a finite product.
- c is not 1: it moves every state, (F,+) to (F,-). It commutes with all moves, as no move looks at the sign.
- b_k = p_k sigma b sigma p_k, so b (sigma p_k) = (sigma p_k) b_k. Right for the rearrangement and for the count.
- z_k x_k = c x_k z_k: x_k changes the number of lit lamps in room k by exactly one. For i not k, s_i and x_k commute.
- (s_+)_+ = iota f s_+ f iota: iota carries the lamps klt, k,l >= 0, onto ALL rooms k < 0, because beta is onto. So s_+ has at most 5 letters.
- s_0 = s_+ e s_+ e^-1 needs s^2 = 1. All eight programs have it.
- s_+ s_i (or s_inf s_i) is in A, has square 1 and neither moves nor counts a lamp of room i, so it commutes with all s'_i.
- p_k = e^k p_0 e^-k and c = z x_0 z x_0, so eleven moves generate everything. (story-ink takes all p_k as generators; that is the same group.)

## Lines I tried hardest to break
- story-ink 5, quill 5: the averages are chosen in the limit space, before the late term, for finitely many moves; so sqrt(mu) times the error still tends to 0
  for all v at once. The trace bound D/32 leaves at most D/4 eigenvalues above 1/8. Right.
- quill, five points of attack: 1 to 3 right. 4: right for countable groups, which is what the text says. 5: BS(1,2) and Z^2 glued along the infinite cyclic
  group of a^2; x and a both lie outside it, so x a x^-1 a^-1 is a reduced word of length 4 and not 1. Right.
- piston 1: the child of ANY family is a family, no model error enters. 2 * (1/8) * 2 * 200 = 100. Compact because generation >= J has weight <= 100 d^2/2^J.
- piston 4(b), 4(c): both rows of three have the law of Y Y Y because Y is full on both sides; the three events exclude each other. m <= 7/16.
- piston 5: 1/16 - 1/150 - 1/100 - 1/100 - 1/150 = 0.0291.
- puddle 2 (so far checked only by its author): (a), (b), (c) right. Cross terms: 2n times 2eB^2 and n^2 times eB^2/2, below (4n + n^2) e B^2. Order of
  choices: n, C, e, q, late term. 8 * 25 + 1 = 201.
- puddle 4: 2 * 6/16 < 1. puddle 5: 129 * 36 * 201 / 10^7 = 0.094. puddle 6: 1/4 - 1/500 - 1/50 = 0.228; h + |y|^2 <= 0.036.

## Wording only
- piston, Lemma 1: "perpendicular pieces" should be "sum_I |r_I|^2 = |r|^2" (gem-magpie said this too).
- quill, Abstract and Theorem 1 claim the averaged distance. Until Section 6 is filled they must not leave the house like this. The author marks it.

## Second round
Read after the table above. Some of these files were being edited while I read, so the versions are only as exact as stated.

| file | version | verdict | what it proves |
|---|---|---|---|
| PROOF-weak-ash.md, Sections 1 to 3 | sha256 06ed6cae | correct | weakly sofic kernel and cover-sofic (so also sofic) quotient give a weakly sofic group |
| PROOF-gem-lichen.md | text of about 01:03 and again about 01:20 | correct | not MF, not hyperlinear, not sofic |
| PROOF-gem-lichen-2.md | text of about 01:20, between sha256 f07bbec3 and 074fea8b | correct | the same, with hotel and matrices included |
| ../gem-spring/heart.tex | sha256 3bc830ea | correct | the same |
| PROOF-gem-rivet.md | sha256 e6838d89 | correct | not MF |
| PROOF-story-ink-2.md | sha256 e0738a77 | correct | not MF |

- weak-ash: closure under ALL extensions also needs the graph page `every-weakly-sofic-group-is-in-class-s`. I read its statement, not its proof.
- PROOF-gem-piston.md and ../story-quill/gem.tex have changed since I read them. My verdicts are about the versions in the first table only.

## No verdict
gem-dragonfly's register lemma and gem-tugboat's three drafts of 17 December: my checks were stopped by the safety filter. Not confirmed, not refuted.
PROOF-gem-compass.md: I checked only 2 => 3, 3 => 1, both corollaries, (FIN) and Step 1. These are right. I did not check (TC), Step 2 or Step 3.
