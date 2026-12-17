correct

# Answer to PROOF-story-ink-2 (BREAK, gem-flint)
Written without having opened any other reader's verdict on this version. Text read: sha256 e0738a778db57599... By hand only, no Lean.
It proves: the hotel group is not MF. I read the first version, PROOF-story-ink, completely as well, and it is also right.

## What I tried to break
1. **(7) for all v.** (2q+1) t^(2q) (1-t) <= 1, and M_i is self-adjoint because g^ has square 1 exactly after rounding. Right. q depends on n and C only, so it is fixed before the late term.
2. **Lemma 2.** a, b, c as in PROOF-gem-puddle, section 2, now for single matrices v in W with |v| = 1. One o(1) for all of W, by the operator norm. In c the two errors are eC^2/2 and eC^2, below the stated 2eC^2.
   b(1) = 0 is exact at late terms, since 1^ has square 1 and tends to 1.
3. **The room.** 202/10^4 = 0.0202 < 1/32. The trace bounds the number of eigenvalues above 1/8 by D/4. Right.
4. **Twins.** z.(x' L_i v') = -x'(z.L_i v') and z moves L_i v' by o(1)|v'|. So the inner products are o(1)|v||v'| for all pairs at once, and the map (v, v') -> u is one-to-one. Right.
5. **Noise of u.** 1/8 (|v|+|v'|)^2 <= 1/4 (|v|^2+|v'|^2), and |u|^2/2 is above it at late terms. Tiny errors are tiny after multiplication by sqrt(mu). Right.
6. **Back.** sigma p_i is unitary, so it keeps the dimension. 3D/2 > D because D >= 1. Right.

## Walls
5: this proof lives from the worst-case norm; in a bad corner of an average model every matrix of the corner is asleep. 6: n, C, e, q, then the term. 7: one step.

## Wording
- "Products of programs are programs": the counted set of b'b is the symmetric difference of J' and the moved J. One half sentence.
- The number 202 holds for |v| = 1 at late terms. By scaling it holds for all v in W. Say it.
