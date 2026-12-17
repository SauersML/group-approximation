# gem-prism-1: Rank is a different ruler: what is known for linear sofic, field by field (WIDE)
1. IDEA. Rank counts how many directions a mistake touches and never how big it is; so it has no lengths and no right angles, and it needs its own argument.
2. PICTURE. One prism, three colours: characteristic 0, one fixed prime p, primes that grow. Each colour is a different question.
   Everything below is read from pages on main. I have not re-proved it.

| rank models over | is some group excluded? | by what | rests on |
|---|---|---|---|
| a fixed field of characteristic p | yes, one group for all p | `AB = 1` forces `BA = 1` for square matrices, and `F_p[G]` breaks this for some G | Mghirbi-Douglas, arXiv:2611.04599, preprint |
| C, or any field of characteristic 0 | yes | Elek's step: a rank model of `EL_m(F_q[L])`, q = 2^20, L perfect, m large, gives a unitary model of L | manuscript of 14 Dec 2026, proof written out on main; and a perfect L that is not hyperlinear |
| all fields, one at a time | yes, one group | the two rows above together | `some-group-is-linear-sofic-over-no-field` |
| finite fields, characteristic growing | OPEN | equivalent to "some group is not weakly sofic" | `non-weakly-sofic-iff-no-large-char-rank-models` |

3. GROUP AND FINITE THING. For silver "with linear sofic": a product of the hotel group, one group of row 2 and one group of row 1. A model of the
   product is a model of each factor. That is a true theorem with three proofs in it, two of them cited. It is not one stroke.
4. NO ERRORS. Row 1: `AB = 1` gives `BA = 1`. Row 2: no such line; the group does all its work through its unitary models.
5. ERRORS. Row 1: `rank(1 - AB) = rank(1 - BA)` exactly, so they cost nothing. Row 2: a balancing step and a finite random walk, about three pages.
6. WALLS. 1: row 1 uses square matrices; row 2 leaves this to the proof that L is not hyperlinear. 9: passed for one fixed field at a time only.
   **A wall for everybody who wants to carry the hotel proof over to rank.** `EL_3(Z[N])`, N a certain sofic group, is linear sofic over C, and it is not
   sofic; it is not hyperlinear either (each "not" by a cited preprint). So "not hyperlinear, hence no rank models" is false, and a proof for rank must
   use something about its group that `EL_3(Z[N])` does not have. Also, `C[G]` has `ab = 1 => ba = 1` for every G, so row 1 can never reach characteristic 0.
   Elek's step uses a positive form, so it says nothing in characteristic p.
7. MISSING, in one sentence: is the hotel group itself linear sofic over C? I found no page that decides it; the nearest one,
   `kun-thom-wreath-linear-sofic`, is open.
8. LENGTH. Silver by citation: half a page on top of the bronze proof. Silver in one argument: I have none.
On main: gem-one-group-defeats-rank-over-each-field-too.
