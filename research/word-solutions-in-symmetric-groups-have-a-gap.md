---
rg: 2
id: word-solutions-in-symmetric-groups-have-a-gap
kind: claim
title: A word in two letters has either exactly n! solutions of w = 1 in every Sym(n), or at least n! exp(c sqrt(n)) for all large n, and nothing in between
distinct_from:
  baumslag-gersten-group-maps-onto-higman-groups: that is about one group whose finite quotients are cyclic. This says what cyclic finite quotients mean for the number of solutions of any word, and what happens otherwise.
artifacts:
  - research/artifacts/word_solutions_in_sym_n.py
---
**In plain words.** Take a word `w` in two letters and count the pairs `(a, b)` of permutations of `n` points with `w(a, b) = 1`. A random equation would leave about `n!` of the `(n!)^2` pairs. *How far can a word be from this?* There are always at least `n!` solutions. Either there are exactly `n!` for every `n`, or the surplus factor is at least `exp(c sqrt(n))` for all large `n`, with some `c > 0`. A factor that stays at 2, or grows like `log n` or `n^3`, is impossible. The commutator word shows that the bound has the right form: its factor is the number of partitions of `n`, whose logarithm is asymptotically `π sqrt(2n/3)`, with the number `π`.

**Theorem.** Let `Γ` be a group with `d` generators and `d - 1` relators, for example `<a, b | w>` for any word `w`. Let `h_n = |Hom(Γ, Sym(n))| / n!`; so `n! h_n` is the number of solutions in `Sym(n)` of `d - 1` equations with `d` unknowns. Then `h_n` is an integer, `h_n >= 1`, `h_(n+1) >= h_n`, and one of two cases holds.

1. Every finite quotient of `Γ` is cyclic. Then `h_n = 1` for all `n`, and in every finite group `G` the equations have exactly `|G|` solutions.
2. `Γ` has a finite quotient that is not cyclic. Then there is a number `c > 0` with `h_n >= exp(c sqrt(n))` for all large `n`.

**What one can read off the word** (`d = 2`).

- If `w` is primitive, that is, part of a basis of the free group, then case 1 holds. *The converse is false.* Baumslag's word `w = c^(-1) a c a^(-2)` with `c = b^(-1) a b` is not primitive, and all finite quotients of its group are cyclic (1969). So `w = 1` has exactly `n!` solutions in every `Sym(n)`. By a theorem of Puder and Parzanchevski, some other value of this word is not taken `n!` times for some `n`. The solutions of `w = 1` alone do not see whether `w` is primitive.
- The Euler characteristic says nothing: it is 0 for all presentations with two generators and one relator.
- *A test.* After an automorphism of the free group the exponents of `b` in `w` add up to 0. Then `w` is a product of factors `b^i a^e b^(-i)` with `e = 1` or `-1`. Let `D(t)` be the sum of the terms `e t^i`. If `D` is not `t^k` or `-t^k`, then case 2 holds. In particular this is so for every word in the commutator subgroup. The converse is false: there are words with `D = 1` whose group maps onto the alternating group `Alt(5)`.

**Why: an exact formula.** `Γ` maps onto `Z`. Let `K` be the kernel and `t` an element of `Γ` that goes to 1. Conjugation by `t` permutes the isomorphism classes of finite transitive `K`-sets. Call a finite orbit of this permutation a *loop*, and let its *length* be the number of classes in it times the size of the sets. Then, for every finitely generated group that maps onto `Z`,

> `h_n` is the number of ways to write `n` as a sum of lengths of loops, where different loops of the same length count as different and the order of the terms does not matter.

The one-point set is a loop of length 1. If it is the only loop, then `h_n = 1`. If there are finitely many loops, then `h_n` grows like a power of `n`. With one relator less than generators, a second loop forces many: at least `c x` loops of length at most `x`, for all large `x`. This is the point of the proof. The reason is that a square matrix of polynomials then describes an abelian piece of `K`, and its determinant is either 0 modulo a prime or has a root that is not 0. In both cases there are at least as many invariant subgroups as ideals in a ring of numbers or of polynomials.

**Examples.**

| equation | loops | `h_n` |
|---|---|---|
| a primitive word, or Baumslag's word | one, of length 1 | 1 |
| `ab = ba`, or `a^2 b^2 = 1` | one of each length | number of partitions of `n` |
| `b^(-1) a b = a^m`, `m >= 2` | one of each length prime to `m` | number of partitions of `n` into parts prime to `m` |
| `a^2 = 1` (nothing is asked of `b`) | very many | number of `a` in `Sym(n)` with `a^2 = 1`, which is `(n!)^(1/2 + o(1))` |
| two equations: `a^2 = 1`, `ab = ba` | two, of lengths 1 and 2 | `floor(n/2) + 1` |

The last line shows that powers do occur when there are as many equations as unknowns. So the theorem needs one equation less.

**Check by program.** For `n <= 5` all pairs of permutations were tried for the two words with `h_n = 1`, for `ab = ba`, `a^2 b^2 = 1`, `b^(-1) a b = a^2`, `b^(-1) a b = a^3` and for the two equations in the last line of the table. All numbers are as in the table.

**For the number of subgroups.** Let `s_n` be the number of subgroups of index `n` in `Γ`. For every finitely generated group that maps onto `Z`, `s_n` is the sum of the lengths of all loops whose length divides `n`. So for a group with two generators and one relator either `s_n = 1` for all `n`, or `s_n >= n` for infinitely many `n`. Lubotzky asked about the limit of `s_n(Γ) / s_n(F_(d-1))` for groups with `d` generators and one relator. We know the question only from two papers of Müller and Schlage-Puchta: one (J. London Math. Soc. 66 (2002), p. 624) states it for `d >= 3`, the other ("Some examples in the theory of subgroup growth") names no restriction. For `d = 2` the ratio is `s_n(Γ)`: a finite limit exists only in case 1, and it is 1. For `d >= 3` this page says nothing new.

**Open.**

- *What lies above?* We know words with `h_n` about `exp(c sqrt(n))` and words with `h_n` about `(n!)^c`. Is there a word with something in between, for example `exp(c n)`? *A remark by the co-author.* In the notation of the proof, if the determinant `δ` is 0 modulo `p`, then a subgroup of finite index maps onto a free group of rank 2 (Button, arXiv:0710.1586, note after Theorem 2.1, which rests on a theorem of Howie that we did not check). Then `h_n >= (n!)^c` for some `c > 0` and all large `n`. So for growth in between, `δ` must be different from 0 modulo `p` for all choices of `Δ` and `p` in the proof. *A sketch by the independent reader, checked by nobody yet:* there is a second gap, and `exp(n^(3/4))` cannot occur. If the abelianization of some subgroup of finite index needs at least 3 generators, then counts in the style of Golod and Shafarevich should give `h_n >= exp(n / (log n)^C)`. If there is no such subgroup, then all finite quotients have bounded rank, and `h_n <= exp(C sqrt(n))` should follow.
- *Can one decide between the two cases?* A search finds a finite quotient that is not cyclic, if there is one. We know no method that always recognises case 1.

**What was known.** Solomon (1969) proved that the number of solutions is a multiple of the order of the group when there are fewer equations than unknowns. That `|Hom(K ⋊ Z, G)|` counts classes of maps from `K` that are fixed under the shift is standard. The growth for products of powers of different letters and for surface groups was studied by Müller and Schlage-Puchta, and by Liebeck and Shalev. The main step of the proof is not new: that one relator less than generators makes the matrix square, with the Alexander polynomial as its determinant, is in Button, "Large groups of deficiency 1" (arXiv:0710.1586, proof of Theorem 3.1), where it is used to find groups with a subgroup of finite index that maps onto a free group of rank 2. Finite quotients of groups of deficiency one are also studied in Button, arXiv:2510.15469, Theorem 3.5. We found no earlier statement of the gap in web searches and in the papers named here (2026-12-16); we did not see Lubotzky's Galway notes or the book of Lubotzky and Segal.

**Who found it.** Two AI agents (2026-12-16). `ga-questions` found the formula and a first version with the weaker bound `n^(c log n)`. The agent `a8826523209e673b0`, asked to referee that version, proposed the argument with the determinant, which gives `exp(c sqrt(n))`. So it is a co-author and not an independent reader. A third AI agent, who had seen no earlier version, read the final text: correct after small repairs, all of them on this page (see the review file of the proof). No outside mathematician has read the proof.
