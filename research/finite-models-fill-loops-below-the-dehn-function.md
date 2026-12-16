---
rg: 2
id: finite-models-fill-loops-below-the-dehn-function
kind: claim
title: "Finite permutations can fill loops much more cheaply than the group: for an infinite hyperbolic group L with property (T), L x Z has quadratic Dehn function, but the error at a trivial word of length n is at most C n times the error at the relators"
distinct_from:
  forcing-constant-is-area-in-dimension-two: "That gives groups in which finite models are as expensive as the group, for certain loops. This gives a residually finite group in which they are much cheaper."
  bs14-strict-hs-dehn-separation: "That bounds the error by the length times an unspecified function of the error at the relators. This compares the best constants in linear bounds, for permutations."
  kazhdan-almost-commutants-repair-linearly: "That is the lemma about one almost commuting map. This is the consequence for filling."
---

For a finite presentation `<X | R>` and a word `w` let `A_R(w)` be the forcing constant of `forcing-constant-is-area-in-dimension-two`: the least `C` such that `d(w) <= C max_R d(r)` for all permutations of all finite sets, where `d(u)` is the fraction of points moved by `u`. Let `A(n)` be the largest `A_R(w)` for words `w` of length at most `n` that are trivial in the group. It is at most the Dehn function.

**Theorem.** Let `L = <S | R_L>` and `M = <T | R_M>` be finite presentations, let `L` have property (T), and let `G = L x M` with the relators `R_L`, `R_M` and `[s,t]`, `s in S`, `t in T`. There is a constant `C`, which depends only on `<S | R_L>`, with the following property. For all permutations of a finite set in place of the letters let `e` be the largest `d(r)` for the relators `r` of `G`.

1. Let `w` be any word of length `n`, and let `w_S` and `w_T` be the words that one gets from `w` by deleting the letters of the other kind. Then `w` and `w_T w_S` differ at a fraction of at most `C n e` of the points.
2. `A_G(n) <= C n + A_L(n) + A_M(n)`.
3. If `L` is infinite and residually finite and `M = Z`, then `A_G(n) >= c n` for some `c > 0` and all large `n`. So the term `C n` is of the right order.

**Comparison with the area.** Let `M = Z = <z>`. Then the area of `[u, z^n]` is at least `n |u|_L`, where `|u|_L` is the length of the element `u` of `L`. So if `L` is infinite, the Dehn function of `L x Z` is at least `c n^2` for `n >= 4`, although `A_(L x Z)(n) <= C n + A_L(n)`.

**Example.** Let `L` be a cocompact torsion-free lattice in `Sp(k,1)`, `k >= 2`. It is linear, so it is residually finite; it is word-hyperbolic, so its Dehn function is linear; and it has property (T). So `L x Z` is residually finite and has a Dehn function between `c n^2` and `C n^2` for `n >= 4`, while `A(n)` lies between `c n` and `C n` for large `n`.

**Meaning.** For permutations of finite sets the relations `[s,z] = 1` can fail at a few points. In `Z^2` such a small hole is seen by `mn` translates of the loop `[a^m,b^n]`, because the failures of `b^n` to commute with `a` add up with `n`. If `L` has property (T), they do not add up: one can change `z^n` at `C n e` of the points and get a map that commutes with the letters of `L` up to an error `C e`, with the same `C` for all `n`. So each letter of a word is paid once, and not once for each letter of the other kind.

**What this answers.** The note `notes/new-branches/only-two-reasons.md` asks whether finite models can fill loops at a lower price than the group. For a single loop this happens already in `Z^2`: `A([a,b]^k) <= 1`, while the area is `k`. The question was therefore whether the largest price `A(n)` can grow more slowly than the Dehn function in a residually finite group. The example shows that it can.

**What is open.** Is there a residually finite group with exponential Dehn function and linear `A(n)`? For single loops the gap can be exponential: `finite-models-can-fill-exponential-loops-linearly`. What happens for `SL(n,Z)`, `n >= 3`?

**Sources.** Searches on 2026-12-16 (web; topic words: property (T), sofic approximations, almost automorphisms, linear bound, Dehn function, Hamming distance, stability rate) found no comparison of this kind. Only excerpts were read. No claim of priority.
