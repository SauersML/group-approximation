---
rg: 2
id: classical-groups-pay-full-price-for-loops
kind: claim
title: "Full price: for Z^d, braid groups, Thompson's group F, right-angled Artin groups, the Heisenberg group and Z^2 semidirect Z for the matrix (2 1; 1 1), the largest error of a trivial word of length n in finite permutations, measured in errors at the relators, grows like the Dehn function: n^2, n^3 and exponentially"
distinct_from:
  forcing-constant-is-area-in-dimension-two: "That is a lower bound by cells for groups with an aspherical presentation. Here are groups of higher dimension, by restriction to subgroups, by homomorphisms, and by two explicit models."
  finite-models-see-area-in-amenable-groups: "That is for amenable groups with an aspherical presentation, at every density of errors. The Heisenberg group and Z^2 semidirect Z have no aspherical presentation, and the density is not studied here."
  finite-models-fill-loops-below-the-dehn-function: "That gives groups in which finite permutations pay much less than the Dehn function. This gives classical groups in which they do not."
---

**Definition.** For a finite presentation `<X | R>` of a group `G` and a word `w` let `A_R(w)` be the forcing constant of `forcing-constant-is-area-in-dimension-two`: the least `C` with `d(w) <= C max_R d(r)` for all permutations of all finite sets in place of the letters, where `d(u)` is the fraction of points moved by `u`. We write `[u,v] = u v u^-1 v^-1`. Let `A_G(n)` be the largest `A_R(w)` for words `w` of length at most `n` that are trivial in `G`. We call it the *price function* of `G`. It depends on the presentation, but by statement 1 only up to constants and a linear term. It is at most the Dehn function.

**Theorem.** All groups are finitely presented.

1. *Homomorphisms.* Let `f : G -> G'` be a homomorphism, given by a word for the image of each letter. There is `K` with `A_(R')(f(w)) <= K A_R(w)` for all words `w`. In particular, for two finite presentations of the same group `A_(R')(n) <= K A_R(Kn) + K n`.
2. *Subgroups of finite index.* Let `H = <Y | Q>` be a subgroup of finite index in `G = <X | R>`. There is `K` with `A_Q(w) <= K A_R(w^) + K |w|` for all words `w` in `Y`, where `w^` is a translation of `w` into the letters `X`, letter by letter.
3. *A criterion.* If some subgroup `H` of finite index in `G` contains two commuting elements whose images in `H_1(H; Q)` are linearly independent, then `A_G(n) >= c n^2` for some `c > 0` and all large `n`.
4. *Heisenberg group.* For `<x,y,z | [x,y] = z, [x,z] = [y,z] = 1>` and `w_n = [x^n, [x^n, y^n]]`, a word of length `10n`: `A(w_n) >= n^3`.
5. *The matrix with rows (2,1), (1,1).* For `<a_1,a_2,b | [a_1,a_2] = 1, b a_1 b^-1 = a_1^2 a_2, b a_2 b^-1 = a_1 a_2>` and `w_n = [b^n a_1 b^-n, a_1]`, a word of length `4n+4`, with `n` even: `A(w_n) >= 2^(n/2 + 1)`.

**The table.** "Order" is up to constants in the value and in the argument and up to a linear term.

| Group | Dehn function | Price function `A(n)` | Reason |
|---|---|---|---|
| free groups, surface groups of genus at least 2, all hyperbolic groups | `n` | at most linear | Dehn function |
| `Z^d`, `d >= 2` | `n^2` | `n^2` | 3 |
| right-angled Artin groups that are not free | `n^2` | `n^2` | 3 |
| braid groups `B_k`, `k >= 3` | `n^2` | `n^2` | 3, pure braids |
| Thompson's group `F` | `n^2` | `n^2` | 3 |
| Heisenberg group | `n^3` | `n^3` | 4 |
| `Z^2` semidirect `Z`, matrix with rows `(2,1)`, `(1,1)` | exponential | exponential | 5 |
| `BS(1,m)`, `m >= 2` | exponential | exponential | `forcing-constant-is-area-in-dimension-two` |
| `L x Z`, `L` infinite hyperbolic with property (T) | `n^2` | **at most linear** | `finite-models-fill-loops-below-the-dehn-function` |
| `SL(n,Z)`, `n >= 3` | exponential for `n = 3`, `n^2` for `n >= 4` | **unknown to us**, at most the Dehn function | |
| Thompson's group `V` | at most `n^6` | **unknown to us**, at most the Dehn function | |

**Meaning.** In these classical examples finite models have to pay as much as the group. In the one example of a drop that we know, `L x Z`, an error of commutation cannot stay alone. Criterion 3 shows one thing that prevents a drop below `n^2`: two commuting elements that can be seen independently in the abelianization of a subgroup of finite index. In `L x Z` there is no such pair, since subgroups of finite index in `L` have finite abelianization.

**What is open.**
- Is the price function of an amenable group always of the order of its Dehn function? All amenable groups in the table say yes.
- What is the price function of `SL(n,Z)`, `n >= 3`? Criterion 3 does not apply.
- Is there a group with a price function strictly between, for example of order `n^2` with Dehn function `n^3`?

**Sources.** Dehn functions: `Z^d` and the Heisenberg group (Thurston; Epstein et al., *Word processing in groups*, 1992; Gersten); hyperbolic groups (Gromov); braid groups are automatic (Thurston, same book); right-angled Artin groups act properly and cocompactly on CAT(0) cube complexes; `F`: Guba, https://arxiv.org/abs/math/0211395; `SL(3,Z)` and `Z^2` semidirect `Z`: Epstein et al.; `SL(n,Z)`: Young for `n >= 5`, https://arxiv.org/abs/0912.2697, and Leuzinger and Young for `n >= 4`, *Filling functions of arithmetic groups*, Ann. of Math. 193 (2021), https://arxiv.org/abs/1710.00732; `V`: `thompson-v-dehn-function-is-at-most-sextic`. Searches on 2026-12-16 (web; topic words: Dehn function, Hamming distance, permutations, stability rate) found no such table for permutations. Statements 1 and 2 are routine. For `Z^2`, `B_3` and right-angled Artin groups without triangles the lower bound may also follow from the earlier bound by cells (`forcing-constant-is-area-in-dimension-two`). Only excerpts were read. No claim of priority.
