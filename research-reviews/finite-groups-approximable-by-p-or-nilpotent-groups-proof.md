VERDICT: correct
REVIEWER: referee-finite-p-nil
PROVER: appr-classes

Versions reviewed (sha256): statement `a6705699...f402e1`, proof `73ed11c1...8e8d` (full: a67056990cfb88a4a9ba34e80f58d0868ae1a3742b79f390b2e550f89af402e1 and
73ed11c14be3e5d380fc9a8644f3c9311b912ca2ae34d117e538dcea075e8e2d). Line numbers below are lines of the proof file unless stated otherwise.
Everything was checked by hand. No computer algebra was used. No other file of the folder was read.

## Result

Items 1 to 4 and all listed consequences are correct. I found no error and no counterexample. One consequence (soluble strictly inside
all finite groups) rests on a published theorem that the proof file neither proves nor cites; see "Weakest point".

## What I checked

**Conventions.** With `[a,b] = a^-1 b^-1 a b`, `[a,b] = a^-1 a^b`, so `l([a,b]) <= 2 l(a)`, and symmetrically for `b`. This uses symmetry,
subadditivity and conjugation invariance. Nikolov--Schneider--Thom use the same meaning of "invariant length function".

**Lemma 1.** `[y,gh] = [y,h][y,g]^h` expands correctly for this convention. For `c >= 2` the pairing `P/P' x gamma_(c-1) -> gamma_c` is bilinear with values in the
centre, so a product of generators `[a,h]` collects to `prod [y_j,h_j]`, `h_j` in `gamma_(c-1)`. `[gamma_2,gamma_(c-1)] <= gamma_(c+1) = 1` also covers `c = 2`, where
`h_j` is arbitrary in `P` and `[y_j,g_j]` is central. The number of factors is `d`, independent of the class. This is what makes the later constants uniform.

**Item 1.** `N F^p[F,F] = F` gives `n_1..n_d` in `N` spanning `F/F^p[F,F]`. `psi` is onto after replacing `P`, so it induces a surjection onto `P/Frat(P)`, and the `psi(n_j)`
generate `P`. The words `n_j`, `w` are chosen before the model, so `c` is uniform. `psi(w)` is in `[P,P]`, Lemma 1 applies, and `delta_(wN) > 0` forces `wN = 1`.
Inverses of generators are covered by the pair `(g, g^-1)` with `phi(1) = 1`.

**Item 2.** `O^p(K) = K` because `O^p(K)` is characteristic in `K` and `G/O^p(K)` is a `p`-group. The chain approximable => subgroup condition => `K` abelian => approximable closes.
In the last step the Krasner--Kaloujnine embedding, the inclusion `K^Q <= (T^m)^Q`, the bi-invariant metric on a compact metrizable group, the density of the union of
`(mu_k^m)^Q x| Q`, the defect bound `3 * eps/3`, and the lower bound `dist(g,1) - eps/3` are all right.

**Item 3, easy directions.** `O^p(G/M) = O^p(G)M/M` holds, so `G/O^p(G)'` has abelian `O^p`. For products with the maximum length, `l(phi(g))` is at least the smallest nonzero
`delta` of a nontrivial coordinate. For `|G| = 1` the empty intersection is `G = 1`, so nothing breaks.

**Item 3, main direction.**
- *(1), small elements against components.* This is the place where such a proof usually fails, and here it is handled correctly. For `g` in `P_sigma` the part of `y` outside
  `sigma` commutes with `g` and cancels, so `[y_sigma,g] = [y,g]` exactly. The proof never claims that a component of a small element is small. I checked every use of "small" for a
  component: line 65, line 72, and (a), (b), (c) all go through (1) or through step 1.
- *Step 1.* The image of `N cap F_B` in `Z^d` has index `|B/B'|`, is free of rank `d`, and the basis can be chosen from `B` alone, before `sigma` and before the model. So the bound
  `2 sum_j l(psi(n_j))` is the same for every `sigma`, also for infinite `sigma`. Generation: `R` is a finite nilpotent `sigma`-group, `R/Frat(R)` is abelian of order a product of primes
  in `sigma`, and the image of the sublattice has index dividing both this order and a power of `|B/B'|`, which are coprime. So it is everything, and `R` is generated.
- *Step 2.* Hopf's formula is applied to `F_B -> B` and `F -> G`; the inclusion `F_B <= F` covers `B <= G`, so naturality is legitimate. `cor o tr` is multiplication by `|G:R_r|`, invertible
  on the `r`-part, so `H_2(R_r)` maps onto the `r`-part for `r != q`. `R_r <= O^q(G)` for all these `r` simultaneously, so the image of `H_2(O^q(G))` contains the whole
  `q'`-part. After raising to `M`, a power of `q` killing only the `q`-part, the class lies in that image. So a power of `q` does suffice. (One `w_1` is enough.) The factor `v` is handled by (1),
  since `[psi(f)_q, psi(n)_q] = [psi(f)_q, psi(n)]`.
- *Step 3.* `z = s psi(W_p)_q^-1`, so `psi(W_p)_q = z^-1 s` is right. `(z^-1 s)^M` is `z^-M` times `M` conjugates of `s`. (c) uses `B = G` and all primes outside `pi`, where `G` has no quotient
  `Z/q`. The components commute, so the `L_p`-th power splits.
- *Greatest common divisor.* A prime dividing every `L_p` is some `q` in `pi`, but `L_q` is a product of powers of the other primes. For one prime `L_p = 1` (empty product) and the claim is
  immediate. For three or more primes all conditions `x in O^p(G)'` are used, as they must be. The Bezout coefficients depend only on `G`.

**Item 4.**
- *Length.* For base elements, invariance under the base is trivial and under `t` it is a permutation of coordinates. The triangle inequality holds because base elements have length at
  most `2`, the value given to all others. Symmetry and `l = 0` only at `1` are clear.
- *Relator.* `(t v t^-1)_j = v_(j+1) = v_j^m` for `j < p^k - 1`, also for negative `m`. One bad coordinate costs at most `2/p^k`.
- *Lower bounds.* Exponent sum `s != 0` gives length `2` once `p^k > |s|`. For `n != 0` and `|m| >= 2` the integers `n m^j` are distinct (also for `m < 0`), so Weyl's theorem gives equidistribution
  for almost every `theta`, and countably many `n` are handled at once. The integral of `|z-1|` is `4/pi`. So `delta_g = 1` works for every `g != 1`.
- *Finite models.* Moving only the base vector `v` changes each fixed word only in its base part, by a sum of shifts of the change of `v^(+-1)`, so the continuity argument is enough.
- *No restriction on `p`,* also when `p` divides `m`. This agrees with item 1, since every nonabelian subgroup has elements of nonzero exponent sum and maps onto `Z`.
- *Residual statement.* `<f(a)>` is normal in the image because `t` acts on it as an injective, hence bijective, power map. `Aut(Z/p)` has order `p-1`, so `m = 1` mod `p`. Correct. For `m = 2` there is no such prime.

**Consequences.** `O^p` and derived groups recomputed by hand:

| group | `O^2`, derived | `O^3`, derived | `O^7`, derived | intersection |
|---|---|---|---|---|
| `S_3` | `Z/3`, 1 | `S_3`, `Z/3` | | 1 |
| `A_4` | `A_4`, `V_4` | `V_4`, 1 | | 1 |
| `S_3 x A_4` | `Z/3 x A_4`, `V_4` | `S_3 x V_4`, `Z/3` | | 1 |
| `S_4` | `A_4`, `V_4` | `S_4`, `A_4` | | `V_4` |
| `SL_2(3)` | itself, `Q_8` | `Q_8`, `Z/2` | | `Z/2` |
| order 42 | order 21, `Z/7` | order 14, `Z/7` | itself, `Z/7` | `Z/7` |

All agree with the proof. The two-prime statement is right: a minimal nonabelian group has `B/B'` an `r`-group (Miller--Moreno), and item 1 gives `p = r = q`. The Hamming argument is right: a cycle
length that is a power of `p` and divides `r != p` is `1`.

## Independent tests for a counterexample

- Dihedral groups: `O^2` is the group of rotations of odd order, abelian, and the models are dihedral `2`-groups in `O(2)`. For odd `p` a nonabelian dihedral group is generated by involutions, so `O^p` is
  nonabelian; its abelianization is a `2`-group, as item 1 requires.
- `Q_8`: a `2`-group. `O^p` is the whole group for odd `p`. Consistent.
- Order 21: `O^3 = Z/7`, so approximable by `3`-groups, inside `T^3 x| Z/3`-type groups. `O^7` is the whole group. Order 20: `O^2 = Z/5`, approximable by `2`-groups; `O^5` is the whole group.
- Order 42, direct argument without the theorem: all Sylow subgroups are cyclic, so `H_2 = 0`. A generator of `Z/7` has a word `W_2` over the subgroup of order 21 and a word `W_3` over the subgroup of order 14.
  They differ by an element of `[F,N]`, which is small in every Sylow component. `W_2` is small at 2, `W_3` at 3, and both at all other primes. So the generator is small. This confirms the exclusion.
- Order 24: `S_4` and `SL_2(3)` excluded as above. `A_4 x Z/2` has `O^3 = V_4 x Z/2`, abelian, so it is approximable by `3`-groups. The groups with a normal Sylow `3`-subgroup have `O^2 = Z/3`, so are approximable by `2`-groups.
- `GL_2(3)` (intersection `Q_8`) and the Heisenberg group of order 27 extended by inversion on its abelianization (intersection the centre `Z/3`) are excluded. In both, one word serves all primes, so step 1 alone proves it.
- Compact limits: if a compact Lie group is a limit of finite `p`-subgroups, its identity component is a torus and the component group is a `p`-group. So every finite subgroup has `O^p` in a torus, which agrees with item 2.
- With nontrivial multiplier: for `(Z/7)^2 x| Z/6`, acting by inverse characters, `H_2` has a `7`-part. The argument then needs `p = 7` in the list, and `pi` contains it. No failure.

## Weakest point

Line 30 to 32 of the statement claims that the four classes are strictly increasing on finite groups. The last step, soluble strictly inside all finite groups, is not proved or cited anywhere in the proof file, and the
header says `requires: []`. It is true: it is Theorem 1 of Nikolov--Schneider--Thom (no nontrivial finitely generated perfect group is approximable by finite soluble groups), applied for example to `A_5`. The
statement file names this result in its header and its literature paragraph, so I count this as a missing citation and not as a gap. It should be added to the consequences section.

Inside the main argument the tightest place is step 2, because Hopf's formula, naturality and transfer must work with one subgroup `B = O^q(G)` for all `r != q` together. They do.

## Smaller corrections, none needed for correctness

1. Consequences section: add the citation just described.
2. Step 1 (line 62): say that `n_1, ..., n_d` depend only on `B`, not on `sigma`. This is the reason for the uniform constant over infinitely many primes.
3. Step 3 (line 87): `phi(x)^(L_p)` and `psi(W_p)^(L_p)` differ by `L_p` conjugates of a small element, the same argument as in (b). One clause would help.
4. Item 4 (line 95 to 100): say that `phi` is defined by choosing words, with `t^-i a^n t^i` for elements of `Z[1/m]`, that `delta_g = 1` works, and that `|m| >= 2` is used to make the integers `n m^j` distinct.
5. Item 2 (line 36): the sentence "`K` has no quotient `Z/p`" is not used there.
6. Statement, line 11 to 14: say that a length is symmetric and subadditive. The proof says it, the statement does not.
7. Literature paragraph: the exclusion of nontrivial finitely generated perfect groups for nilpotent approximation is already stated in Glebsky, arXiv:1506.06940, who credits Howie (Math. Z. 187, 1984).

## Limits of this review

The literature was checked only by a short search and by automated extracts of arXiv:1703.06092 and arXiv:1506.06940, not by a full reading. The extracts agree with what the statement attributes to the first
paper. I found no earlier answer for finite groups and the two classes, but this is weak evidence of novelty. The verdict concerns the mathematics only.
