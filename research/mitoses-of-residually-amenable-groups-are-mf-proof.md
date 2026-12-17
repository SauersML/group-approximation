---
rg: 2
id: mitoses-of-residually-amenable-groups-are-mf-proof
kind: route
title: "The mitosis is a graph of groups with one vertex group G x G and two loops with edge group G; amenable quotients of G keep reduced words reduced"
target: mitoses-of-residually-amenable-groups-are-mf
requires:
  - amenable-edge-graphs-of-rf-groups-are-mf-with-traces
---

**1. The mitosis is an HNN extension of `G × G` with two stable letters.** Let `E` be the HNN extension of `G × G` with the stable letters `s` and `d` and the relations

    s (g,1) s^-1 = (1,g),      d (g,1) d^-1 = (g,g).

The associated subgroups are `G × 1`, `1 × G` and the diagonal `D`, all isomorphic to `G`. In `E` write `g` for `(g,1)`. Then `(1,g) = s g s^-1`, and the relations of `G × G` say that `G` and `s G s^-1` commute. If we eliminate the second factor, we get exactly the presentation of `m(G)`. So `m(G) = E`.

**2. Amenable `G`.** Then `E` is the fundamental group of a graph of groups with one vertex group `G × G`, which is amenable, and two edge groups isomorphic to `G`, which are amenable. By `amenable-edge-graphs-of-rf-groups-are-mf-with-traces` it is MF with traces, so MF.

**3. Residually amenable `G`.** Let `F` be a finite set of elements of `m(G)`, none of them 1. Write each as a reduced word `h_0 t_1^(e_1) h_1 ... t_k^(e_k) h_k` with `h_i` in `G × G`, each `t_i` one of `s, d` and `e_i = 1` or `-1`. Reduced means: where `t_i = t_(i+1)` and `e_i = -e_(i+1)`, the element `h_i` is not in the associated subgroup that belongs to this place. For `h_i = (a,b)` this says

- `b ≠ 1`, if the subgroup is `G × 1`;
- `a ≠ 1`, if it is `1 × G`;
- `a b^-1 ≠ 1`, if it is `D`.

If `k = 0`, then `h_0 = (a,b)` is not 1, so `a ≠ 1` or `b ≠ 1`. Altogether these are finitely many elements of `G` that are not 1. As `G` is residually amenable, and finite products and subgroups of amenable groups are amenable, there is one homomorphism `q` from `G` onto an amenable group `Q` that sends none of them to 1. It induces a homomorphism `m(G) → m(Q)`. The images of the words in `F` are reduced again, so by Britton's lemma none of them is 1.

So for every finite set of elements that are not 1 there is a homomorphism from `m(G)` to an MF group (step 2 for `Q`) that sends none of them to 1. Being MF is a condition on finite sets of group elements. Apply this to a finite set together with the quotients of its elements: `m(G)` is MF. This proves part 1.

*Residually finite `G`.* Here `Q` can be taken finite. Then `m(Q)` is the fundamental group of a finite graph of finite groups, so it is virtually free, and hence residually finite. The homomorphisms `m(G) → m(Q)` separate the elements of `m(G)`, so `m(G)` is residually finite. Step 2 isn't used.

**4. Finite dimension.** Let `pi : m(G) → U(n)`, `S = pi(s)`, `D = pi(d)`, and let `K` be the closure of `pi(G)`, a compact Lie group with Lie algebra `k` inside the skew-Hermitian matrices. By continuity

    [x, S y S*] = 1      and      D x D* = x (S x S*)      for all x, y in K.

Differentiate along one-parameter groups of `K`. For `X, Y` in `k` we get `[X, S Y S*] = 0` and `D X D* = X + S X S*`. Use the real inner product `<A,B> = tr(A B*)` on skew-Hermitian matrices. It is invariant under conjugation by unitary matrices. So

    |X|^2 = |X + S X S*|^2 = 2 |X|^2 + 2 <X, S X S*>,      that is   |X|^2 = -2 <X, S X S*>.      (*)

If `X = [A,B]` with `A, B` in `k`, and `Y` is in `S k S*`, then `Y* = -Y` commutes with `B`, and

    <[A,B], Y> = tr(A B Y*) - tr(B A Y*) = tr(A B Y*) - tr(A Y* B) = tr(A [B, Y*]) = 0.

So the right side of (*) is 0 for every `X` in `[k,k]`, and `[k,k] = 0`. The identity component of `K` is a torus. It has finite index in `K`, so `pi(G)` is virtually abelian. This proves part 2. QED

**5. The two examples.**

*A finite group `Q`.* Let `Q × Q` act on the functions on `Q × Q` by left translation. The subgroups `Q × 1`, `1 × Q` and `D` all act freely with `|Q|` orbits. So these three permutation representations of `Q` are isomorphic, and permutations `S` and `D` as required exist. The dimension is `|Q|^2`.

*The group `Z`.* Let `z` be a number of absolute value 1 that is not a root of unity. Take a basis indexed by the six pairs

    (1,-1), (-1,1), (1,0), (0,1), (-1,0), (0,-1).

Let the generator of `Z` act on the basis vector `(a,b)` as `z^a`, and its copy as `z^b`. The first entries take each of the values `1, -1, 0` twice. So do the second entries, and so do the sums. So there are permutations of the basis that carry the first list to the second list and the first list to the list of sums. QED

**Where finite dimension is used in step 4.** The quantity `|X|^2` is finite. For the group `SU(2)`, acting on the square-integrable functions on `SU(2) × SU(2)`, the two letters exist, by the argument for finite groups; there the energy is infinite.
