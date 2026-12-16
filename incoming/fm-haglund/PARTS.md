# Haglund, Problem 20, last sentence: plan for Lean (fm-haglund, 16 Dec)

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

Statement: pkg/HaglundCat0Group/Challenge.lean. No published theorem as a hypothesis. Mathlib has no CAT(0) spaces, no Bass-Serre
trees and no complexes of groups; it has HNN extensions with normal forms and Britton's lemma. OpenAI's Lean is not needed.

**The group.** P = Z[i] x Z/5, (v,c)(w,d) = (v+w, c+d+om(v,w)), om(v,w) = v.re w.im - v.im w.re. Q = Z[i] x Z/5 (direct product).
alpha(w,c) = ((2-i)w,c), beta(w,c) = ((2+i)w,c), both injective homomorphisms Q -> P. A, B their images, phi = beta alpha^-1.
Gam = HNNExtension P A B phi, t a t^-1 = phi(a). z = of(0,1), order 5, central.
Without z this is the group of Leary and Minasyan; the centre Z/5 and its use are ours.

| File | Content | Lines, guess |
|---|---|---|
| Defs | shared block | 200, done |
| Comparison | IsCAT0 X iff X is geodesic and (Stewart) d(p,x)^2 <= (1-t)d(p,q)^2 + t d(p,r)^2 - t(1-t)d(q,r)^2 for x on [q,r]; inner product spaces have Stewart; the l2 product of two such spaces; four-point condition gives Stewart | 250 |
| FixedPoint | an isometry of finite order of a nonempty complete CAT(0) space has a fixed point (minimum of the sum of squares over the orbit) | 100 |
| Simple | no twisting: killing the local groups is an idempotent endomorphism r of FG(Y) that keeps paths; c r(c)^-1 is a product of torsion elements | 120 |
| Group | P, A, B, phi, Gam; z lies in every subgroup of finite index | 220 |
| Length | t-length on an HNN extension (any G, A, B): invariance, length(g h^-1) = |g|+|h|-2 lcp of normal forms, hence four points; parity | 220 |
| Hull | V a set with a pseudometric with the four-point condition: H = functions max(d(v,.)-s, d(w,.)-(d(v,w)-s)), sup metric; geodesic, four-point, V acts | 250 |
| Action | Gam on H x C (l2): proper, cocompact, hence H x C is proper and complete; torsion of Gam is <z> | 300 |
| Solution | final argument | 80 |

**Final argument.** H of finite index, e : H = pi_1(G(Y)). z is in H. e(z) has a fixed point, so it lies in some c G_s c^-1, so r(e z) = 1.
S = {h in H : r(e h) = e h}. For h in H, h' = e^-1(r(e h)) is in S and h h'^-1 is a product of torsion elements, so it is in <z>.
So H = <z> S, S has finite index in Gam, z is in S, e(z) = r(e z) = 1. Contradiction.

**z in every subgroup of finite index.** N normal of finite index, z not in N, (v,c) in N cap P. Commutators give 5 | v, v = 5u.
t(v,c)t^-1 = ((2+i)^2 u, c) is in N cap P. Induction on n: (2-i)^n | v for all (v,c) in N cap P. So v = 0, against finite index.
