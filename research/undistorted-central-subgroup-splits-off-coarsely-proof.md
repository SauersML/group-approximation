---
rg: 2
id: undistorted-central-subgroup-splits-off-coarsely-proof
kind: route
title: The usual extension formula for Lipschitz functions is equivariant under a central subgroup
target: undistorted-central-subgroup-splits-off-coarsely
requires: []
---
Fix a finite symmetric generating set X of E. The distance d(x, y) = |x⁻¹y| is invariant under left multiplication. A function f on E is K-Lipschitz if and only if |f(xs) − f(x)| ≤ K for all x in E and s in X. Let π : E → G be the projection.

**Part 1, (a) ⇒ (b).** Let f(x) = inf { p(z) + K|x⁻¹z| : z ∈ Z }.

- *f is finite.* Since |x⁻¹z| ≥ |z| − |x|, we have p(z) + K|x⁻¹z| ≥ p(z) + K|z| − K|x| ≥ −K|x|.
- *f is K-Lipschitz.* For s in X the numbers |(xs)⁻¹z| and |x⁻¹z| differ by at most 1, for every z.
- *f(xw) = f(x) + p(w) for w in Z.* Since w is central, (xw)⁻¹z = x⁻¹(zw⁻¹). Put z = z′w. Then f(xw) = inf { p(z′) + p(w) + K|x⁻¹z′| : z′ ∈ Z } = f(x) + p(w).

**Part 1, (b) ⇒ (c).** Choose s(g) in E with π(s(g)) = g for every g in G, and define ω by s(g)s(h) = s(gh)ω(g, h). This cocycle represents e. Let F(g) = f(s(g)). By (b), p(ω(g, h)) = f(s(g)s(h)) − F(gh). So

p(ω(g, h)) − (F(g) + F(h) − F(gh)) = f(s(g)s(h)) − f(s(g)) − F(h).

The left side is a cocycle in the class p_*(e). If K is a Lipschitz constant of f, the absolute value of the right side is at most K|s(h)| + |F(h)|, which does not depend on g.

**Part 1, (c) ⇒ (a).** With s and ω as before there are a function F : G → ℝ and a weakly bounded cocycle β with p(ω(g, h)) = β(g, h) + F(g) + F(h) − F(gh). Define f(s(g)z) = F(g) + p(z) for g in G and z in Z. Let x = s(g)z and y = s(h)w. Then xy = s(gh)ω(g, h)zw, so

f(xy) = F(gh) + p(ω(g, h)) + p(z) + p(w) = f(x) + f(y) + β(g, h).

Take y in the finite set X. Then |f(xy) − f(x)| ≤ |f(y)| + sup { |β(g, π(y))| : g ∈ G }, so f is K-Lipschitz for some K. For z in Z we have f(z) − f(1) = p(z), hence |p(z)| ≤ K|z|. ∎

**Part 2.** Write Z = ℤ^k × T with T finite, and let p = (p_1, …, p_k) : Z → ℤ^k be the projection. The word length of z in Z and 1 + ‖p(z)‖ bound each other up to constants. So Z is undistorted in E if and only if each p_i satisfies (a).

*Quasi-isometrically trivial implies undistorted.* By Corollary 2.5 of Frigerio and Sisto the class e is weakly bounded. So every p_{i*}(e) is weakly bounded, and p_i satisfies (a) by part 1.

*Undistorted implies quasi-isometrically trivial.* Take f_i for p_i as in (b), with a common constant K, and f = (f_1, …, f_k) : E → ℝ^k. Let Φ(x) = (f(x), π(x)) in ℝ^k × G, where G has the generating set π(X). We show that Φ is a quasi-isometry. Since ℤ^k is a net in ℝ^k and T is finite, we may then replace ℝ^k by Z, and the projection to G does not change.

- Φ is Lipschitz, since f and π are.
- *Lower bound.* Let x, y be in E and let n be the distance of π(x) and π(y) in G. There is z in Z with |x⁻¹yz| = n. Then ‖f(yz) − f(x)‖ ≤ kKn, and f(yz) = f(y) + p(z). So ‖p(z)‖ ≤ ‖f(x) − f(y)‖ + kKn. Hence |z| ≤ C(1 + ‖f(x) − f(y)‖ + n) for a constant C, and |x⁻¹y| ≤ n + |z| is bounded in the same way.
- *Every point is near the image.* Let (v, g) be in ℝ^k × G, and choose x with π(x) = g. For z in Z we have Φ(xz) = (f(x) + p(z), g), and p(Z) = ℤ^k. ∎

**Part 3.** If Z × H has finite index in E, then it is finitely generated and undistorted in E, and Z is undistorted in Z × H.

Now let Z = ℤ^k be undistorted. Take f : E → ℝ^k as in part 2; now p is the inclusion ℤ^k ⊂ ℝ^k. Let m be a mean on the bounded functions on E that is invariant under right translations. For every x in E the function y ↦ f(yx) − f(y) is bounded, because f is Lipschitz. Let

φ(x) = m_y ( f(yx) − f(y) ).

From f(yxx′) − f(y) = (f(yx·x′) − f(yx)) + (f(yx) − f(y)) and the invariance of m we get φ(xx′) = φ(x′) + φ(x). So φ : E → ℝ^k is a homomorphism, and φ(z) = z for z in Z.

Let L be the abelianization of E modulo its torsion, L ≅ ℤ^r. Since φ factors through L, the map j : Z → L is injective. So there is a homomorphism q : L → ℚ^k with q(j(z)) = z for all z in Z = ℤ^k. The group q(L) is finitely generated, so ℤ^k has finite index in it. Let E′ be the preimage of ℤ^k in E. It has finite index in E and contains Z, and we have a homomorphism ρ : E′ → Z that is the identity on Z. Let H be the kernel of ρ. Since Z is central, E′ = Z × H. ∎

**Part 4.** Let F be the free group on a_1, …, a_4, t_1, …, t_4 and let G = F/N be the group of Section 4 of Frigerio and Sisto, with the relators

r_i = [t_1^i a_1 t_1^{−i}, t_2^i a_2 t_2^{−i}] · [t_3^i a_3 t_3^{−i}, t_4^i a_4 t_4^{−i}], i = 0, 1, 2, …

We use two facts from their paper.

- *(Proposition 4.3.)* For every sequence of integers (c_i) there is a homomorphism q : N → ℤ that is trivial on [F, N] and has q(r_i) = c_i. (Their statement is H²(G; ℤ) ≅ ℤ^ℕ by evaluation on the 2-cells of the relators. Every class in H²(G; ℤ) comes from a homomorphism q : N → ℤ that is trivial on [F, N], because H²(F; ℤ) = 0, and its value on the cell of r_i is q(r_i), up to a sign that is the same for all i.)
- *(Proposition 4.7.)* Every word w in N is a product of conjugates of r_{i_1}^{±1}, …, r_{i_l}^{±1} with Σ (2i_j + 1) ≤ |w|. In particular l ≤ |w|.

Let θ be an irrational number. Take q : N → ℤ² with q(r_i) = (⌊4^i θ⌋, 4^i) and q([F, N]) = 0. Let E be the quotient of F × ℤ² by the normal subgroup {(w, −q(w)) : w ∈ N}. Then Z = ℤ² embeds in E as a central subgroup and E/Z = G. As generators of E take those of F and the standard basis of ℤ².

*Z is exponentially distorted.* The word r_i has 16i + 8 letters, and in E it is equal to (⌊4^i θ⌋, 4^i).

*Cyclic subgroups are undistorted.* Let p(x, y) = x − θy. Then |p(q(r_i))| < 1 for all i. Let z be in Z with |z| = ℓ. Then z is represented by a word w in N with at most ℓ letters together with at most ℓ basis elements of ℤ². So z = q(w) + c with |p(c)| ≤ (1 + |θ|)ℓ, and q(w) is a sum of at most ℓ terms ±q(r_i). Hence |p(z)| ≤ (2 + |θ|)|z|. If z ≠ 0, then p(z) ≠ 0, since θ is irrational. So for all n the element z^n has length at least n|p(z)|/(2 + |θ|). ∎
