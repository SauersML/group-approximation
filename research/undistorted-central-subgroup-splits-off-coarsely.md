---
rg: 2
id: undistorted-central-subgroup-splits-off-coarsely
kind: claim
title: A central extension of finitely generated groups is quasi-isometrically trivial exactly when its kernel is undistorted
---
**Setting.** Let 1 → Z → E → G → 1 be a central extension, with E finitely generated, and let e ∈ H²(G; Z) be its class. We write |x| for the word length of x in E. A class in H²(G; A) is *weakly bounded* if it has a representing cocycle ω such that for every h in G the set {ω(g, h) : g ∈ G} is bounded. If Z is finitely generated, the extension is *quasi-isometrically trivial* if there is a quasi-isometry E → Z × G that commutes with the projections to G up to a bounded error. The subgroup Z is *undistorted* in E if its own word length is at most C|z| + C for all z in Z, with a constant C.

**Statement.**

1. *(One homomorphism.)* For a homomorphism p : Z → ℝ the following are equivalent.
   - (a) There is a constant K with |p(z)| ≤ K|z| for all z in Z.
   - (b) There is a Lipschitz function f : E → ℝ with f(xz) = f(x) + p(z) for all x in E and z in Z.
   - (c) The class p_*(e) in H²(G; ℝ) is weakly bounded.
2. *(The kernel decides.)* Let Z be finitely generated. The extension is quasi-isometrically trivial if and only if Z is undistorted in E.
3. *(Amenable groups.)* Let E be amenable and let Z be finitely generated and torsion-free. Then Z is undistorted in E if and only if E has a subgroup of finite index that is the direct product of this subgroup Z and a subgroup H.
4. *(Cyclic subgroups do not decide.)* There is a finitely generated group E with a central subgroup Z ≅ ℤ² that is exponentially distorted in E, although every cyclic subgroup of Z is undistorted in E.

**The formula.** Everything comes from

f(x) = inf { p(z) + K|x⁻¹z| : z ∈ Z }.

This is the usual way to extend a Lipschitz function from a subset to the whole space. Because Z is central, the extension automatically satisfies f(xz) = f(x) + p(z). Nothing has to be averaged or corrected. For Z = ℤ this is, up to sign, the maximising section of Neumann and Reeves.

**Credit: the main statement is not new.** R. Frigerio and A. Sisto, *Central extensions and bounded cohomology*, Annales Henri Lebesgue 6 (2023), 225–258, [arXiv 2003.01146](https://arxiv.org/abs/2003.01146), ask in Question 1.9 (Question 9 in the arXiv version) whether there is an extension with Z undistorted in E that is not quasi-isometrically trivial. The answer is no, and it was given by B. Tao, *An extension theorem for quasimorphisms*, [arXiv 2511.21306](https://arxiv.org/abs/2511.21306) (2025), Lemma 3.3: if a central subgroup ℤ is undistorted, then the class e is weakly bounded. Tao notes that this is implicit in W. Neumann and L. Reeves, *Central extensions of word hyperbolic groups*, [arXiv math/9507201](https://arxiv.org/abs/math/9507201). The case of a finitely generated Z follows one coordinate at a time. We found the formula independently and then learned of these papers from the referee.

**What else was known.** That the extension is quasi-isometrically trivial exactly when e is weakly bounded is due to Neumann and Reeves; a proof is in Frigerio and Sisto (Corollary 2.5). That a bounded class is enough is due to Gersten. Part 3 follows from part 2 and Theorem 1.5 of Frigerio and Sisto, which says that over an amenable group quasi-isometrically trivial extensions by finitely generated torsion-free groups are virtually trivial. We give a direct proof.

**What this page adds.** One short proof of all three parts, part 1 for a single homomorphism p and for kernels that need not be finitely generated, and the example in part 4: it is not enough to look at the cyclic subgroups of Z. For part 4 and for part 1 with general p neither we nor the referee found an earlier source, after a short search (2026-12-16).

**A question that stays open here.** Let A(m, n) be Adian's torsion-free group, with infinite cyclic center ⟨d⟩ and A(m, n)/⟨d⟩ = B(m, n), n large and odd. Does the length of d^k grow linearly in k? By part 2 this is the same as asking whether A(m, n) is quasi-isometrically trivial over B(m, n).
