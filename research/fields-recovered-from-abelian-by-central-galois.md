---
rg: 2
id: fields-recovered-from-abelian-by-central-galois
kind: claim
title: "A function field of transcendence degree at least two over an algebraically closed field is determined, up to perfect closure, by a class-two quotient of its Galois group (OpenAI)"
distinct_from:
  function-fields-from-mod-l-milnor-k-theory: "that starts from the first two Milnor K-groups modulo a prime l different from the characteristic; here the data are pro-ℓ Galois groups."
  function-fields-from-mod-p-milnor-k-theory: "that starts from the Milnor K-groups modulo the characteristic and recovers the field itself; here only the perfect closure is recovered."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Bogomolov–Pop reconstruction theorem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Bogomolov-Pop-reconstruction-theorem-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `ℓ` be a prime, let `k` and `l` be algebraically closed fields of characteristics different from `ℓ`, and let `K/k` and `L/l` be finitely generated field extensions of transcendence degree at least two. Let `Π^a_K` be the
maximal abelian pro-`ℓ` quotient of the absolute Galois group of `K`, with the commutator pairing that comes from the maximal pro-`ℓ` quotient of nilpotency class two. Then the isomorphisms `Π^a_L -> Π^a_K` compatible with the pairings, up to
multiplication by units of `Z_ℓ`, correspond one to one to the isomorphisms between the perfect closures of `K` and `L` that map `k` onto `l`, in positive characteristic up to powers of Frobenius. It is not assumed that the two characteristics or the two transcendence degrees are equal; this follows.

**The question it answers.** The conjecture of Bogomolov and Pop. The case where `k` is the algebraic closure of a finite field was known (Bogomolov and Tschinkel; Pop).

**What it gives us.** An example of extreme rigidity for nilpotent groups: a profinite group of class two, whose abelian quotient alone says almost nothing, determines a field through its commutators. (The abelian quotient `Π^a_K` is a product of copies of `Z_ℓ`, so by itself it knows only a cardinal number.)
