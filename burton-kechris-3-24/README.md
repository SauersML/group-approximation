# A co-induced action need not weakly contain the action it comes from

Let a countable group Δ act on a probability space X, and let Γ be a subgroup. Forget all of Δ except Γ, and then build an action
of Δ again, with one copy of X for each coset of Γ. This is the *co-induced action*, on the product space X^(Δ/Γ). Does it still know
the action *a* that one began with?

> Let Γ ≤ Δ and assume that the action of Δ on Δ/Γ is amenable. Is it true that for any a ∈ A(Δ, X, μ), a ≼ CIND^Δ_Γ(a|Γ)?

A. S. Kechris asked this in 2012 (*Weak containment in the space of actions of a free group*, Israel J. Math. 189, Problem A.4), and
P. Burton and Kechris asked it again in their survey
[*Weak containment of measure preserving group actions*](https://arxiv.org/abs/1611.07921) (first version of
2016; quoted here from the version of 2019, Problem 3.24). The sign ≼ means *weakly contained*: finitely many measurable sets, together with their translates by finitely many group
elements, can be imitated in the other space with an arbitrarily small error.

**The answer is no,** even if Γ is normal and Δ/Γ is the group of integers, and even if Γ is a free group. For subgroups of finite index,
which the printed question allows, a counterexample takes only a few lines (see Scope). The theorem here is about infinite index with
quotient ℤ, the setting in which Bowen and Tucker-Drob proved the answer yes for many actions. For Γ = 1 it is yes, by the Rokhlin
lemma for amenable groups (D. Ornstein and B. Weiss, 1980). A yes for all Γ would have been, in the words of L. Bowen and
R. Tucker-Drob, "a relative version of the Rohlin lemma". The assumption that Δ acts amenably on Δ/Γ is necessary, already for the
trivial action (Kechris and T. Tsankov, 2008).

## The theorem

`problem_3_24` says three things.

1. The printed statement is false.
2. Let F be any countable group with a homomorphism onto SL₃(𝔽₂[t]). Put Δ = F × ℤ and Γ = F × 1. Then Δ acts amenably on Δ/Γ,
   and Δ has a measure-preserving action on a standard probability space without atoms that is not weakly contained in the action
   co-induced from its restriction to Γ. This holds for every choice of the coset representatives with which the co-induced action is
   written down.
3. In particular this happens for the free group F on countably many generators.

## The proof

The idea: a character with the values 1 and −1 is the same thing as a set, so weak containment, which speaks of sets, can be tested on
characters. Take three characters χ_u, χ_v, χ_(u+v), whose product is 1, and look at the Fourier coefficients of their imitations. The
matrices push these coefficients onto three lines. The relation then leaves room for only one large coefficient, and the group ℤ has to
fix its index. But an index is a function with finite support on ℤ, and ℤ fixes only 0.

Let R = 𝔽₂[t] and A = R³, and let Δ = SL₃(R) × ℤ act on A by matrices, with ℤ acting trivially. X is the compact group of all additive
maps x : A → ℤ/2, and χ_v(x) = (−1)^x(v).

1. *Characters of the co-induced space.* For k : Δ/Γ → A with finite support let ψ_k(y) be the product of the numbers
   χ_(k(c))(σ(c)·y(c)) over all cosets c, where σ(c) represents c. Then ψ_k ψ_l = ψ_(k+l), the integral of ψ_k is 0 for k ≠ 0, and
   δ ∈ Δ sends ψ_k to ψ_(δk) with (δk)(c) = δ·k(δ⁻¹c).
2. *From sets to coefficients.* If the containment held, there would be functions f₁, f₂, f₃ with the values 1 and −1 on the co-induced
   space that imitate the characters of e₁, e₂ and e₁ + e₂. They can be taken as finite sums Σ c_i(k) ψ_k with Σ c_i(k)² = 1. The
   integral of f₁ is almost 0, and that of f₁f₂f₃ is almost 1.
3. *Ping-pong.* The matrices that add t or t² times one of the last two coordinates to the other fix e₁, so they hardly change f₁. They
   play ping-pong on the k with a value off the line Re₁, according to which of the two coordinates has the larger degree. So almost all of
   Σ c₁(k)² sits on functions k with values in Re₁. In the same way f₂ and f₃ belong to the lines of e₂ and e₁ + e₂.
4. *One large coefficient.* The three lines meet pairwise in 0. In the integral of f₁f₂f₃, a sum of products of three coefficients, one
   index therefore determines the other two, and some |c₁(p)| is larger than 9/10.
5. *The integers.* The generator of ℤ acts trivially on X, so it hardly changes f₁, and it must fix p. A function with finite support on
   Δ/Γ = ℤ that is invariant under translation is 0. So c₁(0), the integral of f₁, is large, and it was almost 0.
6. *Other groups.* If q : F → SL₃(R) is onto, let F × ℤ act through q. The cosets of F × 1 are those of the old Γ, so the two
   co-induced actions agree, and a containment for F × ℤ would give one for SL₃(R) × ℤ.

## What this builds on

Weak containment of actions was introduced by Kechris (2010). Co-induced actions are older:
[L. Bowen](https://arxiv.org/abs/0906.4573) names W. Lück (2000), D. Gaboriau (2005), A. I. Danilenko (2006), A. H. Dooley,
V. Ya. Golodets, D. J. Rudolph and S. D. Sinel'shchikov (2008), and A. Ioana.

The question carries a fact about unitary representations over to actions: if Δ acts amenably on Δ/Γ, then every unitary
representation of Δ is weakly contained in the one induced from its restriction to Γ. A. Lubotzky and Y. Shalom (2004) used this fact,
and Kechris asked whether actions behave in the same way. The examples here show that they do not.

Kechris names the trivial action and some shifts as cases in which the answer is yes. Bowen and Tucker-Drob,
[*On a co-induction question of Kechris*](https://arxiv.org/abs/1105.0648) (2011), proved it for all Gaussian actions (Theorem 1.3) and,
for normal Γ of infinite index with amenable quotient, for ergodic actions that are not strongly ergodic and for actions that are
universal or have a universal restriction to Γ (Corollary 5.3). For such Γ and every action *a* they also proved that *a* is weakly
contained in the product of the co-induced action with any free action of the quotient (Theorem 1.1); the examples here show that this
factor cannot be left out. L. Gohla and A. Thom write in
[*High-dimensional expansion and soficity of groups*](https://arxiv.org/abs/2403.09582), page 16, that the problem has been solved by
Bowen and Tucker-Drob; these authors say that they solve it "in a number of cases" (page 3). By our reading, Theorem 1.1 of Bowen and
Tucker-Drob, or their Remark 3 for finite index, gives what is needed there. What is added here are the counterexamples.

B. Hayes ([*Coamenability and strong ergodicity*](https://arxiv.org/abs/2605.18433), 2026) proved that for a strongly ergodic action
of Δ, with Δ acting amenably on Δ/Γ, the group Γ has only countably many ergodic components, each strongly ergodic. That article does
not treat co-induced actions.

Step 3 follows an idea of M. Burger (1991), which [Y. Shalom](https://doi.org/10.1007/BF02698832) (1999) carried over to polynomial
rings; [M. Kassabov](https://arxiv.org/abs/math/0502237) (2005) defines the regions by comparing degrees, as here. Step 4 is close to
the Fourier proof of the linearity test of M. Blum, M. Luby and R. Rubinfeld (1990) by [M. Bellare, D. Coppersmith, J. Håstad, M. Kiwi
and M. Sudan](https://doi.org/10.1109/18.556674) (1995, printed 1996). Of the works named here without a link, only Kechris's article of 2012 was
opened, in the author's copy. We claim no approval by anybody cited here.

## What can be used elsewhere

* `isWalsh_psi`, `psi_coinduced`: step 1 for every group Δ, every subgroup Γ, every choice of representatives and every action of Δ by
  automorphisms on a countable vector space A over 𝔽₂. The ψ_k are an orthonormal system of characters of the co-induced space, and Δ
  permutes them.
* `counting`: let c be a real function with finite support on a set K, and let N ⊆ D₁ ∪ D₂. Let a, a′ map D₁ to disjoint parts of D₂,
  and b, b′ map D₂ to disjoint parts of D₁. If Σ (c(sk) − c(k))² ≤ η for these four permutations s, then the sum of c(k)² over N is at
  most 27η.
* `exists_large`: let f₁, f₂, f₃ be finite sums of such characters with the values 1 and −1, and let K₁, K₂, K₃ be groups of indices that
  meet pairwise in 0. If the squares of the coefficients of f_i outside K_i add up to at most 1/10000 and the integral of f₁f₂f₃ is at
  least 95/100, then f₁ has a coefficient of absolute value larger than 9/10.
* `containedInCoinduced_of_comap`: let p : Δ′ → Δ be onto and let Δ′ act on X through p. If this action is weakly contained in the one
  co-induced from p⁻¹(Γ), then the action of Δ is weakly contained in the one co-induced from Γ.

## Scope

None of these actions is free, not even if F is a free group: the group ℤ acts trivially on X, and so does the kernel of the
homomorphism onto SL₃(𝔽₂[t]). The question does not ask for free actions, and the theorem says nothing about freeness. All examples
have infinite index. The question also allows finite index, and there a counterexample is easier: let Γ be nonamenable and
Δ = Γ × ℤ/2, and take the product of the Bernoulli shift of Γ with the translation of ℤ/2. In this action ℤ/2
exchanges two halves that are invariant under Γ. The co-induced space has four parts, given by two labels, and by strong ergodicity
of Bernoulli shifts every set that is almost invariant under Γ is almost a union of such parts. But ℤ/2 maps the part with the labels
(0,0) to itself, so it cannot exchange such a set with its complement. This is not formalized here. Nothing is said about subgroups that are not normal, or about which
actions are weakly contained in their co-induced actions.

AI agents, directed by Sauers, found and formalized the proof and wrote this text; no human expert has checked it. The AI systems used
are not named here. Released under the [Apache License 2.0](LICENSE).
