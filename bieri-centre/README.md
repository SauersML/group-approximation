# A group of type (FP)_∞ whose centre is not finitely generated

R. Bieri wrote in 1980 (*A connection between the integral homology and the centre of a rational linear
group*, Math. Z. 170 (1980), 263-266, page 264, first comment after Corollary 2):

> 1) It would be highly interesting to know whether in fact every group of type (FP)_∞ has
> finitely generated centre.

The answer is no.

A group is of type (FP)_∞ if the trivial module ℤ has a resolution by finitely generated projective
modules over the group ring. Such a group is finitely generated, and so are all its homology groups with
coefficients in ℤ. If it is linear over ℚ, then its centre is finitely generated too; this is Bieri's
Corollary 2. The example shows that linearity cannot be left out there. Finitely presented groups whose
centre is not finitely generated were known long before; see the credits below.

Close to it is Problem 5.11 (A) of Kirby's list ([*Problems in Low-Dimensional
Topology*](https://people.brandeis.edu/~ruberman/K2.pdf), 1995, entered by G. Mess): is the centre of
the fundamental group of a finite aspherical complex finitely generated? The list refers to P. E. Conner
and F. Raymond ([1977](https://doi.org/10.1090/s0002-9904-1977-14179-7)) and adds that the question "is
also interesting if X is only assumed to have finitely many cells in each dimension". These are the
types F and F_∞. The theorem here is about type (FP)_∞ and decides neither.

With the results of S. Witzel and M. C. B. Zaremsky the answer to Bieri's question is about ten lines
away; we found nobody who had said it. What this package adds is a complete proof, checked by Lean, that
quotes none of these results. One of its steps follows their proof; see "The method" below.

## The theorem

For every integer `n ≥ 2` there is a group of type (FP)_∞ whose centre is isomorphic to the additive
group of the ring ℤ[1/n]. This centre is not finitely generated.

```lean
theorem main_result :
    (¬ ∀ (G : Type) [Group G], IsFPInfinity G → (Subgroup.center G).FG) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ (G : Type) (_ : Group G),
      IsFPInfinity G ∧
      Nonempty (Subgroup.center G ≃* Multiplicative (Localization.Away (n : ℤ))) ∧
      ¬ (Subgroup.center G).FG
```

[`Challenge.lean`](BieriCentre/Challenge.lean) states this with Mathlib and one definition:
`IsFPInfinity G` says that the trivial module has a projective resolution in which every module is
finitely generated, as on page 264 of Bieri's paper. Nothing is assumed from the literature.

## The idea and the steps

In a group of upper triangular matrices whose first and last diagonal entries are 1, the entry in the
upper right corner is central. For matrices of a fixed size over ℤ[1/n] this group is not of type
(FP)_∞, by Bieri's Corollary 2. So we take infinitely many rows and columns and let Thompson's group F
move them.

Let Ω be the set of dyadic numbers strictly between 0 and 1. Take the matrices over ℤ[1/n] with rows and
columns indexed by Ω that differ from the identity in finitely many places, are upper triangular and
have powers of `n` on the diagonal. F permutes the indices and keeps their order. Fix `a < c` in Ω. The
group consists of all products of such a matrix and an element of F that fix the basis vector `e_a` and
the coordinate function with index `c`.

1. **Centre.** It consists of the matrices `1 + r E_{a,c}` with `r` in ℤ[1/n].
2. **Finite matrices.** Type FP_k for all `k` passes to extensions and to ascending HNN extensions. So
   the groups of triangular matrices of finite size, without the condition on the corners, have it.
3. **General position.** Let Γ(C,Q) be the group of the products that fix the coordinate functions with
   index in `C` and the basis vectors with index in `Q`; ours is Γ({c},{a}). It acts on a complex of
   lists of vectors in echelon form, and this reduces Γ(C,Q) to the groups Γ(S,S).
4. **Cubes.** Γ(S,S) acts on a complex of cubes. Its points are pairs of a dyadic subdivision that
   contains `S` and a coset of a group of finite matrices; an edge splits one interval. The part with
   at most `r` intervals has finitely many orbits and is exact up to a degree that grows with `r`.

Steps 3 and 4 use the criterion for actions that is stated below.

## What this builds on

**Centres that are not finitely generated.** P. Hall ([1954](https://doi.org/10.1112/plms/s3-4.1.419),
Theorem 6) showed that every countable abelian group other than 1 is the centre of a group with two
generators. V. N. Remeslennikov ([1974](https://doi.org/10.1007/bf01463142)) gave a finitely presented
group whose centre is not finitely generated, answering a question of G. Baumslag. On the page of his
question Bieri names another one, a matrix group of H. Abels with centre ℤ[1/p]. A. Ould Houcine
([2007](https://doi.org/10.1016/j.jalgebra.2006.07.015)) realized every recursively presented abelian
group as the centre of a finitely presented group, and has one whose centre contains every countable
abelian group. Acyclic groups with any given abelian group as centre are due to G. Baumslag, E. Dyer and
A. Heller ([1980](https://doi.org/10.1016/0022-4049(80)90040-7), Theorem 7.1). M. Palmer and X. Wu
([2025](https://arxiv.org/abs/2510.16879), Corollaries 0.5 and 0.7) find such groups of type F_∞ if the
given group is finitely generated, and finitely presented ones if it is recursively presented.

**The matrix groups** with 1 in both corners are due to P. Hall
([1961](https://doi.org/10.1112/plms/s3-11.1.327)) for size 3 and to H. Abels
([1979](https://doi.org/10.1017/CBO9781107325449.008)) for size 4. H. Abels and K. S. Brown
([1987](https://doi.org/10.1016/0022-4049(87)90016-8)) showed that over ℤ[1/p], `p` a prime number,
their finiteness grows with the size; so for every `k` a group of type F_k with centre ℤ[1/p] was known.
Bieri notes in 1980 that the centre is ℤ[1/p] for size 4; for every size this is written out by R.
Bieri, Y. Cornulier, L. Guyot and R. Strebel ([2014](https://arxiv.org/abs/1010.0271), Section 3.A).
Triangular matrices indexed by a dense order are due to D. H. McLain
([1954](https://doi.org/10.1017/S0305004100029819)), and in general to M. Droste and R. Göbel
([1995](https://doi.org/10.1017/S0305004100073291)).

**Matrices and Thompson's group together** are the idea of S. Witzel and M. C. B. Zaremsky (*Thompson
groups for systems of groups, and their finiteness properties*,
[2018](https://arxiv.org/abs/1405.5491)). They glue the groups of Abels over ℤ[1/p] along the splittings
of an interval and prove that the result is of type F_∞ (Theorem 8.10). In their form the centre is
trivial, by E. Bashwinger and M. C. B. Zaremsky ([2021](https://arxiv.org/abs/2104.04826), Proposition
4.6). If one never splits the first and the last index, the corner stays central and the arguments of
Witzel and Zaremsky still apply; these are the ten lines. Central elements that survive the gluing were
known in other cases: Witzel and Zaremsky name the centre of another of their groups, the units of the
ring (Section 8.2; there they also let it act on families indexed by the dyadic numbers), and Bashwinger
and Zaremsky treat direct powers (Proposition 3.8).

**Thompson's group.** K. S. Brown and R. Geoghegan ([1984](https://doi.org/10.1007/BF01388451)) showed
that F is of type (FP)_∞. L. Bartholdi, Y. de Cornulier and D. H. Kochloukova
([2015](https://arxiv.org/abs/1406.5261), Section 6) use the same action of F on the dyadic numbers for
wreath products; F. Fournier-Facio, P. H. Kropholler, R. A. Lyman and M. C. B. Zaremsky
([2025](https://arxiv.org/abs/2506.02319)) study such actions in general. The orbits and stabilizers are
in the notes of J. W. Cannon, W. J. Floyd and W. R. Parry (Enseign. Math. 42 (1996), 215-256).

**The method.** Finiteness properties from filtered complexes are due to K. S. Brown
([1987](https://doi.org/10.1016/0022-4049(87)90015-6)), complexes of cubes for such groups to M. Stein
([1992](https://doi.org/10.1090/S0002-9947-1992-1094555-4)) and D. S. Farley
([2003](https://doi.org/10.1016/S0040-9383(02)00029-0)). Extensions are treated in Bieri's lecture notes
*Homological dimension of discrete groups* (1976), and the groups of step 2 are of the kind of the
constructable soluble groups of G. Baumslag and R. Bieri ([1976](https://doi.org/10.1007/bf01214937)).
Complexes of vectors in general position, as in step 3, are a standard tool for the homology of linear
groups; see Yu. P. Nesterenko and A. A. Suslin
([1990](https://doi.org/10.1070/im1990v034n01abeh000610)).

Step 4 runs like the proof of Witzel and Zaremsky. Its cubes with cosets are of the kind of the
Stein-Farley complex in their Section 4. Its connectivity lemma is their Proposition 8.3 in homological
form, with the same induction and the same numbers; the exchange of vertices in it is their Proposition
5.13, which they owe to A. Putman, a variant of Hatcher's flow for arc complexes.

We know the following works only from papers that cite them: Abels; Abels and Brown; Baumslag and Bieri;
Baumslag, Dyer and Heller; Bieri's lecture notes; Brown; Brown and Geoghegan; Cannon, Floyd and Parry;
Conner and Raymond; Droste and Göbel; Farley; Hall; McLain; Nesterenko and Suslin; Ould Houcine;
Remeslennikov; Stein. We did not open them. We thank the contributors of Lean and Mathlib. We claim no
approval by anybody cited here.

## What can be reused

`GroupFP k G` says that `G` is of type FP_k over ℤ, by a partial resolution with free modules of finite
rank; `isFPInfinity_of_forall` turns this for all `k` into `IsFPInfinity G`. Here `G` and `Q` are
groups, `ι` is a linear order and `R` a commutative ring.

**Actions** on exact complexes of permutation modules. `aug` is the sum of the coefficients.

```lean
theorem GroupFP.of_exact (n : ℕ) (X : ℕ → Type) [∀ i, MulAction G (X i)]
    (orb : ∀ i ≤ n, Finite (MulAction.orbitRel.Quotient G (X i)))
    (stab : ∀ i ≤ n, ∀ x : X i, GroupFP (n - i) (MulAction.stabilizer G x))
    (d : ∀ i, (X (i + 1) →₀ ℤ) →+ (X i →₀ ℤ))
    (equiv : ∀ i (g : G) c, d i (c.mapDomain (g • ·)) = (d i c).mapDomain (g • ·))
    (ne : Nonempty (X 0)) (hd0 : ∀ c, aug _ (d 0 c) = 0)
    (dd : ∀ i c, d i (d (i + 1) c) = 0)
    (ex0 : 0 < n → ∀ z, aug _ z = 0 → ∃ c, d 0 c = z)
    (ex : ∀ i, i + 1 < n → ∀ z, d i z = 0 → ∃ c, d (i + 1) c = z) :
    GroupFP n G
```

**Extensions and ascending HNN extensions.**

```lean
theorem GroupFP.of_extension {n : ℕ} (q : G →* Q) (hq : Surjective q)
    (hker : ∀ m, GroupFP m q.ker) (hQ : GroupFP n Q) : GroupFP n G

theorem GroupFP.of_ascending (A : Subgroup G) (t : G)
    (ht : ∀ a ∈ A, t * a * t⁻¹ ∈ A) (χ : G →* Multiplicative ℤ)
    (hA : ∀ a ∈ A, χ a = 1) (hχ : χ t = Multiplicative.ofAdd 1)
    (hgen : ∀ g : G, ∃ i j : ℕ, ∃ a ∈ A, g = t⁻¹ ^ i * a * t ^ j)
    (h : ∀ n, GroupFP n A) (n : ℕ) : GroupFP n G
```

**Triangular matrices.** `Amb ι R` consists of the pairs of linear automorphisms of the finitely
supported functions `ι →₀ R`, a matrix and its inverse transpose. `Tri P T` is the group of upper
triangular matrices with diagonal entries in `P` that differ from the identity only at indices in the
finite set `T`, and `Pow π` is the group of powers of `π`.

```lean
theorem tri_fp [CharZero R] (p : ℕ) (π : Rˣ) (hπ : (π : R) = p)
    (hinj : ∀ m : ℤ, π ^ m = 1 → m = 0)
    (hp : ∀ r : R, ∃ (i : ℕ) (z : ℤ), (p : R) ^ i * r = z) (T : Finset ι) (n : ℕ) :
    GroupFP n (Tri (Pow π) T : Subgroup (Amb ι R))
```

**The centre.** `Gam P F Ω hΩ C Q` is the group Γ(C,Q) for any group `F` of order automorphisms of `ι`
that maps `Ω` to itself.

```lean
theorem exists_centre_equiv [IsDomain R] (hac : a < c) (ha : a ∈ Ω) (hc : c ∈ Ω) {d : Rˣ}
    (hdP : d ∈ P) (hd : (d : R) ≠ 1) (hinf : Ω.Infinite)
    (hF : ∀ b ∈ F, (∀ x ∈ Ω, b x = x) → b = 1) :
    Nonempty (Subgroup.center (Gam P F Ω hΩ {c} {a} : Subgroup (Amb ι R)) ≃* Multiplicative R)
```

## Scope

The theorem says nothing about groups of type FP or F. Whether a group of type F can have a centre that
is not finitely generated is Problem 5.11 (A) of Kirby's list, and again Question 2.5 of I. Belegradek
([2014](https://arxiv.org/abs/1208.5220)). Our group contains Thompson's group F, so its cohomological
dimension is infinite. It lies in the lowest universe `Type`; nothing is lost by that, because groups of
type (FP)_∞ are countable.

## How it was made

AI agents, directed by Sauers, found and formalized the proof and wrote all text. The AI systems used
are not named here. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
