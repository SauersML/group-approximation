import GroupApproximation.TwoTapes.Perfect.Cut
import GroupApproximation.TwoTapes.Perfect.Late

/-!
# A criterion for groups that are not hyperlinear

This is the theorem of the page `nonhyperlinear-by-copies-of-a-perfect-group`.  To apply it to a group `G`, give a term of
`FreeCopies G`: this structure lists all hypotheses, with the numbers (H0) to (H4) of the page.  No other file is needed for
that.  There are two conclusions:

* `FreeCopies.central_to_one`: every good enough approximate representation of `G` by unitary matrices, of any size, sends the
  central element close to `1`, in the normalised Hilbert--Schmidt norm `mnorm`.  This is the finite form of the statement that
  every homomorphism from `G` to the unitary group of a tracial ultraproduct of matrix algebras sends it to `1`; ultraproducts
  are not used here;
* `FreeCopies.not_isHyperlinear`: if the central element is not `1`, then `G` is not hyperlinear.

`FreeCopies.ofPerfect` is the case of a perfect group `A`: then `P = A`, and the first half of (H4) is not needed.

No element is supposed to have finite order.  The page also supposes that `G` is countable; the proof does not need it.
-/

namespace GroupApproximation.TwoTapes.Perfect

open Filter

/-- **The hypotheses of the criterion.**  A finitely generated group `A` of programs works in infinitely many rooms.  For `b` in
a larger group `P`, `copy k b` is the copy of `b` in the room `k`, and `everywhere b` does in every room what `b` does.  One more
room is outside: there the copy of `a` is `swap⁻¹ * a * swap`, and `carry k` carries it to the room `k`.  A switch sits in the
room outside: `A` commutes with it, but the copy outside of one element `check` multiplies it by `central`.

The copies are free in the sense that they need no new elements, since they lie in `A`; no free group is meant.  By `carry_copy`
the homomorphism `incl` is injective. -/
structure FreeCopies (G : Type) [Group G] where
  /-- the group of the programs -/
  A : Subgroup G
  finGen : A.FG
  /-- a larger group, all of which is copied -/
  P : Type
  [groupP : Group P]
  incl : A →* P
  /-- (H0) `A` lies in the commutator subgroup of `P` -/
  incl_mem : ∀ a, incl a ∈ ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆
  /-- the rooms -/
  Room : Type
  [infinite : Infinite Room]
  copy : Room → P →* A
  everywhere : P →* A
  swap : G
  carry : Room → G
  switch : G
  check : A
  central : G
  /-- (H1) -/
  central_comm : ∀ g, Commute central g
  swap_sq_comm : ∀ a : A, Commute (swap ^ 2) (a : G)
  /-- (H2) `A` commutes with its copy outside and with the switch -/
  outside_comm : ∀ a b : A, Commute (a : G) (swap⁻¹ * (b : G) * swap)
  switch_comm : ∀ a : A, Commute (a : G) switch
  check_switch : swap⁻¹ * (check : G) * swap * switch = central * switch * (swap⁻¹ * (check : G) * swap)
  /-- (H3) `carry k` carries the copy outside to the room `k`, and commutes with the copies of `A` in all other rooms -/
  carry_copy : ∀ (k : Room) (a : A), carry k * (swap⁻¹ * (a : G) * swap) * (carry k)⁻¹ = copy k (incl a)
  carry_comm : ∀ j k, j ≠ k → ∀ a : A, Commute (carry j) (copy k (incl a) : G)
  /-- (H4) copies in different rooms commute -/
  copy_comm : ∀ j k, j ≠ k → ∀ b b' : P, Commute (copy j b : G) (copy k b' : G)
  /-- (H4) what `everywhere b` does outside the room `k` is not felt in the room `k` -/
  everywhere_comm : ∀ (b : P) (k : Room) (b' : P),
    Commute ((everywhere b : G) * (copy k b : G)⁻¹) (copy k b' : G)

attribute [instance] FreeCopies.groupP FreeCopies.infinite

namespace FreeCopies

variable {G : Type} [Group G] (H : FreeCopies G)

/-- The same data, with finitely many generators and with numbers for some of the rooms. -/
theorem exists_copying : ∃ (S : Type) (_ : Finite S) (D : Copying S G), D.c = H.central := by
  obtain ⟨T, hT⟩ := H.finGen
  let f : ℕ ↪ H.Room := Infinite.natEmbedding H.Room
  have hf : ∀ {j k : ℕ}, j ≠ k → f j ≠ f k := fun h e => h (f.injective e)
  refine ⟨{t // t ∈ T}, inferInstance, {
    A := H.A
    s := fun t => t.1
    gen := by
      have h1 : Set.range (fun t : {t // t ∈ T} => t.1) = (T : Set G) := Subtype.range_coe
      rw [h1, hT]
    P := H.P
    emb := H.incl
    emb_mem := H.incl_mem
    room := fun k => H.copy (f k)
    inf := H.everywhere
    σ := H.swap
    p := fun k => H.carry (f k)
    x := H.switch
    c := H.central
    z := H.check
    c_comm := H.central_comm
    σ_comm := fun a ha => by rw [← sq]; exact H.swap_sq_comm ⟨a, ha⟩
    z_mem := H.check.2
    mirror_comm := fun a ha b hb => H.outside_comm ⟨a, ha⟩ ⟨b, hb⟩
    x_comm := fun a ha => H.switch_comm ⟨a, ha⟩
    sign := by rw [H.check_switch, mul_assoc]
    p_room := fun k a => H.carry_copy (f k) a
    p_comm := fun j k h a => H.carry_comm (f j) (f k) (hf h) a
    room_comm := fun j k h b b' => H.copy_comm (f j) (f k) (hf h) b b'
    inf_comm := fun b k b' => H.everywhere_comm b (f k) b' }, rfl⟩

/-- The central element goes to `1` in all models. -/
theorem late_central {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G, mnorm ((M.2 H.central : Mat M.1) - 1) ≤ ε := by
  obtain ⟨S, hS, D, hD⟩ := H.exists_copying
  haveI := Fintype.ofFinite S
  rw [← hD]
  exact central_to_one (fun g => (D.c_comm g).eq) (fun ω hω hω1 => D.away hω hω1) hε

/-- **The criterion, strong form.**  For each `ε` there are a finite set `F` and a `δ > 0` such that every map from `G` to unitary
matrices that is multiplicative on `F` up to `δ` sends the central element to a matrix with distance at most `ε` from `1`. -/
theorem central_to_one {ε : ℝ} (hε : 0 < ε) : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ ∀ (d : ℕ) (φ : G → UMat d),
    (∀ g ∈ F, ∀ h ∈ F, mnorm ((φ (g * h) : Mat d) - (φ g : Mat d) * (φ h : Mat d)) ≤ δ) →
      mnorm ((φ H.central : Mat d) - 1) ≤ ε := by
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 (H.late_central hε)
  exact ⟨F, δ, hδ, fun d φ hφ => h ⟨d, φ⟩ hφ⟩

/-- **The criterion.**  A group with free copies, a swap and a hidden switch is not hyperlinear, unless the central element
is `1`. -/
theorem not_isHyperlinear (hc : H.central ≠ 1) : ¬ IsHyperlinear G := by
  obtain ⟨S, hS, D, hD⟩ := H.exists_copying
  haveI := Fintype.ofFinite S
  rw [← hD] at hc
  exact not_isHyperlinear_of_away (fun g => (D.c_comm g).eq) hc fun ω hω hω1 => D.away hω hω1

/-! ### Perfect groups -/

/-- **The case of a perfect group.**  Here the copy of `a` in the room `k` is `p k * (σ⁻¹ * a * σ) * (p k)⁻¹`. -/
def ofPerfect (A : Subgroup G) (hA : A.FG) (hperf : ⁅A, A⁆ = A) (Room : Type) [Infinite Room] (σ x c : G) (z : A)
    (p : Room → G) (hc : ∀ g, Commute c g) (hσ : ∀ a : A, Commute (σ ^ 2) (a : G))
    (hAo : ∀ a b : A, Commute (a : G) (σ⁻¹ * (b : G) * σ)) (hAx : ∀ a : A, Commute (a : G) x)
    (hzx : σ⁻¹ * (z : G) * σ * x = c * x * (σ⁻¹ * (z : G) * σ))
    (hAk : ∀ (k : Room) (a : A), p k * (σ⁻¹ * (a : G) * σ) * (p k)⁻¹ ∈ A)
    (hp : ∀ j k, j ≠ k → ∀ a : A, Commute (p j) (p k * (σ⁻¹ * (a : G) * σ) * (p k)⁻¹))
    (inf : A →* A) (hinf : ∀ (a : A) (k : Room) (b : A),
      Commute ((inf a : G) * (p k * (σ⁻¹ * (a : G) * σ) * (p k)⁻¹)⁻¹) (p k * (σ⁻¹ * (b : G) * σ) * (p k)⁻¹)) :
    FreeCopies G where
  A := A
  finGen := hA
  P := A
  incl := MonoidHom.id A
  incl_mem := by
    have h1 : (⊤ : Subgroup A).map A.subtype = A := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have h2 : ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆ = ⊤ := by
      refine Subgroup.map_injective A.subtype_injective ?_
      rw [Subgroup.map_commutator, h1, hperf]
    intro a
    rw [h2]
    exact Subgroup.mem_top _
  Room := Room
  copy k :=
    { toFun := fun a => ⟨p k * (σ⁻¹ * (a : G) * σ) * (p k)⁻¹, hAk k a⟩
      map_one' := Subtype.ext (by
        show p k * (σ⁻¹ * ((1 : A) : G) * σ) * (p k)⁻¹ = 1
        rw [Subgroup.coe_one]; group)
      map_mul' := fun a b => Subtype.ext (by
        show p k * (σ⁻¹ * ((a * b : A) : G) * σ) * (p k)⁻¹
          = p k * (σ⁻¹ * (a : G) * σ) * (p k)⁻¹ * (p k * (σ⁻¹ * (b : G) * σ) * (p k)⁻¹)
        rw [Subgroup.coe_mul]; group) }
  everywhere := inf
  swap := σ
  carry := p
  switch := x
  check := z
  central := c
  central_comm := hc
  swap_sq_comm := hσ
  outside_comm := hAo
  switch_comm := hAx
  check_switch := hzx
  carry_copy _ _ := rfl
  carry_comm := hp
  copy_comm j k h a b := by
    show Commute (p j * (σ⁻¹ * (a : G) * σ) * (p j)⁻¹) (p k * (σ⁻¹ * (b : G) * σ) * (p k)⁻¹)
    have h1 : Commute (p j * (σ⁻¹ * (a : G) * σ) * (p j)⁻¹) (p k) := (hp k j (Ne.symm h) a).symm
    have h2 : Commute (p j * (σ⁻¹ * (a : G) * σ) * (p j)⁻¹) (σ⁻¹ * (b : G) * σ) := hAo ⟨_, hAk j a⟩ b
    exact (h1.mul_right h2).mul_right h1.inv_right
  everywhere_comm := hinf

end FreeCopies

end GroupApproximation.TwoTapes.Perfect
