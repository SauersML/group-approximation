import GroupApproximation.TwoTapes.Cheap.Statement
import GroupApproximation.TwoTapes.Perfect.Double
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.EquivFin

/-!
# Rooms with numbers

The proof uses the hypotheses of `Statement.lean` for finitely many generators `s t` of `A` and for rooms with the
numbers `0, 1, 2, …`.

* `Rooms S G`: the group `A`, the group `P` with `A` inside `[P, P]`, and the copies in the rooms.  This is the part of
  `Perfect.Copying` that the lemma "copies are free" uses; here there is no mirror and no central element;
* `Rooms.rest k b = inf b * (copyHom k b)⁻¹`: all rooms but room `k`; it commutes with everything in room `k`;
* `Moves R`: for each generator an identity `1 - s t = ∑ j, (u j - v j) * (1 - h j)`, from `Perfect.dbl_of_mem`;
* `Doubled S G`: rooms with switches `x k`, checks, and `c`, together with `τ`, where `c * τ = τ * c ^ 2`;
* `CheapCopies.exists_doubled`: the hypotheses of `Statement.lean` give all this.
-/

namespace GroupApproximation.TwoTapes.Cheap

/-- Copies of a finitely generated group in rooms with numbers. -/
structure Rooms (S G : Type) [Group G] where
  A : Subgroup G
  s : S → G
  gen : Subgroup.closure (Set.range s) = A
  P : Type
  [grp : Group P]
  emb : A →* P
  emb_mem : ∀ a, emb a ∈ ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆
  room : ℕ → P →* A
  inf : P →* A
  room_comm : ∀ j k, j ≠ k → ∀ b b' : P, Commute (room j b : G) (room k b' : G)
  inf_comm : ∀ (b : P) (k : ℕ) (b' : P), Commute ((inf b : G) * (room k b : G)⁻¹) (room k b' : G)

attribute [instance] Rooms.grp

namespace Rooms

variable {S G : Type} [Group G] (D : Rooms S G)

theorem mem_closure {a : G} (ha : a ∈ D.A) : a ∈ Subgroup.closure (Set.range D.s) := by
  rw [D.gen]; exact ha

theorem s_mem (t : S) : D.s t ∈ D.A := by
  rw [← D.gen]; exact Subgroup.subset_closure ⟨t, rfl⟩

/-- The generator `t`, as an element of `P`. -/
def pro (t : S) : D.P := D.emb ⟨D.s t, D.s_mem t⟩

/-- The copies in the room `k` of everything in `P`, as a homomorphism to `G`. -/
def copyHom (k : ℕ) : D.P →* G := D.A.subtype.comp (D.room k)

theorem copyHom_mem (k : ℕ) (b : D.P) : D.copyHom k b ∈ D.A := (D.room k b).2

/-- Copies in different rooms commute. -/
theorem copy_comm {j k : ℕ} (h : j ≠ k) (b b' : D.P) : Commute (D.copyHom j b) (D.copyHom k b') :=
  D.room_comm j k h b b'

theorem inf_comm' (b : D.P) (k : ℕ) (b' : D.P) :
    Commute ((D.inf b : G) * (D.copyHom k b)⁻¹) (D.copyHom k b') := D.inf_comm b k b'

/-- What runs in all rooms but room `k`. -/
def rest (k : ℕ) : D.P →* G where
  toFun b := (D.inf b : G) * (D.copyHom k b)⁻¹
  map_one' := by rw [map_one, map_one, Subgroup.coe_one, inv_one, mul_one]
  map_mul' a b := by
    have h1 : Commute ((D.inf b : G) * (D.copyHom k b)⁻¹) (D.copyHom k a)⁻¹ := (D.inf_comm' b k a).inv_right
    calc ((D.inf (a * b) : D.A) : G) * (D.copyHom k (a * b))⁻¹
        = (D.inf a : G) * ((D.inf b : G) * (D.copyHom k b)⁻¹ * (D.copyHom k a)⁻¹) := by
          rw [map_mul, map_mul, Subgroup.coe_mul, _root_.mul_inv_rev]
          simp only [mul_assoc]
      _ = (D.inf a : G) * ((D.copyHom k a)⁻¹ * ((D.inf b : G) * (D.copyHom k b)⁻¹)) := by rw [h1.eq]
      _ = _ := by simp only [mul_assoc]

theorem rest_apply (k : ℕ) (b : D.P) : D.rest k b = (D.inf b : G) * (D.copyHom k b)⁻¹ := rfl

theorem rest_mem (k : ℕ) (b : D.P) : D.rest k b ∈ D.A :=
  D.A.mul_mem (D.inf b).2 (D.A.inv_mem (D.copyHom_mem k b))

theorem rest_comm (k : ℕ) (b b' : D.P) : Commute (D.copyHom k b') (D.rest k b) := (D.inf_comm' b k b').symm

theorem copy_mul_rest (k : ℕ) (b : D.P) : D.copyHom k b * D.rest k b = D.inf b := by
  rw [(D.rest_comm k b b).eq, rest_apply, inv_mul_cancel_right]

end Rooms

/-! ### Double movements -/

section Moves

variable {S G : Type} [Group G]

/-- For each generator `t` an identity `1 - s t = ∑ j, (u j - v j) * (1 - h j)` with elements of `P`.  All `u j` and `v j` are members of
one finite family `mv`. -/
structure Moves (D : Rooms S G) where
  U : Type
  [finU : Fintype U]
  [neU : Nonempty U]
  mv : U → D.P
  J : S → Type
  [finJ : ∀ t, Fintype (J t)]
  u : ∀ t, J t → U
  v : ∀ t, J t → U
  h : ∀ t, J t → D.P
  eq : ∀ (t : S) (R : Type) [Ring R] (ρ : D.P →* R),
    1 - ρ (D.pro t) = ∑ j, (ρ (mv (u t j)) - ρ (mv (v t j))) * (1 - ρ (h t j))

attribute [instance] Moves.finU Moves.neU Moves.finJ

theorem Rooms.exists_moves [Finite S] (D : Rooms S G) : Nonempty (Moves D) := by
  haveI := Fintype.ofFinite S
  choose J hJ u v h e using fun t : S => Perfect.dbl_of_mem (D.emb_mem ⟨D.s t, D.s_mem t⟩)
  exact ⟨{
    U := Option ((Σ t, J t) × Bool)
    finU := inferInstance
    neU := inferInstance
    mv := fun
      | none => 1
      | some (⟨t, j⟩, true) => u t j
      | some (⟨t, j⟩, false) => v t j
    J := J
    finJ := hJ
    u := fun t j => some (⟨t, j⟩, true)
    v := fun t j => some (⟨t, j⟩, false)
    h := h
    eq := fun t R _ ρ => e t R ρ }⟩

end Moves

/-! ### Switches, checks and the doubling -/

/-- Rooms with switches, and an element `τ` with `c * τ = τ * c ^ 2`. -/
structure Doubled (S G : Type) [Group G] where
  R : Rooms S G
  c : G
  τ : G
  z : R.A
  g : ℕ → G
  x : ℕ → G
  g_copy : ∀ (k : ℕ) (a : R.A), g k * (a : G) * (g k)⁻¹ = R.copyHom k (R.emb a)
  x_comm : ∀ j k, j ≠ k → ∀ a : R.A, Commute (x j) (R.copyHom k (R.emb a))
  z_x : ∀ k, R.copyHom k (R.emb z) * x k = c * x k * R.copyHom k (R.emb z)
  c_mem : ∀ a ∈ R.A, Commute c a
  c_g : ∀ k, Commute c (g k)
  c_x : ∀ k, Commute c (x k)
  τ_mem : ∀ a ∈ R.A, Commute τ a
  dbl : c * τ = τ * (c * c)

namespace Doubled

variable {S G : Type} [Group G] (D : Doubled S G)

/-- The generators in the room `k`. -/
def pr (k : ℕ) (t : S) : G := D.R.copyHom k (D.R.pro t)

/-- The check of the room `k`. -/
def chk (k : ℕ) : G := D.R.copyHom k (D.R.emb D.z)

theorem chk_mem (k : ℕ) : D.chk k ∈ D.R.A := D.R.copyHom_mem k _

/-- The check of a room multiplies the switch of this room by `c`. -/
theorem chk_x (k : ℕ) : D.chk k * D.x k = D.x k * (D.c * D.chk k) := by
  have h : D.chk k * D.x k = D.c * D.x k * D.chk k := D.z_x k
  rw [h, (D.c_x k).eq, mul_assoc]

/-- The check of a room does not feel the other switches. -/
theorem chk_comm {j k : ℕ} (h : j ≠ k) : Commute (D.chk k) (D.x j) := (D.x_comm j k h D.z).symm

theorem pr_comm {j k : ℕ} (h : j ≠ k) (t : S) : Commute (D.pr k t) (D.x j) := (D.x_comm j k h _).symm

/-- Seen from the room `k`, a generator is its copy. -/
theorem view (k : ℕ) (t : S) : D.R.s t * (D.g k)⁻¹ = (D.g k)⁻¹ * D.pr k t := by
  have h : D.g k * D.R.s t * (D.g k)⁻¹ = D.pr k t := D.g_copy k ⟨D.R.s t, D.R.s_mem t⟩
  rw [← h, mul_assoc, inv_mul_cancel_left]

theorem τ_view (t : S) : D.R.s t * D.τ = D.τ * D.R.s t := ((D.τ_mem _ (D.R.s_mem t)).eq).symm

end Doubled

/-- **The hypotheses of the theorem give rooms with numbers and finitely many generators.** -/
theorem CheapCopies.exists_doubled {G : Type} [Group G] (H : CheapCopies G) :
    ∃ (S : Type) (_ : Fintype S) (D : Doubled S G), D.c = H.c := by
  obtain ⟨F, hF⟩ := H.finGen
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → H.Room, Function.Injective ν :=
    ⟨Infinite.natEmbedding H.Room, (Infinite.natEmbedding H.Room).injective⟩
  have hgen : Subgroup.closure (Set.range fun t : {x // x ∈ F} => (t : G)) = H.A := by
    rw [← hF]
    congr 1
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
  have hτ : H.c * H.t⁻¹ = H.t⁻¹ * (H.c * H.c) := by
    have h := H.t_double
    rw [pow_two] at h
    rw [← h]
    simp only [mul_assoc, inv_mul_cancel_left]
  refine ⟨{x // x ∈ F}, inferInstance, {
    R := {
      A := H.A
      s := fun t => (t : G)
      gen := hgen
      P := H.P
      emb := H.incl
      emb_mem := H.incl_mem
      room := fun k => H.copy (ν k)
      inf := H.everywhere
      room_comm := fun j k h => H.copy_comm _ _ (hν.ne h)
      inf_comm := fun b k b' => H.everywhere_comm b (ν k) b' }
    c := H.c
    τ := H.t⁻¹
    z := H.check
    g := fun k => H.zoom (ν k)
    x := fun k => H.switch (ν k)
    g_copy := fun k a => H.zoom_copy (ν k) a
    x_comm := fun j k h a => H.switch_comm (ν k) (ν j) (hν.ne h.symm) a
    z_x := fun k => H.check_switch (ν k)
    c_mem := fun a ha => H.c_comm ⟨a, ha⟩
    c_g := fun k => H.c_comm_zoom (ν k)
    c_x := fun k => H.c_comm_switch (ν k)
    τ_mem := fun a ha => (H.t_comm ⟨a, ha⟩).inv_left
    dbl := hτ }, rfl⟩

end GroupApproximation.TwoTapes.Cheap
