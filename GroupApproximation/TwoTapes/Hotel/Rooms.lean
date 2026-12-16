import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Commute.Basic

/-!
# What the proof uses about the hotel

`Hotel S G` is the list of conditions in the remark "What was used" of the text.  The group `A` is generated
by the finitely many programs `s t`; the mirror `σ` and the swaps `p k` carry a program `b` to its copy
`copy k b = p k * (σ * b * σ) * p k` in the room `k`; the program `inf t` does in every room what `s t` does.

These are conditions.  `Thirteen.lean` and `Words.lean` prove that the group of the text satisfies them.

The rest of the file has the consequences that the text calls (1) to (5): copies in different rooms commute,
`rest t k` (all rooms but room `k`) has square `1` and commutes with everything in room `k`, and the check
`z` of room `k` sees the switch of room `k` and no other.
-/

namespace GroupApproximation.TwoTapes

/-- The conditions on the group. -/
structure Hotel (S G : Type) [Group G] where
  s : S → G
  s_sq : ∀ t, s t * s t = 1
  σ : G
  σ_sq : σ * σ = 1
  p : ℕ → G
  p_sq : ∀ k, p k * p k = 1
  x : G
  x_sq : x * x = 1
  c : G
  c_sq : c * c = 1
  c_comm : ∀ g, Commute c g
  z : G
  z_sq : z * z = 1
  z_mem : z ∈ Subgroup.closure (Set.range s)
  inf : S → G
  inf_mem : ∀ t, inf t ∈ Subgroup.closure (Set.range s)
  inf_sq : ∀ t, inf t * inf t = 1
  mirror_comm : ∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s),
    Commute a (σ * b * σ)
  x_comm : ∀ a ∈ Subgroup.closure (Set.range s), Commute a x
  sign : σ * z * σ * x = c * (x * (σ * z * σ))
  copy_mem : ∀ k, ∀ b ∈ Subgroup.closure (Set.range s), p k * (σ * b * σ) * p k ∈ Subgroup.closure (Set.range s)
  p_comm : ∀ j k, j ≠ k → ∀ b ∈ Subgroup.closure (Set.range s), Commute (p j) (p k * (σ * b * σ) * p k)
  inf_copy : ∀ t k, ∀ b ∈ Subgroup.closure (Set.range s), inf t * (p k * (σ * b * σ) * p k) * inf t
    = p k * (σ * (s t * b * s t) * σ) * p k

namespace Hotel

variable {S G : Type} [Group G] (D : Hotel S G)

/-- The group of the programs. -/
def A : Subgroup G := Subgroup.closure (Set.range D.s)

theorem s_mem (t : S) : D.s t ∈ D.A := Subgroup.subset_closure ⟨t, rfl⟩

/-- The copy of a program in the room `k`. -/
def copy (k : ℕ) (b : G) : G := D.p k * (D.σ * b * D.σ) * D.p k

theorem σ_cancel (g : G) : D.σ * (D.σ * g) = g := by rw [← mul_assoc, D.σ_sq, one_mul]

theorem p_cancel (k : ℕ) (g : G) : D.p k * (D.p k * g) = g := by rw [← mul_assoc, D.p_sq, one_mul]

theorem copy_mul (k : ℕ) (a b : G) : D.copy k (a * b) = D.copy k a * D.copy k b := by
  simp only [copy, mul_assoc, D.p_cancel, D.σ_cancel]

theorem copy_one (k : ℕ) : D.copy k 1 = 1 := by rw [copy, mul_one, D.σ_sq, mul_one, D.p_sq]

theorem copy_mem' (k : ℕ) {b : G} (hb : b ∈ D.A) : D.copy k b ∈ D.A := D.copy_mem k b hb

theorem copy_sq (k : ℕ) (t : S) : D.copy k (D.s t) * D.copy k (D.s t) = 1 := by
  rw [← copy_mul, D.s_sq, copy_one]

/-- (1): what `b` does to a view, its copy does to the things before we look at them. -/
theorem view (k : ℕ) (b : G) : b * (D.σ * D.p k) = D.σ * D.p k * D.copy k b := by
  simp only [copy, mul_assoc, D.p_cancel, D.σ_cancel]

/-- (2) -/
theorem p_comm' {j k : ℕ} (h : j ≠ k) {b : G} (hb : b ∈ D.A) : Commute (D.p j) (D.copy k b) :=
  D.p_comm j k h b hb

/-- Copies in different rooms commute. -/
theorem copy_comm {j k : ℕ} (h : j ≠ k) {a b : G} (ha : a ∈ D.A) (hb : b ∈ D.A) :
    Commute (D.copy j a) (D.copy k b) := by
  have h1 : Commute (D.copy j a) (D.p k) := (D.p_comm' h.symm ha).symm
  have h2 : Commute (D.copy j a) (D.σ * b * D.σ) := D.mirror_comm _ (D.copy_mem' j ha) _ hb
  exact (h1.mul_right h2).mul_right h1

theorem inf_copy' (t : S) (k : ℕ) {b : G} (hb : b ∈ D.A) :
    D.inf t * D.copy k b * D.inf t = D.copy k (D.s t * b * D.s t) := D.inf_copy t k b hb

theorem inf_comm (t : S) (k : ℕ) : Commute (D.inf t) (D.copy k (D.s t)) := by
  have h1 := D.inf_copy' t k (D.s_mem t)
  rw [D.s_sq, one_mul] at h1
  show D.inf t * D.copy k (D.s t) = D.copy k (D.s t) * D.inf t
  calc D.inf t * D.copy k (D.s t) = D.inf t * D.copy k (D.s t) * (D.inf t * D.inf t) := by
        rw [D.inf_sq, mul_one]
    _ = D.inf t * D.copy k (D.s t) * D.inf t * D.inf t := by simp only [mul_assoc]
    _ = D.copy k (D.s t) * D.inf t := by rw [h1]

/-- The program that runs `s t` in all rooms but room `k`. -/
def rest (t : S) (k : ℕ) : G := D.inf t * D.copy k (D.s t)

theorem rest_mem (t : S) (k : ℕ) : D.rest t k ∈ D.A :=
  D.A.mul_mem (D.inf_mem t) (D.copy_mem' k (D.s_mem t))

theorem rest_sq (t : S) (k : ℕ) : D.rest t k * D.rest t k = 1 := by
  calc D.rest t k * D.rest t k
      = D.inf t * (D.copy k (D.s t) * D.inf t) * D.copy k (D.s t) := by simp only [rest, mul_assoc]
    _ = D.inf t * D.inf t * (D.copy k (D.s t) * D.copy k (D.s t)) := by
        rw [← (D.inf_comm t k).eq]; simp only [mul_assoc]
    _ = 1 := by rw [D.inf_sq, D.copy_sq, one_mul]

theorem copy_mul_rest (t : S) (k : ℕ) : D.copy k (D.s t) * D.rest t k = D.inf t := by
  rw [rest, (D.inf_comm t k).eq, ← mul_assoc, D.copy_sq, one_mul]

/-- What runs in all rooms but room `k` commutes with what runs in room `k`. -/
theorem rest_comm (t : S) (k : ℕ) {b : G} (hb : b ∈ D.A) : Commute (D.copy k b) (D.rest t k) := by
  have hm : D.s t * b * D.s t ∈ D.A := D.A.mul_mem (D.A.mul_mem (D.s_mem t) hb) (D.s_mem t)
  have h1 := D.inf_copy' t k hm
  have h2 : D.s t * (D.s t * b * D.s t) * D.s t = b := by
    calc D.s t * (D.s t * b * D.s t) * D.s t = D.s t * D.s t * b * (D.s t * D.s t) := by
          simp only [mul_assoc]
      _ = b := by rw [D.s_sq, one_mul, mul_one]
  rw [h2, copy_mul, copy_mul] at h1
  have h3 : D.rest t k * D.copy k b * (D.copy k (D.s t) * D.inf t) = D.copy k b := by
    refine Eq.trans ?_ h1
    simp only [rest, mul_assoc]
  have h4 : D.copy k (D.s t) * D.inf t * D.rest t k = 1 := by
    rw [← (D.inf_comm t k).eq]; exact D.rest_sq t k
  show D.copy k b * D.rest t k = D.rest t k * D.copy k b
  calc D.copy k b * D.rest t k
      = D.rest t k * D.copy k b * (D.copy k (D.s t) * D.inf t) * D.rest t k := by rw [h3]
    _ = D.rest t k * D.copy k b * (D.copy k (D.s t) * D.inf t * D.rest t k) := by simp only [mul_assoc]
    _ = D.rest t k * D.copy k b := by rw [h4, mul_one]

/-! ### Switches and checks -/

/-- The switch in the room `k`. -/
def sw (k : ℕ) : G := D.p k * D.x * D.p k

/-- The check of the room `k`. -/
def check (k : ℕ) : G := D.copy k D.z

theorem check_mem (k : ℕ) : D.check k ∈ D.A := D.copy_mem' k D.z_mem

theorem check_sq (k : ℕ) : D.check k * D.check k = 1 := by
  rw [check, ← copy_mul, D.z_sq, copy_one]

theorem sw_sq (k : ℕ) : D.sw k * D.sw k = 1 := by
  have h1 : D.x * (D.x * D.p k) = D.p k := by rw [← mul_assoc, D.x_sq, one_mul]
  simp only [sw, mul_assoc, D.p_cancel, h1, D.p_sq]

/-- (3): a switch in another room does not feel the copy of a program. -/
theorem copy_comm_sw {j k : ℕ} (h : j ≠ k) {b : G} (hb : b ∈ D.A) : Commute (D.copy k b) (D.sw j) := by
  have h1 : Commute (D.copy k b) (D.p j) := (D.p_comm' h hb).symm
  exact (h1.mul_right (D.x_comm _ (D.copy_mem' k hb))).mul_right h1

/-- (4): the check of a room sees the switch of this room. -/
theorem check_sw (k : ℕ) : D.check k * D.sw k = D.c * (D.sw k * D.check k) := by
  calc D.check k * D.sw k = D.p k * (D.σ * D.z * D.σ * D.x) * D.p k := by
        simp only [check, copy, sw, mul_assoc, D.p_cancel]
    _ = D.p k * (D.c * (D.x * (D.σ * D.z * D.σ))) * D.p k := by rw [D.sign]
    _ = D.c * (D.p k * (D.x * (D.σ * D.z * D.σ)) * D.p k) := by
        rw [← mul_assoc (D.p k) D.c, ← (D.c_comm (D.p k)).eq]; simp only [mul_assoc]
    _ = D.c * (D.sw k * D.check k) := by
        simp only [check, copy, sw, mul_assoc, D.p_cancel]

/-- (4): and it sees no other switch. -/
theorem check_comm_sw {j k : ℕ} (h : j ≠ k) : Commute (D.check k) (D.sw j) :=
  D.copy_comm_sw h D.z_mem

end Hotel

end GroupApproximation.TwoTapes
