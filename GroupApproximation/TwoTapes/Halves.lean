import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Group

/-!
# What the analysis needs to know about the group

`HalfData G` lists the only facts about `2V` that smoothing and "leave one room out" use.
It is a structure with data and proofs, to be built once for Brin's group; it is not an assumption of the final theorem.
-/

namespace GroupApproximation.TwoTapes

/-- Binary addresses of length `m`. -/
abbrev Addr (m : ℕ) := Fin m → Bool

/-- The two halves, simultaneous copies, the magnifier and the charts. -/
structure HalfData (G : Type) [Group G] where
  /-- the copy of `G` acting behind the first bit `b` of tape one, trivial on the other half -/
  half : Bool → G →* G
  /-- the two halves commute -/
  half_comm : ∀ g h, Commute (half false g) (half true h)
  /-- `fan m f` runs `f i` behind the address `i` on tape one, for all `i` at once -/
  fan : ∀ m : ℕ, (Addr m → G) →* G
  /-- running one switch behind all `2 ^ m` addresses costs `O(m + 1)` letters of a fixed finite alphabet -/
  fan_const : ∀ s : G, s * s = 1 → ∃ (T : Finset G) (C : ℕ), ∀ m, ∃ l : List G,
    l.length ≤ C * (m + 1) ∧ (∀ x ∈ l, x ∈ T) ∧ l.prod = fan m fun _ => s
  /-- the magnifier of the half `b` -/
  mag : Bool → ℕ → G
  mag_not : ∀ b m, mag (!b) m = (mag b m)⁻¹
  /-- internal permutation of the addresses taking `i` to `b ^ m` -/
  carry : Bool → ∀ m, Addr m → G
  /-- magnifying the room `i` turns the copy behind the address `i` into the original action -/
  carry_spec : ∀ b m i g,
    (mag b m * half b (carry b m i)) * half b (fan m (Pi.mulSingle i g)) = half b g * (mag b m * half b (carry b m i))
  /-- `chart b j` carries the half `!b` to a rectangle, disjoint for different `j` -/
  chart : Bool → ℕ → G
  chart_spec : ∀ b i j, i ≠ j → ∀ g, ∃ g',
    ((chart b i)⁻¹ * chart b j)⁻¹ * half (!b) g * ((chart b i)⁻¹ * chart b j) = half b g'

namespace HalfData
variable {G : Type} [Group G] (D : HalfData G)

/-- `U_A⁻¹ A U_A ⊆ A`. -/
theorem mag_conj_self (b : Bool) (m : ℕ) (g : G) : ∃ g', (D.mag b m)⁻¹ * D.half b g * D.mag b m = D.half b g' := by
  refine ⟨D.carry b m (fun _ => b) * D.fan m (Pi.mulSingle (fun _ => b) g) * (D.carry b m fun _ => b)⁻¹, ?_⟩
  have h := D.carry_spec b m (fun _ => b) g
  rw [map_mul, map_mul, map_inv]
  have h2 : D.half b g = (D.mag b m * D.half b (D.carry b m fun _ => b)) * D.half b (D.fan m (Pi.mulSingle (fun _ => b) g))
      * (D.mag b m * D.half b (D.carry b m fun _ => b))⁻¹ := by rw [h]; group
  rw [h2]; group

/-- `U_A D U_A⁻¹ ⊆ D`. -/
theorem mag_conj_other (b : Bool) (m : ℕ) (g : G) :
    ∃ g', D.mag b m * D.half (!b) g * (D.mag b m)⁻¹ = D.half (!b) g' := by
  obtain ⟨g', h⟩ := D.mag_conj_self (!b) m g
  rw [D.mag_not, inv_inv] at h; exact ⟨g', h⟩

/-- Seen from the room `i`, the magnified half `!b` of another room lies in the half `b`. -/
theorem room_conj (b : Bool) (m : ℕ) {i j : ℕ} (hij : i ≠ j) (g : G) : ∃ g',
    (D.chart b i * D.mag b m)⁻¹ * (D.chart b j * D.mag b m) * D.half (!b) g
      * ((D.chart b i * D.mag b m)⁻¹ * (D.chart b j * D.mag b m))⁻¹ = D.half b g' := by
  obtain ⟨g₁, h₁⟩ := D.mag_conj_other b m g
  obtain ⟨g₂, h₂⟩ := D.chart_spec b j i hij.symm g₁
  obtain ⟨g₃, h₃⟩ := D.mag_conj_self b m g₂
  refine ⟨g₃, ?_⟩
  rw [← h₃, ← h₂, ← h₁]; group
end HalfData

end GroupApproximation.TwoTapes
