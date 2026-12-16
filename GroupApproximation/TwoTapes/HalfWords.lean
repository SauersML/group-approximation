import GroupApproximation.TwoTapes.Copy
import GroupApproximation.TwoTapes.Switches

/-!
# Simultaneous copying inside a half

* `WordLE.map`: a homomorphism carries words to words of the same length;
* `exists_half_deep_wordLE`: with one constant `C` for all switches `s`, both halves `e` and all depths `m`, the
  element running `s` behind all addresses of length `m` inside the half `e` is a product of at most `C * (m + 1)`
  switches of that same half.
-/

namespace GroupApproximation
namespace TwoTapes

/-- A homomorphism carries words to words of the same length. -/
theorem WordLE.map {ι G H : Type*} [Monoid G] [Monoid H] {gen : ι → G} {n : ℕ} {g : G}
    (h : WordLE gen n g) (φ : G →* H) : WordLE (fun i ↦ φ (gen i)) n (φ g) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, hw, by rw [map_list_prod, List.map_map]; rfl⟩

/-- **Lemma "cheap" inside a half.**  With one constant `C`, for every switch `s`, each half `e` and every `m`, the
simultaneous copy of `s` behind all addresses of length `m` inside the half `e` is a product of at most
`C * (m + 1)` switches of the half `e`. -/
theorem exists_half_deep_wordLE : ∃ C, ∀ (s : Switch) (e : Bool) (m : ℕ),
    WordLE (fun s' ↦ half e (switchGen s')) (C * (m + 1)) (half e (deep m (switchGen s))) := by
  obtain ⟨C, hC⟩ := exists_deep_wordLE_uniform exists_wordLE_switchGen switchGen
  exact ⟨C, fun s e m ↦ (hC s m).map (half e)⟩

end TwoTapes
end GroupApproximation
