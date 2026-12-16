import GroupApproximation.TwoTapes.Copy
import GroupApproximation.TwoTapes.Halves
import GroupApproximation.TwoTapes.HalfWords

/-!
# The group data of the analysis, built for `2V`

* `halfTwoV : HalfData brinTwoV`: halves, simultaneous copies, magnifier and charts of Brin's group;
* `fanTwoV_word`: one program behind all addresses of length `m` is a word of length `4 m + 1`.

The bound with letters inside one half is `exists_half_deep_wordLE` in `HalfWords`.
-/

namespace GroupApproximation
namespace TwoTapes

open BooneHigman

noncomputable section

/-- The address read off from a word. -/
def addrOf (m : ℕ) (p : List Bool) : Addr m := fun k ↦ p.getD k false

theorem addrOf_ofFn {m : ℕ} (i : Addr m) : addrOf m (List.ofFn i) = i := by
  funext k
  have h : (k : ℕ) < (List.ofFn i).length := by rw [List.length_ofFn]; exact k.2
  rw [addrOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, List.getElem_ofFn]

theorem ofFn_addrOf {m : ℕ} {p : List Bool} (hp : p.length = m) : List.ofFn (addrOf m p) = p := by
  refine List.ext_getElem (by rw [List.length_ofFn, hp]) fun k h1 h2 ↦ ?_
  rw [List.getElem_ofFn]
  show p.getD k false = p[k]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- Run `f i` behind the address `i` on tape one, for all addresses of length `m` at once. -/
def fanTwoV (m : ℕ) : (Addr m → brinTwoV) →* brinTwoV where
  toFun f := cellwise m 0 fun p _ ↦ f (addrOf m p)
  map_one' := map_one (cellwise m 0)
  map_mul' f f' := map_mul (cellwise m 0) (fun p _ ↦ f (addrOf m p)) fun p _ ↦ f' (addrOf m p)

theorem fanTwoV_apply {m : ℕ} (f : Addr m → brinTwoV) {p : List Bool} (hp : p.length = m)
    (u v : Tape) : (fanTwoV m f).1 (prepend p u, v) =
      (prepend p ((f (addrOf m p)).1 (u, v)).1, ((f (addrOf m p)).1 (u, v)).2) := by
  have h := cellwise_apply (fun p _ ↦ f (addrOf m p)) hp (rfl : ([] : List Bool).length = 0) u v
  rwa [prepend_nil, prepend_nil] at h

theorem fanTwoV_const (m : ℕ) (s : brinTwoV) : (fanTwoV m fun _ ↦ s) = deep m s := rfl

/-- A single copy is the copy behind that address. -/
theorem fanTwoV_mulSingle {m : ℕ} (i : Addr m) (g : brinTwoV) :
    fanTwoV m (Pi.mulSingle i g) = behind (List.ofFn i) g := by
  refine twoV_ext_deep m fun p hp u v ↦ ?_
  rw [fanTwoV_apply _ hp]
  by_cases h : p = List.ofFn i
  · subst h
    rw [addrOf_ofFn, Pi.mulSingle_eq_same, behind_apply]
  · have h1 : addrOf m p ≠ i := fun h2 ↦ h (by rw [← h2, ofFn_addrOf hp])
    rw [Pi.mulSingle_eq_of_ne h1, behind_apply_of_ne (by rw [hp, List.length_ofFn]) h]
    rfl

/-- One program behind all `2 ^ m` addresses is a word of length `4 m + 1` in five elements. -/
theorem fanTwoV_word (s : brinTwoV) : ∃ (T : Finset brinTwoV) (C : ℕ), ∀ m, ∃ l : List brinTwoV,
    l.length ≤ C * (m + 1) ∧ (∀ x ∈ l, x ∈ T) ∧ l.prod = fanTwoV m fun _ ↦ s := by
  classical
  obtain ⟨a, b, c, d, h⟩ := exists_copy s
  refine ⟨{a, b, s, c, d}, 4, fun m ↦ ⟨List.replicate m a ++ List.replicate m b ++ [s] ++
    List.replicate m c ++ List.replicate m d, ?_, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [fanTwoV_const, h m]
    simp only [List.prod_append, List.prod_replicate, List.prod_singleton]

/-- **The group data used by the analysis, for Brin's group `2V`.** -/
def halfTwoV : HalfData brinTwoV where
  half := half
  half_comm g h := half_commute false g h
  fan := fanTwoV
  fan_const s _ := fanTwoV_word s
  mag := mag
  mag_not := mag_not
  carry b m i := toConst b (List.ofFn i)
  carry_spec b m i g := by
    have h := mag_toConst_intertwine b (List.ofFn i) g
    rw [List.length_ofFn] at h
    rw [fanTwoV_mulSingle]
    exact h.symm
  chart := chart
  chart_spec b i j hij g := ⟨_, chart_conj b hij g⟩

end

end TwoTapes
end GroupApproximation
