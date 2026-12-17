/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BrinNvKazhdan.Exchange

/-!
# Acting inside bricks

* `cellwise M φ` acts on each brick `p` with word lengths `M` as `φ p` acts on the whole cube: it sends `p u` to
  `p (φ p u)`. It is a homomorphism in the family `φ`;
* `inside p g` acts as `g` inside the one brick `p` and fixes all other points;
* `conj_inside`: conjugation by an element which replaces `p` by `a` carries `inside p g` to `inside a g`;
* `inside_commute`: actions inside disjoint bricks commute;
* `prod_inside`: `cellwise M φ` is the product of the actions inside the single bricks, in any order.
-/

@[expose] public section

set_option autoImplicit false

namespace BrinNvKazhdan

noncomputable section

variable {n : ℕ}

/-! ### Different actions in all bricks of a grid at once -/

/-- Act in each brick `p` with word lengths `M` as `φ p`. -/
def cellFun (M : Fin n → ℕ) (φ : Address n → brinV n) (x : Cube n) : Cube n :=
  fill (firsts M x) ((φ (firsts M x)).1 (rests M x))

theorem cellFun_fill {M : Fin n → ℕ} (φ : Address n → brinV n) {p : Address n}
    (hp : ∀ i, (p i).length = M i) (u : Cube n) :
    cellFun M φ (fill p u) = fill p ((φ p).1 u) := by
  rw [cellFun, firsts_fill hp, rests_fill hp]

theorem cellFun_cellFun (M : Fin n → ℕ) (φ ψ : Address n → brinV n) (x : Cube n) :
    cellFun M φ (cellFun M ψ x) = cellFun M (φ * ψ) x := by
  obtain ⟨p, u, hp, rfl⟩ := exists_fill M x
  rw [cellFun_fill ψ hp, cellFun_fill φ hp, cellFun_fill (φ * ψ) hp]
  rfl

theorem cellFun_one (M : Fin n → ℕ) (x : Cube n) :
    cellFun M (1 : Address n → brinV n) x = x := by
  obtain ⟨p, u, hp, rfl⟩ := exists_fill M x
  rw [cellFun_fill _ hp]
  rfl

/-- `cellFun` as a permutation. -/
def cellPerm (M : Fin n → ℕ) (φ : Address n → brinV n) : Equiv.Perm (Cube n) where
  toFun := cellFun M φ
  invFun := cellFun M φ⁻¹
  left_inv x := by rw [cellFun_cellFun, inv_mul_cancel, cellFun_one]
  right_inv x := by rw [cellFun_cellFun, mul_inv_cancel, cellFun_one]

theorem cellPerm_mem (M : Fin n → ℕ) (φ : Address n → brinV n) : cellPerm M φ ∈ brinV n := by
  refine mem_brinV_of_local fun x ↦ ?_
  obtain ⟨p, u, hp, rfl⟩ := exists_fill M x
  obtain ⟨c, a, v, rfl, h⟩ := (show IsLocalReplacement (φ p).1 from (φ p).2) u
  refine ⟨p ++ c, p ++ a, ⟨v, fill_append p c v⟩, fun w ↦ ?_⟩
  rw [fill_append, fill_append, ← h w]
  exact cellFun_fill φ hp _

/-- **Acting in all bricks of a grid at once**, as a homomorphism in the family `φ`. -/
def cellwise (M : Fin n → ℕ) : (Address n → brinV n) →* brinV n where
  toFun φ := ⟨cellPerm M φ, cellPerm_mem M φ⟩
  map_one' := Subtype.ext (Equiv.ext fun x ↦ cellFun_one M x)
  map_mul' φ ψ := Subtype.ext (Equiv.ext fun x ↦ (cellFun_cellFun M φ ψ x).symm)

theorem cellwise_apply {M : Fin n → ℕ} (φ : Address n → brinV n) {p : Address n}
    (hp : ∀ i, (p i).length = M i) (u : Cube n) :
    (cellwise M φ).1 (fill p u) = fill p ((φ p).1 u) :=
  cellFun_fill φ hp u

theorem cellwise_replaces {M : Fin n → ℕ} {φ : Address n → brinV n} {p c a : Address n}
    (hp : ∀ i, (p i).length = M i) (h : ReplacesPrefixes (φ p).1 c a) :
    ReplacesPrefixes (cellwise M φ).1 (p ++ c) (p ++ a) := by
  intro u
  rw [fill_append p c u, fill_append p a u, cellwise_apply φ hp, h u]

theorem cellwise_pow_replaces {M : Fin n → ℕ} {φ : Address n → brinV n} {p c a : Address n} {k : ℕ}
    (hp : ∀ i, (p i).length = M i) (h : ReplacesPrefixes (φ p ^ k).1 c a) :
    ReplacesPrefixes (cellwise M φ ^ k).1 (p ++ c) (p ++ a) := by
  rw [← map_pow]
  exact cellwise_replaces hp h

/-- Only the values on the bricks of the grid matter. -/
theorem cellwise_congr {M : Fin n → ℕ} {φ ψ : Address n → brinV n}
    (h : ∀ p : Address n, (∀ i, (p i).length = M i) → φ p = ψ p) : cellwise M φ = cellwise M ψ := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  obtain ⟨p, u, hp, rfl⟩ := exists_fill M x
  rw [cellwise_apply φ hp, cellwise_apply ψ hp, h p hp]

/-! ### Acting inside one brick -/

/-- **Acting inside a brick**: `inside p g` sends `p u` to `p (g u)` and fixes every point outside `brick p`. -/
def inside (p : Address n) : brinV n →* brinV n :=
  (cellwise fun i ↦ (p i).length).comp (MonoidHom.mulSingle (fun _ : Address n ↦ brinV n) p)

theorem inside_eq {M : Fin n → ℕ} {p : Address n} (hp : ∀ i, (p i).length = M i) (g : brinV n) :
    inside p g = cellwise M (Pi.mulSingle p g) := by
  obtain rfl : (fun i ↦ (p i).length) = M := funext hp
  rfl

theorem inside_apply (p : Address n) (g : brinV n) (u : Cube n) :
    (inside p g).1 (fill p u) = fill p (g.1 u) := by
  have h := cellwise_apply (M := fun i ↦ (p i).length) (Pi.mulSingle p g : Address n → brinV n)
    (p := p) (fun _ ↦ rfl) u
  rw [Pi.mulSingle_eq_same] at h
  exact h

theorem inside_of_not {p : Address n} {x : Cube n} (hx : x ∉ brick p) (g : brinV n) :
    (inside p g).1 x = x := by
  obtain ⟨q, u, hq, rfl⟩ := exists_fill (fun i ↦ (p i).length) x
  have hne : q ≠ p := by
    intro h
    apply hx
    rw [← h]
    exact fill_mem_brick q u
  have h := cellwise_apply (M := fun i ↦ (p i).length) (Pi.mulSingle p g : Address n → brinV n) hq u
  rw [Pi.mulSingle_eq_of_ne hne] at h
  exact h

theorem ReplacesPrefixes.inside {g : brinV n} {c a : Address n} (h : ReplacesPrefixes g.1 c a)
    (p : Address n) : ReplacesPrefixes (inside p g).1 (p ++ c) (p ++ a) := by
  intro u
  rw [fill_append p c u, fill_append p a u, inside_apply, h u]

/-- An action inside a brick fixes every brick disjoint from it. -/
theorem inside_fixes {p c : Address n} (h : Disjoint (brick c) (brick p)) (g : brinV n) :
    ReplacesPrefixes (inside p g).1 c c :=
  fun u ↦ inside_of_not (Set.disjoint_left.1 h (fill_mem_brick c u)) g

/-- Acting inside a brick inside a brick. -/
theorem inside_inside (p q : Address n) (g : brinV n) : inside p (inside q g) = inside (p ++ q) g := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  by_cases hx : x ∈ brick p
  · obtain ⟨u, rfl⟩ := hx
    rw [inside_apply]
    by_cases hu : u ∈ brick q
    · obtain ⟨v, rfl⟩ := hu
      rw [inside_apply, ← fill_append p q v, inside_apply, fill_append]
    · have h : fill p u ∉ brick (p ++ q) := by
        rintro ⟨v, hv⟩
        rw [fill_append] at hv
        exact hu ⟨v, fill_injective p hv⟩
      rw [inside_of_not hu, inside_of_not h]
  · rw [inside_of_not hx, inside_of_not fun h ↦ hx (brick_append_subset p q h)]

/-- Conjugating an action inside a brick by a prefix replacement moves it to the image brick. -/
theorem conj_inside {f : brinV n} {p a : Address n} (hf : ReplacesPrefixes f.1 p a) (g : brinV n) :
    f * inside p g * f⁻¹ = inside a g := by
  refine mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun x ↦ ?_))
  rw [mul_apply, mul_apply]
  by_cases hx : x ∈ brick p
  · obtain ⟨u, rfl⟩ := hx
    rw [inside_apply, hf (g.1 u), hf u, inside_apply]
  · have h : f.1 x ∉ brick a := by
      rintro ⟨v, hv⟩
      rw [← hf v] at hv
      exact hx ⟨v, f.1.injective hv⟩
    rw [inside_of_not hx, inside_of_not h]

/-- Actions inside disjoint bricks commute. -/
theorem inside_commute {p a : Address n} (h : Disjoint (brick p) (brick a)) (g g' : brinV n) :
    Commute (inside p g) (inside a g') := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rw [mul_apply, mul_apply]
  by_cases hx : x ∈ brick p
  · obtain ⟨u, rfl⟩ := hx
    rw [inside_fixes h g' u, inside_apply, inside_fixes h g' _]
  · rw [inside_of_not hx]
    by_cases ha : x ∈ brick a
    · obtain ⟨u, rfl⟩ := ha
      rw [inside_apply, inside_fixes h.symm g _]
    · rw [inside_of_not ha, inside_of_not hx]

/-- An exchange inside a brick. -/
theorem inside_exch (p a b : Address n) : inside p (exch a b) = exch (p ++ a) (p ++ b) := by
  by_cases h : Disjoint (brick a) (brick b)
  · refine eq_exch ((disjoint_append_iff p).2 h) ((exch_left h).inside p) ((exch_right h).inside p)
      fun x h1 h2 ↦ ?_
    by_cases hx : x ∈ brick p
    · obtain ⟨u, rfl⟩ := hx
      have h3 : ∀ c : Address n, u ∈ brick c → fill p u ∈ brick (p ++ c) := by
        rintro c ⟨v, rfl⟩
        exact ⟨v, fill_append p c v⟩
      rw [inside_apply, exch_of_not (fun h4 ↦ h1 (h3 a h4)) fun h4 ↦ h2 (h3 b h4)]
    · exact inside_of_not hx _
  · rw [exch_of_not_disjoint h, exch_of_not_disjoint fun h' ↦ h ((disjoint_append_iff p).1 h'), map_one]

/-! ### Products over the bricks of a grid -/

/-- Actions inside different bricks of one grid, multiplied in any order. -/
theorem prod_inside {M : Fin n → ℕ} (φ : Address n → brinV n) (l : List (Address n))
    (hl : ∀ p ∈ l, ∀ i, (p i).length = M i) (hnd : l.Nodup) :
    (l.map fun p ↦ inside p (φ p)).prod = cellwise M fun p ↦ if p ∈ l then φ p else 1 := by
  induction l with
  | nil =>
    have h : (fun p : Address n ↦ if p ∈ ([] : List (Address n)) then φ p else 1) = 1 :=
      funext fun p ↦ ite_eq_right List.not_mem_nil
    rw [h, map_one, List.map_nil, List.prod_nil]
  | cons p l ih =>
    obtain ⟨hpl, hnd'⟩ := List.nodup_cons.1 hnd
    rw [List.map_cons, List.prod_cons, ih (fun q hq ↦ hl q (List.mem_cons_of_mem p hq)) hnd',
      inside_eq (hl p List.mem_cons_self), ← map_mul]
    congr 1
    funext q
    rw [Pi.mul_apply]
    by_cases hq : q = p
    · subst hq
      rw [Pi.mulSingle_eq_same, ite_eq_right hpl, ite_eq_left List.mem_cons_self, mul_one]
    · rw [Pi.mulSingle_eq_of_ne hq, one_mul]
      by_cases h : q ∈ l
      · rw [ite_eq_left h, ite_eq_left (List.mem_cons_of_mem p h)]
      · rw [ite_eq_right h, ite_eq_right fun h' ↦ (List.mem_cons.1 h').elim hq h]

/-- A subgroup which contains the actions inside the single bricks of a grid contains the action in all of them. -/
theorem cellwise_mem {K : Subgroup (brinV n)} {M : Fin n → ℕ} {φ : Address n → brinV n}
    (h : ∀ p, inside p (φ p) ∈ K) : cellwise M φ ∈ K := by
  have h1 := prod_inside (M := M) φ (cells M).toList
    (fun p hp ↦ mem_cells.1 (Finset.mem_toList.1 hp)) (Finset.nodup_toList _)
  have h2 : cellwise M (fun p ↦ if p ∈ (cells M).toList then φ p else 1) = cellwise M φ :=
    cellwise_congr fun p hp ↦ ite_eq_left (Finset.mem_toList.2 (mem_cells.2 hp))
  rw [← h2, ← h1]
  refine list_prod_mem fun x hx ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact h p

end

end BrinNvKazhdan
