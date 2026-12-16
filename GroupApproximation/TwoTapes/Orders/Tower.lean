import GroupApproximation.TwoTapes.Orders.Cone
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Perm.Basic

/-!
# A group that contains families of its own elements

Let `Q` be a group that acts on a set `X` of rooms, by `ρ : Q →* Equiv.Perm X`.  An element of `Tower ρ` is a family of labels in
`Q`, one for each finite word in `X`.  The label of the empty word moves the rooms, and in the room `k` works the element with the
labels `v ↦ F (k :: v)`.  So `Tower ρ` is the wreath product of itself with `Q`:

* `top : Q →* Tower ρ` moves the rooms and does nothing else;
* `base : (X → Tower ρ) →* Tower ρ` lets one element of `Tower ρ` work in each room;
* `top_mul_base`: how they commute; `mem_range_base`: `base` has the elements with the label `1` at the empty word.

**Theorem** (`leftOrderable_tower`).  If `Q` is left-orderable, then `Tower ρ` is.  The action on the rooms may be any action.
The same holds for locally indicable groups (`tame_tower` in `Tame.lean`), by the same labels (`exists_labels`).
-/

namespace GroupApproximation.TwoTapes.Orders

variable {X Q : Type} [Group Q]

/-- The product of two families of labels.  In the room `k` the first factor meets what the second one does in the room that the
first one moves to `k`. -/
def mulLabel (ρ : Q →* Equiv.Perm X) : (List X → Q) → (List X → Q) → List X → Q
  | F, F', [] => F [] * F' []
  | F, F', k :: v => mulLabel ρ (fun v => F (k :: v)) (fun v => F' ((ρ (F []))⁻¹ k :: v)) v

/-- The inverse of a family of labels. -/
def invLabel (ρ : Q →* Equiv.Perm X) : (List X → Q) → List X → Q
  | F, [] => (F [])⁻¹
  | F, k :: v => invLabel ρ (fun v => F (ρ (F []) k :: v)) v

/-- The families of labels in `Q`, with this product. -/
def Tower (_ : Q →* Equiv.Perm X) : Type := List X → Q

namespace Tower

variable {ρ : Q →* Equiv.Perm X}

@[ext] theorem ext {F F' : Tower ρ} (h : ∀ v, F v = F' v) : F = F' := funext h

theorem one_mulLabel (F : List X → Q) (v : List X) : mulLabel ρ (fun _ => 1) F v = F v := by
  induction v generalizing F with
  | nil => exact one_mul _
  | cons k v ih =>
    show mulLabel ρ (fun _ => 1) (fun v => F ((ρ 1)⁻¹ k :: v)) v = _
    rw [ih, map_one]; rfl

theorem inv_mulLabel (F : List X → Q) (v : List X) : mulLabel ρ (invLabel ρ F) F v = 1 := by
  induction v generalizing F with
  | nil => exact inv_mul_cancel _
  | cons k v ih =>
    show mulLabel ρ (invLabel ρ fun v => F (ρ (F []) k :: v)) (fun v => F ((ρ (F [])⁻¹)⁻¹ k :: v)) v = _
    rw [map_inv, inv_inv]
    exact ih _

theorem mulLabel_assoc (F F' F'' : List X → Q) (v : List X) :
    mulLabel ρ (mulLabel ρ F F') F'' v = mulLabel ρ F (mulLabel ρ F' F'') v := by
  induction v generalizing F F' F'' with
  | nil => exact mul_assoc _ _ _
  | cons k v ih =>
    show mulLabel ρ (mulLabel ρ (fun v => F (k :: v)) fun v => F' ((ρ (F []))⁻¹ k :: v))
        (fun v => F'' ((ρ (F [] * F' []))⁻¹ k :: v)) v
      = mulLabel ρ (fun v => F (k :: v)) (mulLabel ρ (fun v => F' ((ρ (F []))⁻¹ k :: v))
        fun v => F'' ((ρ (F' []))⁻¹ ((ρ (F []))⁻¹ k) :: v)) v
    rw [ih, map_mul, mul_inv_rev]; rfl

instance : Mul (Tower ρ) := ⟨mulLabel ρ⟩
instance : One (Tower ρ) := ⟨fun _ => 1⟩
instance : Inv (Tower ρ) := ⟨invLabel ρ⟩

instance : Group (Tower ρ) :=
  Group.ofLeftAxioms (fun F F' F'' => funext (mulLabel_assoc F F' F'')) (fun F => funext (one_mulLabel F))
    fun F => funext (inv_mulLabel F)

theorem mul_nil (F F' : Tower ρ) : (F * F') [] = F [] * F' [] := rfl

theorem one_apply (v : List X) : (1 : Tower ρ) v = 1 := rfl

/-- The label of the empty word. -/
def head : Tower ρ →* Q where
  toFun F := F []
  map_one' := rfl
  map_mul' _ _ := rfl

/-- An element that only moves the rooms. -/
def top : Q →* Tower ρ where
  toFun q := fun v => match v with
    | [] => q
    | _ :: _ => 1
  map_one' := by ext v; cases v <;> rfl
  map_mul' q q' := by
    ext v
    cases v with
    | nil => rfl
    | cons k v => exact (one_mulLabel (ρ := ρ) (fun _ => 1) v).symm

/-- One element for each room. -/
def base : (X → Tower ρ) →* Tower ρ where
  toFun f := fun v => match v with
    | [] => 1
    | k :: v => f k v
  map_one' := by ext v; cases v <;> rfl
  map_mul' f g := by
    ext v
    cases v with
    | nil => exact (one_mul (1 : Q)).symm
    | cons k v =>
      show (f k * g k) v = (f k * g ((ρ 1)⁻¹ k)) v
      rw [map_one]; rfl

theorem head_top (q : Q) : head (top q : Tower ρ) = q := rfl

theorem head_base (f : X → Tower ρ) : head (base f) = 1 := rfl

theorem base_injective : Function.Injective (base : (X → Tower ρ) →* Tower ρ) := fun f g h => by
  ext k v
  exact congrFun h (k :: v)

theorem mem_range_base {F : Tower ρ} : F ∈ (base : (X → Tower ρ) →* Tower ρ).range ↔ F ∈ (head : Tower ρ →* Q).ker := by
  constructor
  · rintro ⟨f, rfl⟩
    exact head_base f
  · intro h
    refine ⟨fun k v => F (k :: v), ?_⟩
    ext v
    cases v with
    | nil => exact (show F [] = 1 from h).symm
    | cons k v => rfl

theorem top_mul_base (q : Q) (f : X → Tower ρ) : top q * base f = base (fun k => f ((ρ q)⁻¹ k)) * top q := by
  ext v
  cases v with
  | nil => exact (mul_one q).trans (one_mul q).symm
  | cons k v =>
    show ((1 : Tower ρ) * f ((ρ q)⁻¹ k)) v = (f ((ρ q)⁻¹ k) * (1 : Tower ρ)) v
    rw [one_mul, mul_one]

theorem conj_base (q : Q) (f : X → Tower ρ) : top q * base f * (top q)⁻¹ = base (fun k => f ((ρ q)⁻¹ k)) := by
  rw [top_mul_base, mul_inv_cancel_right]

/-! ### The order -/

/-- If all shorter words have the label `1`, then the labels multiply. -/
theorem mulLabel_first (F F' : List X → Q) (v : List X) (h : ∀ w : List X, w.length < v.length → F w = 1) :
    mulLabel ρ F F' v = F v * F' v := by
  induction v generalizing F F' with
  | nil => rfl
  | cons k v ih =>
    show mulLabel ρ (fun v => F (k :: v)) (fun v => F' ((ρ (F []))⁻¹ k :: v)) v = _
    rw [ih _ _ fun w hw => h (k :: w) (Nat.succ_lt_succ hw), h [] (Nat.succ_pos _), map_one]; rfl

variable (ρ) in
/-- The labels, in a well-order of the words in which shorter words come first: the first labels that are not `1` multiply. -/
theorem exists_labels : ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (lab : Tower ρ → I → Q),
    (∀ F, (∀ i, lab F i = 1) ↔ F = 1) ∧
      ∀ F F' i, (∀ j < i, lab F j = 1) → (∀ j < i, lab F' j = 1) → lab (F * F') i = lab F i * lab F' i := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT (List X)
  refine ⟨ℕ ×ₗ List X, inferInstance, inferInstance,
    fun F i => if (ofLex i).2.length = (ofLex i).1 then F (ofLex i).2 else 1, fun F => ⟨fun h1 => ?_, ?_⟩, ?_⟩
  · ext v
    have h2 := h1 (toLex (v.length, v))
    exact (if_pos rfl).symm.trans h2
  · rintro rfl i
    exact ite_self _
  · intro F F' i h1 _
    show (if _ then _ else _) = (if _ then _ else _) * (if _ then _ else _)
    split_ifs with h2
    · refine mulLabel_first F F' _ fun w hw => ?_
      have h3 := h1 (toLex (w.length, w)) (Prod.Lex.left _ _ (hw.trans_eq h2))
      exact (if_pos rfl).symm.trans h3
    · exact (mul_one 1).symm

/-- **The group `Tower ρ` is left-orderable, if `Q` is.** -/
theorem leftOrderable_tower (h : LeftOrderable Q) : LeftOrderable (Tower ρ) := by
  obtain ⟨I, _, _, lab, h1, h2⟩ := exists_labels ρ
  exact h.of_labels lab h1 h2

end Tower

end GroupApproximation.TwoTapes.Orders
