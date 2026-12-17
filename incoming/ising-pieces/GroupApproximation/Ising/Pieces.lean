import Mathlib
import GroupApproximation.Ising.Contours

/-!
# Lowering the columns of an interface, and the pieces that are cut off on the way

A group of walls is removed from an interface by lowering columns, one site at a time.  In the
middle of a sweep some columns have come down by one and others have not, and the surface may fall
into pieces.  This file shows that a configuration `σ` contains only few such surfaces.

* `exists_close`: let `t` arise from an interface `s` by moving each site inside its column, by the
  same amount around each vertex, except over the cells of `C` and, by an error of at most one, over
  the cells of `K`.  Then a finite piece of `t` that has nothing over `C` comes close to the rest of
  `t`, and it does so over `K`.
* `card_states_le`: at most `c ^ N` surfaces of this kind are made of components of a given `σ`, if
  they agree over `C` and have at most `N` plaquettes over `C ∪ K`.
* `moved_state`: the surfaces in the middle of a sweep are of this kind.  Here `K` consists of the
  cells around one slice of the swept set.
-/

set_option autoImplicit false

namespace ColdIsing.Pieces

open LinkedSets Contours

variable {D : ℕ}

/-- In `ZMod 2` every element is its own negative. -/
theorem twice : ∀ x : ZMod 2, x + x = 0 := by decide

/-! ## 0. Sites over cells -/

section Up

/-- The site over the cell `u` at the height `z`. -/
def up (u : Site D) (z : ℤ) : Site (D + 1) :=
  Fin.cons z u

theorem exists_up (x : Site (D + 1)) : ∃ (u : Site D) (z : ℤ), x = up u z :=
  ⟨Fin.tail x, x 0, (Fin.cons_self_tail x).symm⟩

theorem up_vert (u : Site D) (z m : ℤ) :
    up u z + (Pi.single 0 m : Site (D + 1)) = up u (z + m) := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [Pi.add_apply, Pi.single_eq_same]
    rfl
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]
    rfl

theorem up_hor (u : Site D) (z : ℤ) (i : Fin D) :
    up u z + (Pi.single i.succ 1 : Site (D + 1)) = up (u + (Pi.single i 1 : Site D)) z := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, add_zero]
    rfl
  · change u j + (Pi.single i.succ 1 : Site (D + 1)) j.succ = u j + (Pi.single i 1 : Site D) j
    by_cases h : j = i
    · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    · have h' : j.succ ≠ i.succ := fun h₀ ↦ h (Fin.succ_injective _ h₀)
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- The plaquette `b`, shifted vertically by `m`. -/
def lift (m : ℤ) (b : Bond (D + 1)) : Bond (D + 1) :=
  (b.1 + (Pi.single 0 m : Site (D + 1)), b.2)

theorem lift_square {x : Site (D + 1)} {i j : Fin (D + 1)} {b : Bond (D + 1)} (m : ℤ)
    (h : b ∈ square x i j) : lift m b ∈ square (x + (Pi.single 0 m : Site (D + 1))) i j := by
  have e : ∀ k : Fin (D + 1), x + (Pi.single k 1 : Site (D + 1)) + (Pi.single 0 m : Site (D + 1)) =
      x + (Pi.single 0 m : Site (D + 1)) + (Pi.single k 1 : Site (D + 1)) :=
    fun k ↦ add_right_comm _ _ _
  rcases mem_square.1 h with h | h | h | h
  · rw [h]
    exact mem_square.2 (Or.inl rfl)
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inl (Prod.ext (e i) rfl)))
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))
  · rw [h]
    exact mem_square.2 (Or.inr (Or.inr (Or.inr (Prod.ext (e j) rfl))))

theorem lift_near {a b : Bond (D + 1)} (m : ℤ) (h : b ∈ near a) : lift m b ∈ near (lift m a) := by
  obtain ⟨x, i, j, hij, h₁, h₂⟩ := mem_near.1 h
  exact mem_near.2 ⟨_, i, j, hij, lift_square m h₁, lift_square m h₂⟩

end Up

/-! ## 1. The cells around a vertex -/

section Around

variable {d : ℕ}

/-- `v` is one of the cells around the vertex `u + (1, …, 1)`. -/
def Around (u v : Site d) : Prop :=
  ∀ j, u j ≤ v j ∧ v j ≤ u j + 1

/-- `y` is one of the two sites that the plaquette `b` separates. -/
def Of (b : Bond d) (y : Site d) : Prop :=
  y = b.1 ∨ y = b.1 + (Pi.single b.2 1 : Site d)

theorem step_le (i k : Fin d) :
    (0 : ℤ) ≤ (Pi.single i 1 : Site d) k ∧ (Pi.single i 1 : Site d) k ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem step_add_le {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    (Pi.single i 1 : Site d) k + (Pi.single j 1 : Site d) k ≤ 1 := by
  by_cases h : k = i
  · have h' : k ≠ j := fun e ↦ hij (h.symm.trans e)
    rw [Pi.single_eq_of_ne h', add_zero]
    exact (step_le i k).2
  · rw [Pi.single_eq_of_ne h, zero_add]
    exact (step_le j k).2

/-- The sites of the plaquettes of a unit square lie around one vertex. -/
theorem around_square {x : Site d} {i j : Fin d} (hij : i ≠ j) {b : Bond d}
    (hb : b ∈ square x i j) {y : Site d} (hy : Of b y) : Around x y := by
  have key : ∀ y' : Site d, (y' = x ∨ y' = x + (Pi.single i 1 : Site d) ∨
      y' = x + (Pi.single j 1 : Site d) ∨
        y' = x + (Pi.single i 1 : Site d) + (Pi.single j 1 : Site d)) → Around x y' := by
    intro y' h k
    have h₁ := step_le i k
    have h₂ := step_le j k
    have h₃ := step_add_le hij k
    rcases h with e | e | e | e
    · rw [e]
      constructor <;> omega
    · rw [e, Pi.add_apply]
      constructor <;> omega
    · rw [e, Pi.add_apply]
      constructor <;> omega
    · rw [e, Pi.add_apply, Pi.add_apply]
      constructor <;> omega
  refine key y ?_
  rcases mem_square.1 hb with e | e | e | e
  · subst e
    rcases hy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · subst e
    rcases hy with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · subst e
    rcases hy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · subst e
    rcases hy with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (h.trans (add_right_comm _ _ _))))

theorem bd_congr {f g : Site d → ZMod 2} {b : Bond d} (h : ∀ y, Of b y → f y = g y) :
    bd f b = bd g b := by
  change f b.1 + f (b.1 + (Pi.single b.2 1 : Site d)) =
    g b.1 + g (b.1 + (Pi.single b.2 1 : Site d))
  rw [h _ (Or.inl rfl), h _ (Or.inr rfl)]

theorem bd_add (f g : Site d → ZMod 2) (b : Bond d) :
    bd (fun y ↦ f y + g y) b = bd f b + bd g b :=
  add_add_add_comm _ _ _ _

theorem bdry_empty : bdry (∅ : Finset (Site d)) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun b hb ↦ ?_
  rcases mem_or_mem hb with h | h
  · exact absurd h (Finset.notMem_empty _)
  · exact absurd h (Finset.notMem_empty _)

end Around

/-! ## 2. Moving each site inside its column -/

section Move

/-- The surface with the columns `a`. -/
def stack (a : Site D → ℤ → ZMod 2) (x : Site (D + 1)) : ZMod 2 :=
  a (Fin.tail x) (x 0)

/-- Each site `(v, z)` is moved to `(v, θ v z)`. -/
def move (θ : Site D → ℤ → ℤ) (x : Site (D + 1)) : Site (D + 1) :=
  up (Fin.tail x) (θ (Fin.tail x) (x 0))

theorem up_tail (x : Site (D + 1)) : up (Fin.tail x) (x 0) = x :=
  Fin.cons_self_tail x

/-- The sites that are moved into a finite set. -/
theorem exists_pull {θ : Site D → ℤ → ℤ} (h : ∃ M : ℤ, ∀ v z, |θ v z - z| ≤ M)
    (V : Finset (Site (D + 1))) :
    ∃ V' : Finset (Site (D + 1)), ∀ x, x ∈ V' ↔ move θ x ∈ V := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨(V.biUnion fun y ↦ (Finset.Icc (y 0 - M) (y 0 + M)).image (up (Fin.tail y))).filter
    fun x ↦ move θ x ∈ V, fun x ↦ ?_⟩
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_biUnion.2 ⟨_, h, Finset.mem_image.2 ⟨x 0, ?_, ?_⟩⟩, h⟩⟩
  · have h₁ := abs_le.1 (hM (Fin.tail x) (x 0))
    change x 0 ∈ Finset.Icc (θ (Fin.tail x) (x 0) - M) (θ (Fin.tail x) (x 0) + M)
    rw [Finset.mem_Icc]
    constructor <;> linarith [h₁.1, h₁.2]
  · change up (Fin.tail x) (x 0) = x
    exact up_tail x

/-- Over a cell without horizontal plaquettes of `∂V` there is no site of `V`. -/
theorem notMem_of_no_hor {V : Finset (Site (D + 1))} {u : Site D}
    (h : ∀ z, (up u z, (0 : Fin (D + 1))) ∉ bdry V) (z : ℤ) : up u z ∉ V := by
  intro hz
  have hstep : ∀ n : ℕ, up u (z + n) ∈ V := by
    intro n
    induction n with
    | zero => rwa [Nat.cast_zero, add_zero]
    | succ n ih =>
      by_contra hn
      refine h (z + n) (mem_bdry.2 ?_)
      change ind V (up u (z + n)) + ind V (up u (z + n) + (Pi.single 0 1 : Site (D + 1))) ≠ 0
      have e : z + (n : ℤ) + 1 = z + ((n + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [up_vert, e, ind_of_mem ih, ind_of_notMem hn, add_zero]
      exact one_ne
  obtain ⟨R, _, hR⟩ := exists_bound V
  obtain ⟨n, hn⟩ := exists_large R z
  have h₁ := (le_abs_self _).trans (hR _ (hstep n) 0)
  change z + (n : ℤ) ≤ R at h₁
  omega

/-- A function that does not change along a piece of a column. -/
theorem const_vert {ρ : Site (D + 1) → ZMod 2} {v : Site D} {lo : ℤ} (n : ℕ)
    (h : ∀ z, lo ≤ z → z < lo + n → bd ρ (up v z, 0) = 0) : ρ (up v (lo + n)) = ρ (up v lo) := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero]
  | succ n ih =>
    have h₂ : ρ (up v (lo + n)) + ρ (up v (lo + n) + (Pi.single 0 1 : Site (D + 1))) = 0 :=
      h (lo + n) (by omega) (by omega)
    have e : lo + (n : ℤ) + 1 = lo + ((n + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [up_vert, e] at h₂
    rw [← eq_of_add_eq_zero h₂]
    exact ih fun z hz hz' ↦ h z hz (by omega)

/-- If a function changes between the two sites of a plaquette after they have been moved, then it
changes across some plaquette over the cells around the same vertex, at nearly the same height. -/
theorem exists_change {θ : Site D → ℤ → ℤ} {ρ : Site (D + 1) → ZMod 2} {m h : ℤ} {u : Site D}
    (hθ : ∀ v, Around u v → ∀ z, z + m - 1 ≤ θ v z ∧ θ v z ≤ z + m + 1) {b : Bond (D + 1)}
    (hb : ∀ y, Of b y → Around u (Fin.tail y) ∧ h ≤ y 0 ∧ y 0 ≤ h + 1)
    (hne : bd (fun x ↦ ρ (move θ x)) b ≠ 0) :
    ∃ p : Bond (D + 1), bd ρ p ≠ 0 ∧ (∀ y, Of p y → Around u (Fin.tail y)) ∧
      h + m - 1 ≤ p.1 0 ∧ p.1 0 ≤ h + m + 2 := by
  by_contra hcon
  have hno : ∀ p : Bond (D + 1), (∀ y, Of p y → Around u (Fin.tail y)) → h + m - 1 ≤ p.1 0 →
      p.1 0 ≤ h + m + 2 → bd ρ p = 0 := by
    intro p h₁ h₂ h₃
    by_contra h₄
    exact hcon ⟨p, h₄, h₁, h₂, h₃⟩
  have hcol : ∀ v, Around u v → ∀ z, h ≤ z → z ≤ h + 1 →
      ρ (up v (θ v z)) = ρ (up v (h + m - 1)) := by
    intro v hv z hz hz'
    have h₁ := hθ v hv z
    obtain ⟨n, hn⟩ : ∃ n : ℕ, θ v z = h + m - 1 + n :=
      ⟨(θ v z - (h + m - 1)).toNat, by omega⟩
    rw [hn]
    refine const_vert n fun y hy hy' ↦ hno (up v y, 0) (fun x hx ↦ ?_) hy ?_
    · rcases hx with e | e
      · rw [e]
        exact hv
      · rw [e]
        change Around u (Fin.tail (up v y + (Pi.single 0 1 : Site (D + 1))))
        rw [up_vert]
        exact hv
    · change y ≤ h + m + 2
      omega
  obtain ⟨x, k⟩ := b
  have h₁ := hb x (Or.inl rfl)
  have h₂ := hb (x + (Pi.single k 1 : Site (D + 1))) (Or.inr rfl)
  refine hne ?_
  change ρ (up (Fin.tail x) (θ (Fin.tail x) (x 0))) +
    ρ (up (Fin.tail (x + (Pi.single k 1 : Site (D + 1))))
      (θ (Fin.tail (x + (Pi.single k 1 : Site (D + 1))))
        ((x + (Pi.single k 1 : Site (D + 1))) 0))) = 0
  rw [hcol _ h₁.1 _ h₁.2.1 h₁.2.2, hcol _ h₂.1 _ h₂.2.1 h₂.2.2]
  -- the two cells are equal or neighbours
  have hk' : k = 0 ∨ ∃ i : Fin D, k = i.succ :=
    Fin.cases (motive := fun k ↦ k = 0 ∨ ∃ i : Fin D, k = i.succ) (Or.inl rfl)
      (fun i ↦ Or.inr ⟨i, rfl⟩) k
  rcases hk' with hk | ⟨i, hk⟩
  · have e : Fin.tail (x + (Pi.single k 1 : Site (D + 1))) = Fin.tail x := by
      funext j
      change x j.succ + (Pi.single k 1 : Site (D + 1)) j.succ = x j.succ
      rw [hk, Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]
    rw [e]
    exact twice _
  · have e : Fin.tail (x + (Pi.single k 1 : Site (D + 1))) =
        Fin.tail x + (Pi.single i 1 : Site D) := by
      funext j
      change x j.succ + (Pi.single k 1 : Site (D + 1)) j.succ =
        x j.succ + (Pi.single i 1 : Site D) j
      rw [hk]
      by_cases h' : j = i
      · rw [h', Pi.single_eq_same, Pi.single_eq_same]
      · have h'' : j.succ ≠ i.succ := fun h₀ ↦ h' (Fin.succ_injective _ h₀)
        rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h'']
    have h₃ : bd ρ (up (Fin.tail x) (h + m - 1), i.succ) = 0 := by
      refine hno _ (fun y hy ↦ ?_) le_rfl ?_
      · rcases hy with e' | e'
        · rw [e']
          exact h₁.1
        · rw [e']
          change Around u (Fin.tail (up (Fin.tail x) (h + m - 1) +
            (Pi.single i.succ 1 : Site (D + 1))))
          rw [up_hor, ← e]
          exact h₂.1
      · change h + m - 1 ≤ h + m + 2
        omega
    rw [e, ← up_hor]
    exact h₃

end Move

/-! ## 3. A piece that is cut off comes close to the rest -/

section Pieces

/-- The plaquette `b` lies over a cell of `Y` or beside one. -/
def Over (Y : Set (Site D)) (b : Bond (D + 1)) : Prop :=
  ∃ y, Of b y ∧ Fin.tail y ∈ Y

/-- The places of two plaquettes differ by at most four in each direction. -/
def Close (p q : Bond (D + 1)) : Prop :=
  ∀ k, |q.1 k - p.1 k| ≤ 4

theorem Close.symm {p q : Bond (D + 1)} (h : Close p q) : Close q p := fun k ↦ by
  rw [abs_sub_comm]
  exact h k

/-- The surface `t` arises from `s` by moving each site inside its column: the spin of `s` at
`(v, z)` is that of `t` at `(v, θ v z)`.  Around each vertex all sites are moved by the same amount,
with two exceptions.  Around a vertex all of whose cells belong to `C` nothing is said.  Around a
vertex all of whose cells belong to `K` the amounts may differ by one from a common value. -/
structure Moved (C K : Set (Site D)) (s t : Site D → ℤ → ZMod 2) (θ : Site D → ℤ → ℤ) : Prop where
  bound : ∃ M : ℤ, ∀ v z, |θ v z - z| ≤ M
  onto : ∀ v y, (∃ z, θ v z = y) ∨ t v y = t v (y + 1) ∧ ∃ z, θ v z = y + 1
  around : ∀ u, (∀ v, Around u v → v ∈ C) ∨ (∀ v, Around u v → ∀ z, s v z = t v (θ v z)) ∧
    ∃ m : ℤ, (∀ v, Around u v → ∀ z, θ v z = z + m) ∨
      (∀ v, Around u v → v ∈ K) ∧ ∀ v, Around u v → ∀ z, z + m - 1 ≤ θ v z ∧ θ v z ≤ z + m + 1

/-- **A finite piece of `t` that has no site over `C` comes close to the rest of `t`, over `K`.**
Otherwise the piece, moved back, would be a finite piece of `s`, and `s` has none. -/
theorem exists_close (hD : 1 ≤ D) {C K : Set (Site D)} {s t : Site D → ℤ → ZMod 2}
    {θ : Site D → ℤ → ℤ} (h : Moved C K s t θ) (hs : NoBubble (bd (stack s)))
    {V : Finset (Site (D + 1))} (hne : V.Nonempty) (hV : Isolated (bd (stack t)) (bdry V))
    (hC : ∀ v ∈ C, ∀ z, up v z ∉ V) :
    ∃ p ∈ bdry V, ∃ q, q ∉ bdry V ∧ bd (stack t) q ≠ 0 ∧ Over K p ∧ Over K q ∧ Close p q := by
  by_contra hcon
  obtain ⟨V', hV'⟩ := exists_pull h.bound V
  have hind : ∀ x, ind V' x = ind V (move θ x) := by
    intro x
    by_cases hx : move θ x ∈ V
    · rw [ind_of_mem hx, ind_of_mem ((hV' x).2 hx)]
    · rw [ind_of_notMem hx, ind_of_notMem fun h' ↦ hx ((hV' x).1 h')]
  have hiso : Isolated (bd (stack s)) (bdry V') := by
    intro a ha
    -- one unit square at a time
    have key : ∀ b ∈ near a, bd (stack s) a ≠ 0 ∧ (b ∉ bdry V' → bd (stack s) b = 0) := by
      intro b hb
      obtain ⟨x, i, j, hij, ha', hb'⟩ := mem_near.1 hb
      have hpa : ∀ y, Of a y → Around (Fin.tail x) (Fin.tail y) ∧ x 0 ≤ y 0 ∧ y 0 ≤ x 0 + 1 :=
        fun y hy ↦ ⟨fun k ↦ around_square hij ha' hy k.succ, around_square hij ha' hy 0⟩
      have hpb : ∀ y, Of b y → Around (Fin.tail x) (Fin.tail y) ∧ x 0 ≤ y 0 ∧ y 0 ≤ x 0 + 1 :=
        fun y hy ↦ ⟨fun k ↦ around_square hij hb' hy k.succ, around_square hij hb' hy 0⟩
      rcases h.around (Fin.tail x) with hc | ⟨hst, m, hm | ⟨hK, hm⟩⟩
      · -- over `C` there is nothing
        exfalso
        rcases mem_or_mem ha with h₁ | h₁
        · exact hC _ (hc _ (hpa a.1 (Or.inl rfl)).1) _ ((hV' a.1).1 h₁)
        · exact hC _ (hc _ (hpa (a.1 + (Pi.single a.2 1 : Site (D + 1))) (Or.inr rfl)).1) _
            ((hV' (a.1 + (Pi.single a.2 1 : Site (D + 1)))).1 h₁)
      · -- all sites are moved by `m`
        have hmove : ∀ y, Around (Fin.tail x) (Fin.tail y) →
            move θ y = y + (Pi.single 0 m : Site (D + 1)) := by
          intro y hy
          change up (Fin.tail y) (θ (Fin.tail y) (y 0)) = _
          rw [hm _ hy, ← up_vert, up_tail]
        have hbd : ∀ (ρ : Site (D + 1) → ZMod 2) (c : Bond (D + 1)),
            (∀ y, Of c y → Around (Fin.tail x) (Fin.tail y)) →
              bd (fun y ↦ ρ (move θ y)) c = bd ρ (lift m c) := by
          intro ρ c hc
          change ρ (move θ c.1) + ρ (move θ (c.1 + (Pi.single c.2 1 : Site (D + 1)))) =
            ρ (c.1 + (Pi.single 0 m : Site (D + 1))) +
              ρ (c.1 + (Pi.single 0 m : Site (D + 1)) + (Pi.single c.2 1 : Site (D + 1)))
          rw [hmove c.1 (hc c.1 (Or.inl rfl)),
            hmove (c.1 + (Pi.single c.2 1 : Site (D + 1))) (hc _ (Or.inr rfl)),
            add_right_comm c.1 (Pi.single c.2 1 : Site (D + 1))]
        have hs' : ∀ c : Bond (D + 1), (∀ y, Of c y → Around (Fin.tail x) (Fin.tail y)) →
            bd (stack s) c = bd (stack t) (lift m c) := by
          intro c hc
          rw [← hbd (stack t) c hc]
          exact bd_congr fun y hy ↦ hst _ (hc y hy) _
        have hv' : ∀ c : Bond (D + 1), (∀ y, Of c y → Around (Fin.tail x) (Fin.tail y)) →
            (c ∈ bdry V' ↔ lift m c ∈ bdry V) := by
          intro c hc
          rw [mem_bdry, mem_bdry, ← hbd (ind V) c hc,
            bd_congr (f := ind V') (g := fun y ↦ ind V (move θ y)) (b := c) fun y _ ↦ hind y]
        have ha₁ := (hv' a fun y hy ↦ (hpa y hy).1).1 ha
        refine ⟨?_, fun hbV ↦ ?_⟩
        · rw [hs' a fun y hy ↦ (hpa y hy).1]
          exact (hV _ ha₁).1
        · rw [hs' b fun y hy ↦ (hpb y hy).1]
          exact (hV _ ha₁).2 _ (lift_near m hb) fun h' ↦
            hbV ((hv' b fun y hy ↦ (hpb y hy).1).2 h')
      · -- if the claim fails on this square, the piece and the rest both change here
        have hfail : ∀ c : Bond (D + 1),
            (∀ y, Of c y → Around (Fin.tail x) (Fin.tail y) ∧ x 0 ≤ y 0 ∧ y 0 ≤ x 0 + 1) →
              bd (stack s) c + bd (ind V') c = 0 := by
          intro c hc
          by_contra hne'
          have e₁ : bd (ind V') a = bd (fun y ↦ ind V (move θ y)) a :=
            bd_congr fun y _ ↦ hind y
          have e₂ : bd (stack s) c + bd (ind V') c =
              bd (fun y ↦ spins (stack t) V (move θ y)) c := by
            rw [← bd_add]
            refine bd_congr fun y hy ↦ ?_
            have h₁ : stack s y = stack t (move θ y) := hst _ (hc y hy).1 _
            change stack s y + ind V' y = stack t (move θ y) + ind V (move θ y)
            rw [hind y, h₁]
          have ha₁ := mem_bdry.1 ha
          rw [e₁] at ha₁
          rw [e₂] at hne'
          obtain ⟨p, hp, hp₁, hp₂⟩ := exists_change (ρ := ind V) hm hpa ha₁
          obtain ⟨q, hq, hq₁, hq₂⟩ := exists_change (ρ := spins (stack t) V) hm hc hne'
          have hq' : q ∉ bdry V ∧ bd (stack t) q ≠ 0 := by
            rw [bd_spins] at hq
            by_cases hqV : q ∈ bdry V
            · exfalso
              refine hq ?_
              rw [ind_of_mem hqV, eq_one_of_ne_zero _ (hV q hqV).1]
              exact twice 1
            · rw [ind_of_notMem hqV, add_zero] at hq
              exact ⟨hqV, hq⟩
          refine hcon ⟨p, mem_bdry.2 hp, q, hq'.1, hq'.2,
            ⟨p.1, Or.inl rfl, hK _ (hp₁ p.1 (Or.inl rfl))⟩,
            ⟨q.1, Or.inl rfl, hK _ (hq₁ q.1 (Or.inl rfl))⟩, fun k ↦ ?_⟩
          refine Fin.cases ?_ (fun j ↦ ?_) k
          · rw [abs_le]
            constructor <;> linarith [hp₂.1, hp₂.2, hq₂.1, hq₂.2]
          · have h₁ : x j.succ ≤ p.1 j.succ ∧ p.1 j.succ ≤ x j.succ + 1 :=
              hp₁ p.1 (Or.inl rfl) j
            have h₂ : x j.succ ≤ q.1 j.succ ∧ q.1 j.succ ≤ x j.succ + 1 :=
              hq₁ q.1 (Or.inl rfl) j
            rw [abs_le]
            constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
        have ha₁ := eq_one_of_ne_zero _ (mem_bdry.1 ha)
        refine ⟨fun h₀ ↦ ?_, fun hbV ↦ ?_⟩
        · have h₁ := hfail a hpa
          rw [h₀, ha₁, zero_add] at h₁
          exact one_ne h₁
        · have h₁ := hfail b hpb
          have h₂ : bd (ind V') b = 0 := by
            by_contra h₃
            exact hbV (mem_bdry.2 h₃)
          rwa [h₂, add_zero] at h₁
    exact ⟨(key a (near_refl (by omega) a)).1, fun b hb hbV ↦ (key b hb).2 hbV⟩
  have hempty : V' = ∅ :=
    bdry_injective (by omega) ((hs _ hiso).trans bdry_empty.symm)
  have hnone : ∀ x, move θ x ∉ V := by
    intro x hx
    have h₁ := (hV' x).2 hx
    rw [hempty] at h₁
    exact absurd h₁ (Finset.notMem_empty _)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨v, w, e⟩ := exists_up y
  rw [e] at hy
  rcases h.onto v w with ⟨z, hz⟩ | ⟨h₁, z, hz⟩
  · refine hnone (up v z) ?_
    change up v (θ v z) ∈ V
    rw [hz]
    exact hy
  · refine hnone (up v z) ?_
    change up v (θ v z) ∈ V
    rw [hz]
    by_contra hn
    have h₂ : (up v w, (0 : Fin (D + 1))) ∈ bdry V := by
      refine mem_bdry.2 ?_
      change ind V (up v w) + ind V (up v w + (Pi.single 0 1 : Site (D + 1))) ≠ 0
      rw [up_vert, ind_of_mem hy, ind_of_notMem hn, add_zero]
      exact one_ne
    refine (hV _ h₂).1 ?_
    change stack t (up v w) + stack t (up v w + (Pi.single 0 1 : Site (D + 1))) = 0
    rw [up_vert]
    change t v w + t v (w + 1) = 0
    rw [h₁]
    exact twice _

/-- The same for a configuration `σ` and a set `V` of sites whose boundary consists of components
of `σ`: `spins σ V` is what is left without them.  Every other finite union `∂V₀` of components of
`σ` that has nothing over `C` comes close to the rest. -/
theorem exists_pair (hD : 1 ≤ D) {C K : Set (Site D)} {σ : Site (D + 1) → ZMod 2}
    {V V₀ : Finset (Site (D + 1))} (hV : Isolated (bd σ) (bdry V))
    (hmoved : ∃ s t θ, Moved C K s t θ ∧ NoBubble (bd (stack s)) ∧ spins σ V = stack t)
    (hV₀ : Isolated (bd σ) (bdry V₀)) (hne : (bdry V₀).Nonempty)
    (hdis : ∀ b ∈ bdry V₀, b ∉ bdry V) (hC : ∀ b ∈ bdry V₀, ¬ Over C b) :
    ∃ p ∈ bdry V₀, ∃ q, q ∉ bdry V₀ ∧ q ∉ bdry V ∧ bd σ q ≠ 0 ∧ Over K p ∧ Over K q ∧
      Close p q := by
  obtain ⟨s, t, θ, h, hs, ht⟩ := hmoved
  have hiso : Isolated (bd (stack t)) (bdry V₀) := by
    intro a ha
    rw [← ht]
    refine ⟨?_, fun b hb hb₀ ↦ ?_⟩
    · rw [bd_spins, ind_of_notMem (hdis a ha), add_zero]
      exact (hV₀ a ha).1
    · have h₁ := (hV₀ a ha).2 b hb hb₀
      rw [bd_spins, h₁, ind_of_notMem fun h' ↦ (hV b h').1 h₁, add_zero]
  have hne' : V₀.Nonempty := by
    obtain ⟨b, hb⟩ := hne
    rcases mem_or_mem hb with h' | h'
    · exact ⟨_, h'⟩
    · exact ⟨_, h'⟩
  obtain ⟨p, hp, q, hq, hq', hpK, hqK, hpq⟩ := exists_close hD h hs hne' hiso fun v hv z ↦
    notMem_of_no_hor (fun z' h' ↦ hC _ h' ⟨up v z', Or.inl rfl, hv⟩) z
  rw [← ht, bd_spins] at hq'
  have hqV : q ∉ bdry V := by
    intro h'
    refine hq' ?_
    rw [ind_of_mem h', eq_one_of_ne_zero _ (hV q h').1]
    exact twice 1
  rw [ind_of_notMem hqV, add_zero] at hq'
  exact ⟨p, hp, q, hq, hqV, hq', hpK, hqK, hpq⟩

end Pieces

/-! ## 4. Threading the classes of a partition on strings -/

section Strings

/-- Let a finite set be divided into classes.  Each class can be threaded on a string: each point
gets at most two neighbours in its class, so that a part of a class that is not everything has a
neighbour in the rest of the class. -/
theorem exists_string {P T : Type*} [Countable P] (B : Finset P) (κ : P → T) :
    ∃ st : P → Finset P, (∀ a, (st a).card ≤ 2) ∧ ∀ L ⊆ B, ∀ p ∈ L, ∀ q ∈ B, q ∉ L → κ q = κ p →
      ∃ a ∈ B, a ∉ L ∧ κ a = κ p ∧ ∃ b ∈ L, b ∈ st a := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat P
  have two : ∀ s t : Finset P, s.card ≤ 1 → t.card ≤ 1 → (s ∪ t).card ≤ 2 := by
    intro s t hs ht
    have h := Finset.card_union_le s t
    omega
  refine ⟨fun a ↦
    (B.filter fun b ↦ κ b = κ a ∧ e a < e b ∧
      ∀ r ∈ B, κ r = κ a → ¬ (e a < e r ∧ e r < e b)) ∪
    (B.filter fun b ↦ κ b = κ a ∧ e b < e a ∧
      ∀ r ∈ B, κ r = κ a → ¬ (e b < e r ∧ e r < e a)), fun a ↦ ?_, ?_⟩
  · refine two _ _ (Finset.card_le_one.2 ?_) (Finset.card_le_one.2 ?_)
    · intro b hb c hc
      have hb' := Finset.mem_filter.1 hb
      have hc' := Finset.mem_filter.1 hc
      rcases lt_trichotomy (e b) (e c) with h | h | h
      · exact (hc'.2.2.2 b hb'.1 hb'.2.1 ⟨hb'.2.2.1, h⟩).elim
      · exact he h
      · exact (hb'.2.2.2 c hc'.1 hc'.2.1 ⟨hc'.2.2.1, h⟩).elim
    · intro b hb c hc
      have hb' := Finset.mem_filter.1 hb
      have hc' := Finset.mem_filter.1 hc
      rcases lt_trichotomy (e b) (e c) with h | h | h
      · exact (hb'.2.2.2 c hc'.1 hc'.2.1 ⟨h, hc'.2.2.1⟩).elim
      · exact he h
      · exact (hc'.2.2.2 b hb'.1 hb'.2.1 ⟨h, hb'.2.2.1⟩).elim
  · intro L hL p hp q hq hqL hκ
    -- a pair of points of the class, one in `L` and one outside, as close together as possible
    obtain ⟨⟨b, a⟩, hba, hmin⟩ := Finset.exists_min_image
      ((L.filter fun r ↦ κ r = κ p) ×ˢ ((B \ L).filter fun r ↦ κ r = κ p))
      (fun r ↦ (e r.1 - e r.2) + (e r.2 - e r.1))
      ⟨(p, q), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp, rfl⟩,
        Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hq, hqL⟩, hκ⟩⟩⟩
    have hba' := Finset.mem_product.1 hba
    have hb : b ∈ L ∧ κ b = κ p := Finset.mem_filter.1 hba'.1
    have ha : a ∈ B \ L ∧ κ a = κ p := Finset.mem_filter.1 hba'.2
    have ha' := Finset.mem_sdiff.1 ha.1
    have hbet : ∀ r ∈ B, κ r = κ p →
        ¬ ((e a < e r ∧ e r < e b) ∨ (e b < e r ∧ e r < e a)) := by
      intro r hr hrκ hlt
      by_cases hrL : r ∈ L
      · have h : (e b - e a) + (e a - e b) ≤ (e r - e a) + (e a - e r) :=
          hmin (r, a) (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hrL, hrκ⟩, hba'.2⟩)
        omega
      · have h : (e b - e a) + (e a - e b) ≤ (e b - e r) + (e r - e b) :=
          hmin (b, r) (Finset.mem_product.2 ⟨hba'.1,
            Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hr, hrL⟩, hrκ⟩⟩)
        omega
    have hne : e a ≠ e b := fun h ↦ ha'.2 (by rw [he h]; exact hb.1)
    refine ⟨a, ha'.1, ha'.2, ha.2, b, hb.1, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨hL hb.1, hb.2.trans ha.2.symm, h, fun r hr hrκ hlt ↦ ?_⟩)
      exact hbet r hr (hrκ.trans ha.2) (Or.inl hlt)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨hL hb.1, hb.2.trans ha.2.symm, h, fun r hr hrκ hlt ↦ ?_⟩)
      exact hbet r hr (hrκ.trans ha.2) (Or.inr hlt)

end Strings

/-! ## 5. A configuration contains only few of the surfaces -/

section Count

/-- The plaquettes close to `p`. -/
def ball (p : Bond (D + 1)) : Finset (Bond (D + 1)) :=
  (Fintype.piFinset fun k ↦ Finset.Icc (p.1 k - 4) (p.1 k + 4)) ×ˢ Finset.univ

theorem mem_ball {p q : Bond (D + 1)} : q ∈ ball p ↔ Close p q := by
  unfold ball
  rw [Finset.mem_product, Fintype.mem_piFinset]
  constructor
  · intro h k
    have h' := Finset.mem_Icc.1 (h.1 k)
    rw [abs_le]
    constructor <;> linarith [h'.1, h'.2]
  · intro h
    refine ⟨fun k ↦ Finset.mem_Icc.2 ?_, Finset.mem_univ _⟩
    have h' := abs_le.1 (h k)
    constructor <;> linarith [h'.1, h'.2]

theorem card_ball (p : Bond (D + 1)) : (ball p).card = 9 ^ (D + 1) * (D + 1) := by
  unfold ball
  have h : ∀ k, (Finset.Icc (p.1 k - 4) (p.1 k + 4)).card = 9 := by
    intro k
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_congr rfl fun k _ ↦ h k,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The number of neighbours that a plaquette has in the exploration below. -/
def degree (D : ℕ) : ℕ :=
  9 ^ (D + 1) * (D + 1) + 2

/-- **A configuration contains only few of the surfaces.**  Let `𝒱` be a set of sets `V` of sites
such that `∂V` consists of components of `σ` and the surface that is left without them arises from
an interface as in `Moved`.  Suppose that these surfaces agree over `C`, and that each of them has
at most `N` plaquettes over `C ∪ K`.  Then `𝒱` has at most `c ^ N` elements, and `c` depends only on
the dimension. -/
theorem card_states_le (hD : 1 ≤ D) {C K : Set (Site D)} (σ : Site (D + 1) → ZMod 2)
    (𝒱 : Finset (Finset (Site (D + 1)))) (B : Finset (Bond (D + 1)))
    (hB : ∀ b, b ∈ B ↔ Over (C ∪ K) b ∧ bd σ b ≠ 0)
    (hiso : ∀ V ∈ 𝒱, Isolated (bd σ) (bdry V))
    (hmoved : ∀ V ∈ 𝒱, ∃ s t θ, Moved C K s t θ ∧ NoBubble (bd (stack s)) ∧ spins σ V = stack t)
    (hknown : ∀ V ∈ 𝒱, ∀ V' ∈ 𝒱, ∀ b, Over C b → b ∈ bdry V → b ∈ bdry V')
    {N : ℕ} (hN : ∀ V ∈ 𝒱, (B \ bdry V).card ≤ N) :
    (𝒱.card : ℝ) ≤ (2 ^ (degree D + 1)) ^ N := by
  classical
  have hd : 2 ≤ D + 1 := by omega
  have hOverK : ∀ b, Over K b → Over (C ∪ K) b := fun b ⟨y, hy, hy'⟩ ↦ ⟨y, hy, Or.inr hy'⟩
  -- the plaquettes over `C ∪ K` determine the surface
  have hsub : ∀ V₁ ∈ 𝒱, ∀ V₂ ∈ 𝒱, B \ bdry V₁ = B \ bdry V₂ → bdry V₁ ⊆ bdry V₂ := by
    intro V₁ h₁ V₂ h₂ he
    by_contra hns
    obtain ⟨a₀, ha₀, ha₀'⟩ := Finset.not_subset.1 hns
    have hA : Isolated (bd σ) (bdry V₁ \ bdry V₂) := by
      intro a ha
      have ha' := Finset.mem_sdiff.1 ha
      refine ⟨(hiso V₁ h₁ a ha'.1).1, fun b hb hbA ↦ ?_⟩
      by_contra hb₀
      have hb₁ : b ∈ bdry V₁ := by
        by_contra h
        exact hb₀ ((hiso V₁ h₁ a ha'.1).2 b hb h)
      have hb₂ : b ∈ bdry V₂ := by
        by_contra h
        exact hbA (Finset.mem_sdiff.2 ⟨hb₁, h⟩)
      exact (hiso V₁ h₁ a ha'.1).1 ((hiso V₂ h₂ b hb₂).2 a (near_symm a b hb) ha'.2)
    obtain ⟨V₀, hV₀⟩ := exists_filling hd (closed_isolated (closed_bd σ) hA)
    have hout : ∀ a ∈ bdry V₀, ¬ Over (C ∪ K) a := by
      intro a ha hover
      rw [hV₀] at ha
      have ha' := Finset.mem_sdiff.1 ha
      have h₃ : a ∈ B \ bdry V₂ :=
        Finset.mem_sdiff.2 ⟨(hB a).2 ⟨hover, (hiso V₁ h₁ a ha'.1).1⟩, ha'.2⟩
      rw [← he] at h₃
      exact (Finset.mem_sdiff.1 h₃).2 ha'.1
    obtain ⟨p, hp, _, _, _, _, hpK, _⟩ := exists_pair hD (V₀ := V₀) (hiso V₂ h₂) (hmoved V₂ h₂)
      (by rw [hV₀]; exact hA) (by rw [hV₀]; exact ⟨a₀, Finset.mem_sdiff.2 ⟨ha₀, ha₀'⟩⟩)
      (fun b hb ↦ by rw [hV₀] at hb; exact (Finset.mem_sdiff.1 hb).2)
      (fun b hb ⟨y, hy, hy'⟩ ↦ hout b hb ⟨y, hy, Or.inl hy'⟩)
    exact hout p hp (hOverK p hpK)
  have hinj : ∀ V₁ ∈ 𝒱, ∀ V₂ ∈ 𝒱, B \ bdry V₁ = B \ bdry V₂ → V₁ = V₂ := fun V₁ h₁ V₂ h₂ he ↦
    bdry_injective (by omega) ((hsub V₁ h₁ V₂ h₂ he).antisymm (hsub V₂ h₂ V₁ h₁ he.symm))
  -- plaquettes of the same kind belong to the same sets `∂V`
  obtain ⟨κ, hκ⟩ : ∃ κ : Bond (D + 1) → Finset (Finset (Site (D + 1))),
    ∀ b V, V ∈ κ b ↔ V ∈ 𝒱 ∧ b ∈ bdry V :=
      ⟨fun b ↦ 𝒱.filter fun V ↦ b ∈ bdry V, fun b V ↦ Finset.mem_filter⟩
  obtain ⟨st, hst, hstring⟩ := exists_string B κ
  obtain ⟨nb, hnb⟩ : ∃ nb : Bond (D + 1) → Finset (Bond (D + 1)), ∀ a, nb a = ball a ∪ st a :=
    ⟨fun a ↦ ball a ∪ st a, fun _ ↦ rfl⟩
  have hdeg : ∀ a, (nb a).card ≤ degree D := by
    intro a
    rw [hnb a]
    refine (Finset.card_union_le _ _).trans ?_
    unfold degree
    rw [card_ball]
    exact Nat.add_le_add_left (hst a) _
  obtain ⟨U, hU⟩ : ∃ U : Finset (Bond (D + 1)), ∀ b, b ∈ U ↔ b ∈ B ∧ ∀ V ∈ 𝒱, b ∉ bdry V :=
    ⟨B.filter fun b ↦ ∀ V ∈ 𝒱, b ∉ bdry V, fun b ↦ Finset.mem_filter⟩
  -- each surface can be explored from the plaquettes that are common to all of them
  have hreach : ∀ V ∈ 𝒱, Reached nb U (B \ bdry V) := by
    intro V hV L hL hLne
    by_contra hcon
    rw [not_or] at hcon
    have hLU : ∀ b ∈ L, b ∉ U := fun b hb hb' ↦ hcon.1 ⟨b, hb, hb'⟩
    have hLnb : ∀ a ∈ B, a ∉ bdry V → a ∉ L → ∀ b ∈ L, b ∉ nb a := fun a ha haV haL b hb hab ↦
      hcon.2 ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨ha, haV⟩, haL⟩, b, hb, hab⟩
    have hLB : L ⊆ B := fun b hb ↦ (Finset.mem_sdiff.1 (hL hb)).1
    have hLV : ∀ b ∈ L, b ∉ bdry V := fun b hb ↦ (Finset.mem_sdiff.1 (hL hb)).2
    have hsame : ∀ a b, κ a = κ b → b ∉ bdry V → a ∉ bdry V := by
      intro a b hab hb ha
      have h₁ := (hκ a V).2 ⟨hV, ha⟩
      rw [hab] at h₁
      exact hb ((hκ b V).1 h₁).2
    -- `L` is a union of classes
    have hclass : ∀ p ∈ L, ∀ q ∈ B, κ q = κ p → q ∈ L := by
      intro p hp q hq hqp
      by_contra hqL
      obtain ⟨a, ha, haL, hap, b, hb, hab⟩ := hstring L hLB p hp q hq hqL hqp
      refine hLnb a ha (hsame a p hap (hLV p hp)) haL b hb ?_
      rw [hnb a]
      exact Finset.mem_union_right _ hab
    obtain ⟨A, hA⟩ : ∃ A : Finset (Bond (D + 1)), ∀ b, b ∈ A ↔
        (∃ V' ∈ 𝒱, b ∈ bdry V') ∧ ∃ p ∈ L, κ b = κ p := by
      refine ⟨(𝒱.biUnion bdry).filter fun b ↦ ∃ p ∈ L, κ b = κ p, fun b ↦ ?_⟩
      rw [Finset.mem_filter, Finset.mem_biUnion]
    have hLA : ∀ b ∈ L, b ∈ A := by
      intro b hb
      refine (hA b).2 ⟨?_, b, hb, rfl⟩
      by_contra h
      exact hLU b hb ((hU b).2 ⟨hLB hb, fun V' hV' hb' ↦ h ⟨V', hV', hb'⟩⟩)
    have hAσ : ∀ a ∈ A, bd σ a ≠ 0 := by
      intro a ha
      obtain ⟨⟨V', hV', haV'⟩, _⟩ := (hA a).1 ha
      exact (hiso V' hV' a haV').1
    have hAL : ∀ a ∈ A, a ∈ B → a ∈ L := by
      intro a ha haB
      obtain ⟨_, p, hp, hap⟩ := (hA a).1 ha
      exact hclass p hp a haB hap
    have hAiso : Isolated (bd σ) A := by
      intro a ha
      refine ⟨hAσ a ha, fun b hb hbA ↦ ?_⟩
      by_contra hb₀
      obtain ⟨⟨V', hV', haV'⟩, p, hp, hap⟩ := (hA a).1 ha
      have h₁ : ∀ W ∈ 𝒱, a ∈ bdry W → b ∈ bdry W := by
        intro W hW haW
        by_contra hbW
        exact hb₀ ((hiso W hW a haW).2 b hb hbW)
      have h₂ : ∀ W ∈ 𝒱, b ∈ bdry W → a ∈ bdry W := by
        intro W hW hbW
        by_contra haW
        exact hAσ a ha ((hiso W hW b hbW).2 a (near_symm a b hb) haW)
      have h₃ : κ b = κ a := by
        refine Finset.ext fun W ↦ ?_
        rw [hκ, hκ]
        exact ⟨fun h ↦ ⟨h.1, h₂ W h.1 h.2⟩, fun h ↦ ⟨h.1, h₁ W h.1 h.2⟩⟩
      exact hbA ((hA b).2 ⟨⟨V', hV', h₁ V' hV' haV'⟩, p, hp, h₃.trans hap⟩)
    have hAV : ∀ a ∈ A, a ∉ bdry V := by
      intro a ha
      obtain ⟨_, p, hp, hap⟩ := (hA a).1 ha
      exact hsame a p hap (hLV p hp)
    obtain ⟨V₀, hV₀⟩ := exists_filling hd (closed_isolated (closed_bd σ) hAiso)
    obtain ⟨p, hp, q, hq, hqV, hqσ, hpK, hqK, hpq⟩ := exists_pair hD (V₀ := V₀) (hiso V hV)
      (hmoved V hV) (by rw [hV₀]; exact hAiso)
      (by rw [hV₀]; exact ⟨hLne.choose, hLA _ hLne.choose_spec⟩)
      (fun b hb ↦ by rw [hV₀] at hb; exact hAV b hb)
      (fun b hb hover ↦ by
        rw [hV₀] at hb
        obtain ⟨⟨V', hV', hbV'⟩, _⟩ := (hA b).1 hb
        exact hAV b hb (hknown V' hV' V hV b hover hbV'))
    rw [hV₀] at hp hq
    have hpL : p ∈ L := hAL p hp ((hB p).2 ⟨hOverK p hpK, hAσ p hp⟩)
    have hqL : q ∉ L := fun h ↦ hq (hLA q h)
    refine hLnb q ((hB q).2 ⟨hOverK q hqK, hqσ⟩) hqV hqL p hpL ?_
    rw [hnb q]
    exact Finset.mem_union_left _ (mem_ball.2 hpq.symm)
  -- counting
  rcases 𝒱.eq_empty_or_nonempty with he | ⟨V₁, hV₁⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((2 : ℝ) ^ degree D)⁻¹ := ⟨_, rfl⟩
  have hpos : (0 : ℝ) < 2 ^ degree D := by positivity
  have hx0 : 0 < x := by
    rw [hx]
    exact inv_pos.2 hpos
  have hx1 : x ≤ 1 := by
    rw [hx]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hxy : x * (1 + 1) ^ degree D ≤ 1 :=
    le_of_eq (by rw [hx, one_add_one_eq_two, inv_mul_cancel₀ hpos.ne'])
  have h₁ := sum_reached_le (nb := nb) hx0.le zero_le_one hxy hdeg B U
  have h₂ : ∑ A ∈ 𝒱.image (fun V ↦ B \ bdry V), x ^ A.card = ∑ V ∈ 𝒱, x ^ (B \ bdry V).card :=
    Finset.sum_image fun V hV V' hV' he ↦ hinj V hV V' hV' he
  have h₃ : ∑ A ∈ 𝒱.image (fun V ↦ B \ bdry V), x ^ A.card ≤
      ∑ A ∈ B.powerset.filter (Reached nb U), x ^ A.card := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_)
      fun A _ _ ↦ pow_nonneg hx0.le A.card
    obtain ⟨V, hV, e⟩ := Finset.mem_image.1 hA
    rw [← e]
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset, hreach V hV⟩
  have h₄ : (𝒱.card : ℝ) * x ^ N ≤ ∑ V ∈ 𝒱, x ^ (B \ bdry V).card := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun V hV ↦ pow_le_pow_of_le_one hx0.le hx1 (hN V hV)
  have h₅ : U.card ≤ N := by
    refine (Finset.card_le_card fun b hb ↦ ?_).trans (hN V₁ hV₁)
    have hb' := (hU b).1 hb
    exact Finset.mem_sdiff.2 ⟨hb'.1, hb'.2 V₁ hV₁⟩
  have h₆ : (𝒱.card : ℝ) * x ^ N ≤ 2 ^ N := by
    refine h₄.trans (h₂.symm.le.trans (h₃.trans (h₁.trans ?_)))
    rw [one_add_one_eq_two]
    exact pow_le_pow_right₀ one_le_two h₅
  have h₇ : x ^ N * (2 ^ degree D) ^ N = 1 := by
    rw [← mul_pow, hx, inv_mul_cancel₀ hpos.ne', one_pow]
  calc (𝒱.card : ℝ) = 𝒱.card * x ^ N * (2 ^ degree D) ^ N := by rw [mul_assoc, h₇, mul_one]
    _ ≤ 2 ^ N * (2 ^ degree D) ^ N := mul_le_mul_of_nonneg_right h₆ (by positivity)
    _ = (2 ^ (degree D + 1)) ^ N := by rw [← mul_pow, pow_succ, mul_comm (2 : ℝ)]

end Count

/-! ## 6. The surfaces in the middle of a sweep -/

section State

/-- The column `v` of `a` stands at the height `h v`, and the column `x₀` has already come down by
one at the heights below `z₀`. -/
def state (a : Site D → ℤ → ZMod 2) (h : Site D → ℤ) (x₀ : Site D) (z₀ : ℤ) (v : Site D) (y : ℤ) :
    ZMod 2 :=
  if v = x₀ ∧ y < z₀ then a v (y + 1 - h v) else a v (y - h v)

/-- One step of the sweep changes at most the site `(x₀, z₀)`. -/
theorem state_succ (a : Site D → ℤ → ZMod 2) (h : Site D → ℤ) (x₀ : Site D) (z₀ : ℤ) {v : Site D}
    {y : ℤ} (hne : ¬ (v = x₀ ∧ y = z₀)) : state a h x₀ (z₀ + 1) v y = state a h x₀ z₀ v y := by
  unfold state
  refine if_congr ⟨fun h' ↦ ⟨h'.1, ?_⟩, fun h' ↦ ⟨h'.1, ?_⟩⟩ rfl rfl
  · have h₁ : y ≠ z₀ := fun e ↦ hne ⟨h'.1, e⟩
    have h₂ := h'.2
    omega
  · have h₂ := h'.2
    omega

/-- **The surfaces in the middle of a sweep arise from the interface by moving the sites inside
their columns.**  Around each vertex either all cells belong to `C`, or none belongs to `X` and the
height `g` of the group is constant.  Outside `X` the interface `s` consists of the columns of `a`
at the heights `g`.  The set `R` is swept in the order of the coordinate `c`: the columns in `R'`
have come down by one from the heights `γ`, the column `x₀` is on its way, and the others wait.
Then `K` can be the set of the cells next to the slice of `R` that contains `x₀`. -/
theorem moved_state {C X R R' : Set (Site D)} {s a : Site D → ℤ → ZMod 2} {g γ h : Site D → ℤ}
    {x₀ : Site D} (z₀ : ℤ) (c : Fin D)
    (hg : ∀ u, (∀ v, Around u v → v ∈ C) ∨ (∀ v, Around u v → v ∉ X) ∧
      ∀ v w, Around u v → Around u w → g v = g w)
    (hs : ∀ v, v ∉ X → ∀ z, s v z = a v (z - g v))
    (hγ : ∀ v w, g v = g w → γ v = γ w ∧ (v ∈ R ↔ w ∈ R))
    (hbound : ∃ M : ℤ, ∀ v, |γ v - g v| ≤ M)
    (hdone : ∀ v ∈ R', v ∈ R ∧ v c ≤ x₀ c ∧ h v = γ v - 1)
    (hwait : ∀ v, v ∉ R' → h v = γ v ∧ (v ∈ R → x₀ c ≤ v c)) (hx₀ : x₀ ∈ R) (hx₀' : x₀ ∉ R') :
    Moved C {v | ∃ w ∈ R, w c = x₀ c ∧ ∀ j, |v j - w j| ≤ 1} s (state a h x₀ z₀)
      fun v z ↦ if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v := by
  have hh : ∀ v, h v = γ v ∨ h v = γ v - 1 := by
    intro v
    by_cases hv : v ∈ R'
    · exact Or.inr (hdone v hv).2.2
    · exact Or.inl (hwait v hv).1
  refine ⟨?_, fun v y ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hbound
    refine ⟨M + 2, fun v z ↦ ?_⟩
    have h₁ := abs_le.1 (hM v)
    have h₂ := hh v
    change |(if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) - z| ≤ M + 2
    rw [abs_le]
    split_ifs
    · constructor <;> omega
    · constructor <;> omega
  · change (∃ z, (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) = y) ∨
      state a h x₀ z₀ v y = state a h x₀ z₀ v (y + 1) ∧
        ∃ z, (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) = y + 1
    by_cases h₁ : v = x₀ ∧ y < z₀
    · by_cases h₂ : y + 1 < z₀
      · refine Or.inl ⟨y + 1 + g v - h v, ?_⟩
        have h₃ : v = x₀ ∧ y + 1 + g v - h v - g v + h v < z₀ := ⟨h₁.1, by omega⟩
        rw [if_pos h₃]
        omega
      · refine Or.inr ⟨?_, y + 1 + g v - h v, ?_⟩
        · have h₃ : ¬ (v = x₀ ∧ y + 1 < z₀) := fun h' ↦ h₂ h'.2
          unfold state
          rw [if_pos h₁, if_neg h₃]
        · have h₃ : ¬ (v = x₀ ∧ y + 1 + g v - h v - g v + h v < z₀) := by
            intro h'
            have h₄ := h'.2
            omega
          rw [if_neg h₃]
          omega
    · refine Or.inl ⟨y + g v - h v, ?_⟩
      have h₃ : ¬ (v = x₀ ∧ y + g v - h v - g v + h v < z₀) := by
        intro h'
        have h₄ := h'.2
        exact h₁ ⟨h'.1, by omega⟩
      rw [if_neg h₃]
      omega
  · rcases hg u with hC | ⟨hX, hconst⟩
    · exact Or.inl hC
    refine Or.inr ⟨fun v hv z ↦ ?_, ?_⟩
    · -- the same spin
      rw [hs v (hX v hv) z]
      change a v (z - g v) = state a h x₀ z₀ v
        (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v)
      by_cases h₁ : v = x₀ ∧ z - g v + h v < z₀
      · have h₀ := h₁.2
        have h₂ : v = x₀ ∧ z - g v + h v - 1 < z₀ := ⟨h₁.1, by omega⟩
        have e : z - g v + h v - 1 + 1 - h v = z - g v := by ring
        rw [if_pos h₁]
        unfold state
        rw [if_pos h₂, e]
      · have e : z - g v + h v - h v = z - g v := by ring
        rw [if_neg h₁]
        unfold state
        rw [if_neg h₁, e]
    · by_cases hslice : ∃ w, Around u w ∧ w ∈ R ∧ w c = x₀ c
      · -- next to the slice
        obtain ⟨w, hw, hwR, hwc⟩ := hslice
        refine ⟨γ w - g w, Or.inr ⟨fun v hv ↦ ⟨w, hwR, hwc, fun j ↦ ?_⟩, fun v hv z ↦ ?_⟩⟩
        · have h₁ := hv j
          have h₂ := hw j
          rw [abs_le]
          constructor <;> omega
        · have h₁ := hconst v w hv hw
          have h₂ := (hγ v w h₁).1
          change z + (γ w - g w) - 1 ≤
              (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) ∧
            (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) ≤
              z + (γ w - g w) + 1
          by_cases h₃ : v = x₀ ∧ z - g v + h v < z₀
          · have h₄ : v ∉ R' := by
              rw [h₃.1]
              exact hx₀'
            have h₅ := (hwait v h₄).1
            rw [if_pos h₃]
            constructor <;> omega
          · have h₅ := hh v
            rw [if_neg h₃]
            constructor <;> omega
      · -- away from the slice all columns around the vertex have come down, or none has
        have hself : Around u u := fun j ↦ ⟨le_rfl, by omega⟩
        have hall : ∀ v, Around u v → h v = h u := by
          intro v hv
          have h₁ := hγ v u (hconst v u hv hself)
          have hcv := hv c
          by_cases hvR : v ∈ R'
          · by_cases huR : u ∈ R'
            · rw [(hdone v hvR).2.2, (hdone u huR).2.2, h₁.1]
            · exfalso
              have h₂ := hdone v hvR
              have h₃ := (hwait u huR).2 (h₁.2.1 h₂.1)
              have h₄ := h₂.2.1
              exact hslice ⟨v, hv, h₂.1, by omega⟩
          · by_cases huR : u ∈ R'
            · exfalso
              have h₂ := hdone u huR
              have h₃ := (hwait v hvR).2 (h₁.2.2 h₂.1)
              have h₅ := h₂.2.1
              by_cases h₄ : u c = x₀ c
              · exact hslice ⟨u, hself, h₂.1, h₄⟩
              · exact hslice ⟨v, hv, h₁.2.2 h₂.1, by omega⟩
            · rw [(hwait v hvR).1, (hwait u huR).1, h₁.1]
        refine ⟨h u - g u, Or.inl fun v hv z ↦ ?_⟩
        have h₁ : ¬ (v = x₀ ∧ z - g v + h v < z₀) := by
          intro h'
          refine hslice ⟨v, hv, ?_, ?_⟩
          · rw [h'.1]
            exact hx₀
          · rw [h'.1]
        change (if v = x₀ ∧ z - g v + h v < z₀ then z - g v + h v - 1 else z - g v + h v) =
          z + (h u - g u)
        rw [if_neg h₁, hall v hv, hconst v u hv hself]
        ring

end State

end ColdIsing.Pieces
