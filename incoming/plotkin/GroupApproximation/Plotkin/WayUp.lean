import GroupApproximation.Plotkin.LocalRec
import GroupApproximation.Plotkin.Subnormal
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The way back up the tree

This is Section 4 of `research/product-closed-radical-class-without-free-groups-proof.md`,
without trees and without ultraproducts.

A *level* is a family of groups `G x`, a subnormal subgroup `H` of their full product and a loud
map `f` from `H` into a fixed free group. Suppose that there are infinitely many levels, one
below the other, and that a function on a level can be carried up to the level above, in such a
way that the value at `x` depends only on places of smaller rank. Then one can solve, by
recursion along the rank, every list of equations `q k = b k * [q (k + 1), c k 0, ..., c k (d k - 1)]`
in the free group. But Lemma 2 (`Unsolvable`) says that some list has no solution.

* `no_descent`: the contradiction.
* `iInter_mem_of_level`: with all levels equal, it says that the ultrafilter of a level is closed
  under countable intersections. This is Case 1 in Section 3.
-/

namespace GroupApproximation.Plotkin

/-- The statement of Lemma 2. For all subgroups `Q 0 ≥ Q 1 ≥ ...` that are not abelian there is an
infinite list of equations, with coefficients in these subgroups, that has no solution with
`q k` in `Q k`. -/
def Unsolvable (F : Type*) [Group F] : Prop :=
  ∀ (Q : ℕ → Subgroup F) (d : ℕ → ℕ), Antitone Q →
    (∀ k, ∃ x ∈ Q k, ∃ y ∈ Q k, x * y ≠ y * x) → (∀ k, 1 ≤ d k) →
    ∃ (b : ℕ → F) (c : ℕ → ℕ → F), (∀ k, b k ∈ Q k) ∧ (∀ k l, c k l ∈ Q k) ∧
      ∀ q : ℕ → F, (∀ k, q k ∈ Q k) → ¬ ∀ k, q k = b k * iterComm (q (k + 1)) (c k) (d k)

variable {F : Type*} [Group F]

/-- **The way up.** Infinitely many levels, one below the other, contradict Lemma 2. -/
theorem no_descent (hF : Unsolvable F) {O : Type*} [Preorder O] [WellFoundedLT O]
    {X : ℕ → Type*} {G : ∀ k, X k → Type*} [∀ k x, Group (G k x)] (ρ : ∀ k, X k → O)
    (H : ∀ k, Subgroup (∀ x, G k x)) (d : ℕ → ℕ) (hd : ∀ k, 1 ≤ d k)
    (hH : ∀ k, Subnormal (d k) (H k)) (f : ∀ k, H k →* F) (hf : ∀ k, Loud (f k))
    (hrange : ∀ k, (f (k + 1)).range ≤ (f k).range)
    (up : ∀ k, (∀ x', G (k + 1) x') → ∀ x, G k x)
    (hloc : ∀ k y y' x, (∀ x', ρ (k + 1) x' < ρ k x → y x' = y' x') → up k y x = up k y' x)
    (hup : ∀ k (y : H (k + 1)) (c : ℕ → H k),
      f k ⟨iterComm (up k y) (fun l => (c l : ∀ x, G k x)) (d k),
        (hH k).iterComm_mem _ fun l _ => (c l).2⟩ =
      iterComm (f (k + 1) y) (fun l => f k (c l)) (d k)) : False := by
  have hnc : ∀ k, ∃ x ∈ (f k).range, ∃ y ∈ (f k).range, x * y ≠ y * x := by
    intro k
    obtain ⟨x, y, hxy⟩ := hf k
    exact ⟨f k x, ⟨x, rfl⟩, f k y, ⟨y, rfl⟩, hxy⟩
  obtain ⟨b, c, hb, hc, hno⟩ :=
    hF (fun k => (f k).range) d (antitone_nat_of_succ_le hrange) hnc hd
  have hb' : ∀ k, ∃ z : H k, f k z = b k := fun k => MonoidHom.mem_range.mp (hb k)
  have hc' : ∀ k l, ∃ z : H k, f k z = c k l := fun k l => MonoidHom.mem_range.mp (hc k l)
  choose B hB using hb'
  choose C hC using hc'
  -- all levels at once: the elements `y k`, by recursion along the rank
  let Φ : (∀ s : (k : ℕ) × X k, G s.1 s.2) → ∀ s : (k : ℕ) × X k, G s.1 s.2 := fun y s =>
    (B s.1 : ∀ x, G s.1 x) s.2 *
      iterComm (up s.1 (fun x' => y ⟨s.1 + 1, x'⟩) s.2)
        (fun l => (C s.1 l : ∀ x, G s.1 x) s.2) (d s.1)
  have hΦ : ∀ y y' s, (∀ t : (k : ℕ) × X k, ρ t.1 t.2 < ρ s.1 s.2 → y t = y' t) →
      Φ y s = Φ y' s := by
    intro y y' s h
    have h1 : up s.1 (fun x' => y ⟨s.1 + 1, x'⟩) s.2 = up s.1 (fun x' => y' ⟨s.1 + 1, x'⟩) s.2 :=
      hloc s.1 _ _ s.2 fun x' hx' => h ⟨s.1 + 1, x'⟩ hx'
    exact congrArg (fun z => (B s.1 : ∀ x, G s.1 x) s.2 *
      iterComm z (fun l => (C s.1 l : ∀ x, G s.1 x) s.2) (d s.1)) h1
  obtain ⟨y, hy⟩ := exists_eq_of_local (T := fun s : (k : ℕ) × X k => G s.1 s.2)
    (fun s => ρ s.1 s.2) (fun _ => 1) Φ hΦ
  let Y : ∀ k, ∀ x, G k x := fun k x => y ⟨k, x⟩
  let I : ∀ k, ∀ x, G k x := fun k =>
    iterComm (up k (Y (k + 1))) (fun l => (C k l : ∀ x, G k x)) (d k)
  have hY : ∀ k, Y k = (B k : ∀ x, G k x) * I k := by
    intro k
    funext x
    have h1 : Y k x = (B k : ∀ x, G k x) x *
        iterComm (up k (Y (k + 1)) x) (fun l => (C k l : ∀ x, G k x) x) (d k) := hy ⟨k, x⟩
    have h2 : I k x =
        iterComm (up k (Y (k + 1)) x) (fun l => (C k l : ∀ x, G k x) x) (d k) :=
      map_iterComm (Pi.evalMonoidHom (G k) x) (up k (Y (k + 1)))
        (fun l => (C k l : ∀ x, G k x)) (d k)
    rw [Pi.mul_apply, h2]
    exact h1
  -- by fact (2) they lie in the subgroups `H k`, whatever was carried up
  have hI : ∀ k, I k ∈ H k := fun k => (hH k).iterComm_mem _ fun l _ => (C k l).2
  have hYH : ∀ k, Y k ∈ H k := by
    intro k
    rw [hY k]
    exact (H k).mul_mem (B k).2 (hI k)
  -- so their images solve the list of equations
  refine hno (fun k => f k ⟨Y k, hYH k⟩) (fun k => ⟨_, rfl⟩) fun k => ?_
  have h1 : (⟨Y k, hYH k⟩ : H k) = B k * ⟨I k, hI k⟩ := Subtype.ext (hY k)
  have h2 : f k ⟨I k, hI k⟩ =
      iterComm (f (k + 1) ⟨Y (k + 1), hYH (k + 1)⟩) (fun l => f k (C k l)) (d k) :=
    hup k ⟨Y (k + 1), hYH (k + 1)⟩ (C k)
  have h3 : (fun l => f k (C k l)) = c k := funext (hC k)
  have h4 : f k ⟨Y k, hYH k⟩ = b k * f k ⟨I k, hI k⟩ := by
    rw [h1, map_mul, hB k]
  rw [h3] at h2
  exact h4.trans (congrArg (fun z => b k * z) h2)

/-- The condition `hup` of `no_descent` holds if the function that was carried up lies in `H` and
has the right image. -/
theorem iterComm_image {M : Type*} [Group M] {d : ℕ} {H : Subgroup M} (hH : Subnormal d H)
    (f : H →* F) {g : M} (hg : g ∈ H) {a : F} (ha : f ⟨g, hg⟩ = a) (c : ℕ → H) :
    f ⟨iterComm g (fun l => (c l : M)) d, hH.iterComm_mem _ fun l _ => (c l).2⟩ =
      iterComm a (fun l => f (c l)) d := by
  have h1 : (⟨iterComm g (fun l => (c l : M)) d,
      hH.iterComm_mem _ fun l _ => (c l).2⟩ : H) = iterComm ⟨g, hg⟩ c d :=
    Subtype.ext (map_iterComm H.subtype ⟨g, hg⟩ c d).symm
  rw [h1, map_iterComm, ha]

/-- If `f` is trivial on the functions in `H` that are 1 almost everywhere, then two functions in
`H` that agree almost everywhere have the same image. -/
theorem image_eq_of_eventually {X : Type*} {G : X → Type*} [∀ x, Group (G x)] {W : Filter X}
    {H : Subgroup (∀ x, G x)} {f : H →* F}
    (hnull : ∀ g : H, (∀ᶠ x in W, (g : ∀ x, G x) x = 1) → f g = 1) {u v : H}
    (h : ∀ᶠ x in W, (u : ∀ x, G x) x = (v : ∀ x, G x) x) : f u = f v := by
  have h1 : f (u * v⁻¹) = 1 := by
    refine hnull _ (h.mono fun x hx => ?_)
    change (u : ∀ x, G x) x * ((v : ∀ x, G x) x)⁻¹ = 1
    rw [hx, mul_inv_cancel]
  rw [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

/-- **Case 1.** Let `W` be an ultrafilter, and let `f` be a loud map from a subnormal subgroup `H`
of a full product into a free group that is trivial on all functions in `H` that are 1 almost
everywhere. Then `W` is closed under countable intersections. -/
theorem iInter_mem_of_level (hF : Unsolvable F) {X : Type*} {G : X → Type*}
    [∀ x, Group (G x)] {W : Ultrafilter X} {d : ℕ} {H : Subgroup (∀ x, G x)}
    (hH : Subnormal d H) {f : H →* F} (hf : Loud f)
    (hnull : ∀ g : H, (∀ᶠ x in (W : Filter X), (g : ∀ x, G x) x = 1) → f g = 1)
    (A : ℕ → Set X) (hA : ∀ n, A n ∈ W) : ⋂ n, A n ∈ W := by
  classical
  by_contra hno
  have hcompl : (⋂ n, A n)ᶜ ∈ W := Ultrafilter.compl_mem_iff_notMem.mpr hno
  -- `m x` is the first `n` such that `x` is not in `A n`
  let m : X → ℕ := fun x => if h : ∃ n, x ∉ A n then Nat.find h else 0
  have hm : ∀ k, ∀ᶠ x in (W : Filter X), k < m x := by
    intro k
    have h1 : ∀ᶠ x in (W : Filter X), ∀ i ∈ Set.Iic k, x ∈ A i :=
      (Filter.eventually_all_finite (Set.finite_Iic k)).mpr fun i _ => hA i
    have h2 : ∀ᶠ x in (W : Filter X), x ∈ (⋂ n, A n)ᶜ := hcompl
    filter_upwards [h1, h2] with x hx1 hx2
    have hex : ∃ n, x ∉ A n := by
      by_contra h
      exact hx2 (Set.mem_iInter.mpr fun n => Classical.byContradiction fun hn => h ⟨n, hn⟩)
    have hmx : m x = Nat.find hex := dif_pos hex
    rw [hmx, Nat.lt_find_iff]
    exact fun i hi hni => hni (hx1 i hi)
  -- all levels are equal, and a function is cut off at step `k` where `m x ≤ k`
  let up : ℕ → (∀ x, G x) → ∀ x, G x := fun k y x => if k < m x then y x else 1
  have hH' : Subnormal (d + 1) H := hH.mono (Nat.le_succ d)
  refine no_descent hF (X := fun _ => X) (G := fun _ => G) (fun k x => m x - k) (fun _ => H)
    (fun _ => d + 1) (fun _ => Nat.le_add_left 1 d) (fun _ => hH') (fun _ => f) (fun _ => hf)
    (fun _ => le_rfl) up ?_ ?_
  · intro k (y : ∀ x, G x) (y' : ∀ x, G x) (x : X) h
    by_cases hk : k < m x
    · have hlt : m x - (k + 1) < m x - k := by omega
      have h1 : y x = y' x := h x hlt
      change (if k < m x then y x else 1) = if k < m x then y' x else 1
      rw [h1]
    · exact (if_neg hk).trans (if_neg hk).symm
  · intro k (y : H) (c : ℕ → H)
    refine Eq.trans ?_ (iterComm_image hH' f y.2 rfl c)
    refine image_eq_of_eventually hnull ((hm k).mono fun x hx => ?_)
    have h1 : up k y x = (y : ∀ x, G x) x := if_pos hx
    have h2 : ∀ g : ∀ x, G x, iterComm g (fun l => (c l : ∀ x, G x)) (d + 1) x =
        iterComm (g x) (fun l => (c l : ∀ x, G x) x) (d + 1) := fun g =>
      map_iterComm (Pi.evalMonoidHom G x) g (fun l => (c l : ∀ x, G x)) (d + 1)
    change iterComm (up k y) (fun l => (c l : ∀ x, G x)) (d + 1) x =
      iterComm (y : ∀ x, G x) (fun l => (c l : ∀ x, G x)) (d + 1) x
    rw [h2, h2, h1]

end GroupApproximation.Plotkin
