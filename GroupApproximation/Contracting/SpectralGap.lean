import GroupApproximation.Contracting.CalmCopies
import GroupApproximation.Kazhdan.HaagerupKazhdanFinite
import GroupApproximation.Kazhdan.KazhdanComplex
import GroupApproximation.Analysis.PropertyTNonamenable
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Order.Filter.Cofinite

/-!
# Groups with many commuting copies of themselves

Let `G` be a group that is not abelian, and let the elements `s i`, `i ∈ I`, generate `G`, where `I` is
finite and every `s i` has finite order.  Let `Y` be a finite set, and suppose that `G` acts on `Y` places at
once: there is a homomorphism `Φ : (Y → G) →* G`, and `Φ` is injective on every single factor.  So `G`
contains `|Y|` commuting copies of itself.  The element `Φ (fun _ => g)` runs `g` at all places.

Suppose that this is cheap: every `Φ (fun _ => s i)` is a product of at most `c` generators and inverses of
generators, and `1 ≤ c` and `c ^ 2 < |Y|`.  These hypotheses are the structure `SelfCopies`.  A group `G` of
automorphisms of a tree has such a `Φ` if it contains, for all `g ∈ G` and `y ∈ Y`, the element `g_y` that acts
as `g` behind the letter `y` and does nothing elsewhere.

* `SelfCopies.exists_infinite_point`: there is a number `K` such that in every action of `G` by affine isometries on
  a real Hilbert space, every point is moved by infinitely many elements of `G` by at most `K` times
  what the generators do to it.  Nothing is assumed about the action.
* `SelfCopies.not_hasHaagerupProperty`: `G` does not have the Haagerup property.
* `SelfCopies.not_isAmenable`: `G` is not amenable.
* `SelfCopies.spectral_gap`: there is a `d > 0` such that in every unitary representation of `G` with
  coefficients tending to `0`, every vector `v` is moved by some generator by at least `d |v|`.  Coefficients
  tending to `0` means: for all vectors `x` and `y` the numbers `⟨g x, y⟩` tend to `0` as `g` leaves every
  finite set.

Suppose that a finitely generated group, not abelian and with finite abelianization, has a proper action by affine
isometries on a Hilbert space.  Then at least one of its generators needs `|Y| ^ (1 / 2)` letters or more to be run
in `|Y|` copies.  This is part 2 of the page `proper-actions-make-every-copying-expensive` of this repository, and it
excludes the Haagerup property in the same way.  Here one number `K` is good for all actions, proper or not.

The proof of the first statement.  `calm_copy` needs `16 |I| c ^ 2` places, and `Y` may have fewer.  So we apply it
to copies inside copies: `l + 1` levels give `|Y| ^ (l + 1)` places for `c ^ (l + 1)` letters, and this is enough
for large `l`, since `c ^ 2 < |Y|` (`exists_iterate`).  So the generators of some copy of `G` move some point, not
far from `0`, by at most half as much as the generators of `G` move `0`.
Repeat this inside this copy, and so on.  The `k`-th copy of the generators moves a
point at a bounded distance by at most `2 ^ (-k)`, so it moves `0` by a bounded amount.  If only finitely many
elements did so, then two of the copies, one inside the other, would agree on the generators.  So all of
`G` would lie in one of the `|Y|` copies, and would commute with another one.  Then `G` would be abelian.
-/

open scoped InnerProductSpace Topology
open Filter GroupApproximation.Delorme

namespace GroupApproximation.Contracting

noncomputable section

universe u v w

/-! ### Short elements -/

section Short

variable {G : Type*} [Group G] {I : Type*} {s : I → G}

/-- `g` is a product of at most `n` factors, and every factor is some `s i` or some `(s i)⁻¹`. -/
def Short (s : I → G) (n : ℕ) (g : G) : Prop :=
  ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, ∃ i, x = s i ∨ x = (s i)⁻¹) ∧ l.prod = g

theorem Short.mono {n m : ℕ} {g : G} (h : Short s n g) (hnm : n ≤ m) : Short s m g := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hnm, h2, h3⟩

theorem short_one : Short s 0 1 := ⟨[], le_rfl, by simp, rfl⟩

theorem short_gen (i : I) : Short s 1 (s i) :=
  ⟨[s i], le_rfl, fun _ hx => ⟨i, Or.inl (List.mem_singleton.mp hx)⟩, by simp⟩

theorem Short.mul {n m : ℕ} {g h : G} (hg : Short s n g) (hh : Short s m h) : Short s (n + m) (g * h) := by
  obtain ⟨l, h1, h2, h3⟩ := hg
  obtain ⟨l', h1', h2', h3'⟩ := hh
  refine ⟨l ++ l', ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add h1 h1'
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h2 x hx
    · exact h2' x hx
  · rw [List.prod_append, h3, h3']

theorem Short.inv {n : ℕ} {g : G} (hg : Short s n g) : Short s n g⁻¹ := by
  obtain ⟨l, h1, h2, h3⟩ := hg
  refine ⟨(l.map fun x => x⁻¹).reverse, ?_, ?_, ?_⟩
  · rw [List.length_reverse, List.length_map]
    exact h1
  · intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨i, hi | hi⟩ := h2 y hy
    · exact ⟨i, Or.inr (by rw [hi])⟩
    · exact ⟨i, Or.inl (by rw [hi, inv_inv])⟩
  · rw [← List.prod_inv_reverse, h3]

/-- A homomorphism that sends the generators to products of `c` factors makes words `c` times as long. -/
theorem Short.map {n c : ℕ} {g : G} (hg : Short s n g) (D : G →* G) (hD : ∀ i, Short s c (D (s i))) :
    Short s (n * c) (D g) := by
  obtain ⟨l, h1, h2, h3⟩ := hg
  have key : ∀ l : List G, (∀ x ∈ l, ∃ i, x = s i ∨ x = (s i)⁻¹) → Short s (l.length * c) (D l.prod) := by
    intro l
    induction l with
    | nil =>
      intro _
      rw [List.prod_nil, map_one, List.length_nil, Nat.zero_mul]
      exact short_one
    | cons a l ih =>
      intro h
      have ha : Short s c (D a) := by
        obtain ⟨i, hi | hi⟩ := h a List.mem_cons_self
        · rw [hi]
          exact hD i
        · rw [hi, map_inv]
          exact (hD i).inv
      have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [List.prod_cons, map_mul, List.length_cons, add_mul, one_mul, Nat.add_comm (l.length * c) c]
      exact ha.mul hl
  rw [← h3]
  exact (key l h2).mono (Nat.mul_le_mul_right c h1)

theorem exists_short (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) : ∃ n, Short s n g := by
  have hg : g ∈ Subgroup.closure (Set.range s) := by
    rw [hs]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, short_gen i⟩
  | one => exact ⟨0, short_one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n + m, hn.mul hm⟩
  | inv x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hn.inv⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H}

/-- A product of `n` factors moves `0` by at most `n` times as much as the generators do. -/
theorem Short.norm_le {n : ℕ} {g : G} (hg : Short s n g) (hb : IsCocycle π b) {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ i, ‖b (s i)‖ ≤ E) : ‖b g‖ ≤ n * E := by
  obtain ⟨l, h1, h2, h3⟩ := hg
  have key : ∀ l : List G, (∀ x ∈ l, ∃ i, x = s i ∨ x = (s i)⁻¹) → ‖b l.prod‖ ≤ l.length * E := by
    intro l
    induction l with
    | nil =>
      intro _
      rw [List.prod_nil, hb.apply_one, norm_zero]
      positivity
    | cons a l ih =>
      intro h
      have ha : ‖b a‖ ≤ E := by
        obtain ⟨i, hi | hi⟩ := h a List.mem_cons_self
        · rw [hi]
          exact hs i
        · rw [hi, hb.apply_inv, norm_neg, (π (s i)⁻¹).norm_map]
          exact hs i
      have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      have h4 : ‖b (a * l.prod)‖ ≤ ‖b a‖ + ‖b l.prod‖ := by
        rw [hb a l.prod]
        exact (norm_add_le _ _).trans (by rw [(π a).norm_map])
      rw [List.prod_cons, List.length_cons]
      push_cast
      linarith
  rw [← h3]
  exact (key l h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hE)

end Short

/-! ### Copies, and copies of copies -/

section Copies

variable {G : Type*} [Group G] {Y : Type*} [DecidableEq Y]

theorem mulSingle_eq_spot (y : Y) (g : G) : (Pi.mulSingle y g : Y → G) = spot y g := by
  funext w
  rw [Pi.mulSingle_apply]
  rfl

/-- The copy of `G` at the place `y`. -/
def copy (Φ : (Y → G) →* G) (y : Y) : G →* G :=
  MonoidHom.mk' (fun g => Φ (spot y g)) fun g h => by
    show Φ (spot y (g * h)) = Φ (spot y g) * Φ (spot y h)
    rw [spot_mul, map_mul]

theorem copy_apply (Φ : (Y → G) →* G) (y : Y) (g : G) : copy Φ y g = Φ (spot y g) := rfl

/-- Run `g` at all places. -/
def everywhere (Φ : (Y → G) →* G) : G →* G :=
  MonoidHom.mk' (fun g => Φ fun _ => g) fun g h => map_mul Φ (fun _ => g) fun _ => h

/-- Copies at different places commute. -/
theorem copy_comm (Φ : (Y → G) →* G) {y y' : Y} (h : y ≠ y') (a b : G) :
    copy Φ y a * copy Φ y' b = copy Φ y' b * copy Φ y a := by
  have h1 : spot y a * spot y' b = spot y' b * spot y a := by
    funext w
    by_cases hw : w = y
    · simp [spot, hw, h]
    · simp [spot, hw]
  rw [copy_apply, copy_apply, ← map_mul, h1, map_mul]

/-- `l + 1` times copies of copies.  There are `|Y| ^ (l + 1)` places, and running a generator at all of them
takes at most `c ^ (l + 1)` factors. -/
theorem exists_iterate {Y : Type w} [DecidableEq Y] [Fintype Y] {I : Type*} {s : I → G} {Φ : (Y → G) →* G}
    {c : ℕ} (hinj : ∀ y, Function.Injective (copy Φ y)) (hc : ∀ i, Short s c (Φ fun _ => s i)) (l : ℕ) :
    ∃ (U : Type w) (_ : Fintype U) (_ : DecidableEq U) (Ψ : (U → G) →* G),
      Fintype.card U = Fintype.card Y ^ (l + 1) ∧ (∀ i, Short s (c ^ (l + 1)) (Ψ fun _ => s i)) ∧
      ∀ u, Function.Injective (copy Ψ u) ∧ ∃ (y : Y) (ψ : G →* G), copy Ψ u = (copy Φ y).comp ψ := by
  induction l with
  | zero =>
    refine ⟨Y, inferInstance, inferInstance, Φ, by simp, fun i => ?_, fun u => ⟨hinj u, u, MonoidHom.id G, rfl⟩⟩
    rw [zero_add, pow_one]
    exact hc i
  | succ l ih =>
    obtain ⟨U, hU, hUd, Ψ, hcard, hs, hcp⟩ := ih
    let Θ : (Y × U → G) →* G := MonoidHom.mk' (fun f => Φ fun y => Ψ fun u => f (y, u)) (by
      intro f f'
      show Φ (fun y => Ψ fun u => (f * f') (y, u))
        = Φ (fun y => Ψ fun u => f (y, u)) * Φ (fun y => Ψ fun u => f' (y, u))
      rw [← map_mul]
      exact congrArg Φ (funext fun y => map_mul Ψ (fun u => f (y, u)) fun u => f' (y, u)))
    have hΘ : ∀ y u, copy Θ (y, u) = (copy Φ y).comp (copy Ψ u) := by
      intro y u
      refine MonoidHom.ext fun g => ?_
      show Φ (fun y' => Ψ fun u' => spot (y, u) g (y', u')) = Φ (spot y (Ψ (spot u g)))
      refine congrArg Φ (funext fun y' => ?_)
      show Ψ (fun u' => spot (y, u) g (y', u')) = spot y (Ψ (spot u g)) y'
      by_cases h : y' = y
      · have h1 : (fun u' => spot (y, u) g (y', u')) = spot u g := by
          funext u'
          simp [spot, h]
        have h2 : spot y (Ψ (spot u g)) y' = Ψ (spot u g) := by simp [spot, h]
        rw [h1, h2]
      · have h1 : (fun u' => spot (y, u) g (y', u')) = 1 := by
          funext u'
          simp [spot, h]
        have h2 : spot y (Ψ (spot u g)) y' = 1 := by simp [spot, h]
        rw [h1, h2, map_one]
    refine ⟨Y × U, inferInstance, inferInstance, Θ, ?_, fun i => ?_, ?_⟩
    · rw [Fintype.card_prod, hcard, pow_succ' (Fintype.card Y) (l + 1)]
    · rw [pow_succ]
      exact (hs i).map (everywhere Φ) hc
    · rintro ⟨y, u⟩
      rw [hΘ]
      exact ⟨(hinj y).comp (hcp u).1, y, copy Ψ u, rfl⟩

end Copies

/-! ### The elements of finite order as images of one element of a finite abelian group -/

section Row

variable {G : Type*} [Group G]

/-- There are a finite abelian group `F` and an element `t` of `F` such that every `s i` is the image of `t`
under a homomorphism `F →* G`: take for `F` the product of the cyclic groups that the `s i` generate. -/
theorem exists_family {G : Type u} [Group G] {I : Type v} [Finite I] {s : I → G} (hs : ∀ i, IsOfFinOrder (s i)) :
    ∃ (F : Type (max u v)) (_ : CommGroup F) (_ : Fintype F) (t : F) (j : I → F →* G), ∀ i, j i t = s i := by
  haveI : ∀ i, Finite (Subgroup.zpowers (s i)) := fun i => (hs i).finite_zpowers.to_subtype
  let hF : CommGroup (∀ i, Subgroup.zpowers (s i)) :=
    { (inferInstance : Group (∀ i, Subgroup.zpowers (s i))) with
      mul_comm := fun a b => funext fun i =>
        (Subgroup.zpowers_isMulCommutative (s i)).is_comm.comm (a i) (b i) }
  exact ⟨∀ i, Subgroup.zpowers (s i), hF, Fintype.ofFinite _, fun i => ⟨s i, Subgroup.mem_zpowers (s i)⟩,
    fun i => MonoidHom.mk' (fun f => ((f i : Subgroup.zpowers (s i)) : G)) fun _ _ => rfl, fun _ => rfl⟩

variable {U : Type*} [DecidableEq U] {F : Type*} [Group F]

/-- Run the image of `k u` at the place `u`, for all `u` at once. -/
def row (Ψ : (U → G) →* G) (j : F →* G) : (U → F) →* G :=
  MonoidHom.mk' (fun k => Ψ fun w => j (k w)) (by
    intro k k'
    show Ψ (fun w => j ((k * k') w)) = Ψ (fun w => j (k w)) * Ψ (fun w => j (k' w))
    rw [← map_mul]
    exact congrArg Ψ (funext fun w => map_mul j (k w) (k' w)))

omit [DecidableEq U] in
theorem row_apply (Ψ : (U → G) →* G) (j : F →* G) (k : U → F) : row Ψ j k = Ψ fun w => j (k w) := rfl

theorem row_spot (Ψ : (U → G) →* G) (j : F →* G) (u : U) (a : F) : row Ψ j (spot u a) = copy Ψ u (j a) := by
  rw [row_apply, copy_apply]
  refine congrArg Ψ (funext fun w => ?_)
  by_cases h : w = u <;> simp [spot, h]

theorem row_comm (Ψ : (U → G) →* G) (j j' : F →* G) (u : U) (a : F) (k : U → F) :
    row Ψ j (spot u a) * row Ψ j' (cut u k) = row Ψ j' (cut u k) * row Ψ j (spot u a) := by
  have h1 : (fun w => j (spot u a w)) * (fun w => j' (cut u k w))
      = (fun w => j' (cut u k w)) * (fun w => j (spot u a w)) := by
    funext w
    by_cases h : w = u <;> simp [spot, cut, h]
  rw [row_apply, row_apply, ← map_mul, h1, map_mul]

end Row

/-! ### Calmer and calmer copies -/

section Stages

variable {G : Type*} [Group G] {I : Type*} {Y : Type*} [DecidableEq Y] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The distances by which the elements of `G` move the point `x` come from a cocycle, too. -/
theorem isCocycle_move {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H} (hb : IsCocycle π b) (x : H) :
    IsCocycle π fun g => b g + π g x - x := by
  intro g h
  show b (g * h) + π (g * h) x - x = (b g + π g x - x) + π g (b h + π h x - x)
  rw [hb g h, act_mul, map_sub, map_add]
  abel

/-- After `k` steps: a copy `φ` of `G` in `G`, and a point `z` at distance at most `2 C E` that is moved by
`φ (s i)` by at most `E / 2 ^ k`. -/
structure Stage (s : I → G) (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) (C E : ℝ) (k : ℕ) where
  /-- The copy. -/
  φ : G →* G
  /-- The point. -/
  z : H
  inj : Function.Injective φ
  near : ‖z‖ ≤ 2 * C * E * (1 - (1 / 2) ^ k)
  small : ∀ i, ‖b (φ (s i)) + π (φ (s i)) z - z‖ ≤ E * (1 / 2) ^ k

/-- Repeating the choice of a calm copy gives infinitely many elements that move `0` by at most
`(1 + 4 C) E`. -/
theorem infinite_of_calm [Finite I] {s : I → G} (hs : Subgroup.closure (Set.range s) = ⊤)
    (hG : ∃ a b : G, a * b ≠ b * a) {Φ : (Y → G) →* G} (hinj : ∀ y, Function.Injective (copy Φ y))
    (hY : ∀ y : Y, ∃ y', y' ≠ y) {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H} (hb : IsCocycle π b)
    {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hbs : ∀ i, ‖b (s i)‖ ≤ E)
    (calm : ∀ (π' : G →* (H ≃ₗᵢ[ℝ] H)) (b' : G → H), IsCocycle π' b' → ∀ E' : ℝ, 0 ≤ E' →
      (∀ i, ‖b' (s i)‖ ≤ E') → ∃ φ : G →* G, Function.Injective φ ∧
        (∃ (y : Y) (ψ : G →* G), φ = (copy Φ y).comp ψ) ∧
        ∃ z : H, ‖z‖ ≤ C * E' ∧ ∀ i, ‖b' (φ (s i)) + π' (φ (s i)) z - z‖ ≤ E' / 2) :
    {g : G | ‖b g‖ ≤ (1 + 4 * C) * E}.Infinite := by
  -- one step
  have step : ∀ (k : ℕ) (q : Stage s π b C E k), ∃ q' : Stage s π b C E (k + 1),
      ∃ (y : Y) (ψ : G →* G), q'.φ = q.φ.comp ((copy Φ y).comp ψ) := by
    intro k q
    have hb' : IsCocycle (π.comp q.φ) fun g => b (q.φ g) + π (q.φ g) q.z - q.z := by
      intro g h
      have h1 := isCocycle_move hb q.z (q.φ g) (q.φ h)
      rw [← map_mul] at h1
      exact h1
    obtain ⟨φ, h1, ⟨y, ψ, hy⟩, z, h2, h3⟩ := calm _ _ hb' (E * (1 / 2) ^ k) (by positivity) q.small
    refine ⟨⟨q.φ.comp φ, q.z + z, q.inj.comp h1, ?_, fun i => ?_⟩, y, ψ, ?_⟩
    · refine (norm_add_le _ _).trans ((add_le_add q.near h2).trans (le_of_eq ?_))
      rw [pow_succ]
      ring
    · have h4 := h3 i
      have h5 : b (q.φ (φ (s i))) + π (q.φ (φ (s i))) (q.z + z) - (q.z + z)
          = (b (q.φ (φ (s i))) + π (q.φ (φ (s i))) q.z - q.z) + π (q.φ (φ (s i))) z - z := by
        rw [map_add]
        abel
      show ‖b (q.φ (φ (s i))) + π (q.φ (φ (s i))) (q.z + z) - (q.z + z)‖ ≤ _
      rw [h5]
      refine h4.trans (le_of_eq ?_)
      rw [pow_succ]
      ring
    · show q.φ.comp φ = _
      rw [hy]
  choose next hnext using step
  let q0 : Stage s π b C E 0 := ⟨MonoidHom.id G, 0, Function.injective_id, by simp, fun i => by simpa using hbs i⟩
  let q : ∀ k, Stage s π b C E k := fun k => Nat.rec q0 next k
  have hq : ∀ k, ∃ (y : Y) (ψ : G →* G), (q (k + 1)).φ = (q k).φ.comp ((copy Φ y).comp ψ) :=
    fun k => hnext k (q k)
  -- the later copies lie inside the earlier ones
  have nested : ∀ k n, ∃ (y : Y) (ψ : G →* G), (q (k + n + 1)).φ = (q k).φ.comp ((copy Φ y).comp ψ) := by
    intro k n
    induction n with
    | zero => exact hq k
    | succ n ih =>
      obtain ⟨y, ψ, h1⟩ := ih
      obtain ⟨y', ψ', h2⟩ := hq (k + n + 1)
      refine ⟨y, ψ.comp ((copy Φ y').comp ψ'), h2.trans ?_⟩
      rw [h1]
      rfl
  -- all copies of the generators move `0` by a bounded amount
  have bound : ∀ k i, ‖b ((q k).φ (s i))‖ ≤ (1 + 4 * C) * E := by
    intro k i
    have hp1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : b ((q k).φ (s i)) = (b ((q k).φ (s i)) + π ((q k).φ (s i)) (q k).z - (q k).z)
        + ((q k).z - π ((q k).φ (s i)) (q k).z) := by abel
    have h2 := norm_add_le (b ((q k).φ (s i)) + π ((q k).φ (s i)) (q k).z - (q k).z)
      ((q k).z - π ((q k).φ (s i)) (q k).z)
    have h3 := norm_sub_le (q k).z (π ((q k).φ (s i)) (q k).z)
    rw [← h1] at h2
    rw [(π ((q k).φ (s i))).norm_map] at h3
    have h4 := (q k).small i
    have h5 := (q k).near
    have h6 : E * (1 / 2) ^ k ≤ E := mul_le_of_le_one_right hE hp1
    have h7 : 0 ≤ 2 * C * E * (1 / 2) ^ k := by positivity
    linarith
  -- two different copies do not agree on all generators
  have differ : ∀ k k', k < k' → (∀ i, (q k).φ (s i) = (q k').φ (s i)) → False := by
    intro k k' hk h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
    obtain ⟨y, ψ, hy⟩ := nested k n
    have h1 : (copy Φ y).comp ψ = MonoidHom.id G := by
      refine MonoidHom.eq_of_eqOn_dense hs ?_
      rintro _ ⟨i, rfl⟩
      refine (q k).inj ?_
      have h2 := h i
      rw [hy] at h2
      exact h2.symm
    have h3 : ∀ g, copy Φ y (ψ g) = g := fun g => DFunLike.congr_fun h1 g
    obtain ⟨y', hy'⟩ := hY y
    obtain ⟨a, a', ha⟩ := hG
    refine ha (hinj y' ?_)
    have h4 := copy_comm Φ hy' a (ψ (copy Φ y' a'))
    rw [h3] at h4
    rw [map_mul, map_mul, h4]
  intro hfin
  haveI : Finite {g : G | ‖b g‖ ≤ (1 + 4 * C) * E} := hfin.to_subtype
  obtain ⟨k, k', hne, hk⟩ := Finite.exists_ne_map_eq_of_infinite
    fun (k : ℕ) (i : I) => (⟨(q k).φ (s i), bound k i⟩ : {g : G | ‖b g‖ ≤ (1 + 4 * C) * E})
  have hk' : ∀ i, (q k).φ (s i) = (q k').φ (s i) := fun i => congrArg Subtype.val (congrFun hk i)
  rcases lt_or_gt_of_ne hne with h | h
  · exact differ k k' h hk'
  · exact differ k' k h fun i => (hk' i).symm

end Stages

/-! ### The theorem -/

/-- `G` is generated by the elements `s i` of finite order, and is not abelian.  It contains commuting copies of
itself, one for every `y ∈ Y`: `Φ` maps `Y → G` to `G`, and is injective on every factor.  Running a generator
in all copies at once takes at most `c` factors, where `1 ≤ c`, and there are more than `c ^ 2` copies. -/
structure SelfCopies {G I Y : Type*} [Group G] [Fintype Y] [DecidableEq Y] (s : I → G) (Φ : (Y → G) →* G)
    (c : ℕ) : Prop where
  not_comm : ∃ a b : G, a * b ≠ b * a
  isOfFinOrder : ∀ i, IsOfFinOrder (s i)
  generate : Subgroup.closure (Set.range s) = ⊤
  injective : ∀ y, Function.Injective fun g => Φ (Pi.mulSingle y g)
  short : ∀ i, Short s c (Φ fun _ => s i)
  one_le : 1 ≤ c
  many : c ^ 2 < Fintype.card Y

namespace SelfCopies

variable {G : Type u} [Group G] {I : Type*} [Fintype I] {Y : Type*} [Fintype Y] [DecidableEq Y] {s : I → G}
  {Φ : (Y → G) →* G} {c : ℕ}

omit [Fintype I] in
theorem nonempty (h : SelfCopies s Φ c) : Nonempty I := by
  by_contra hI
  haveI : IsEmpty I := not_nonempty_iff.mp hI
  obtain ⟨a, b, hab⟩ := h.not_comm
  have h1 := h.generate
  rw [Set.range_eq_empty s, Subgroup.closure_empty] at h1
  have h2 : ∀ g : G, g = 1 := by
    intro g
    rw [← Subgroup.mem_bot, h1]
    exact Subgroup.mem_top g
  exact hab (by rw [h2 a, h2 b])

/-- **In every action by affine isometries there are infinitely many elements that do little.**  There is a
number `K`, which does not depend on the action: if every generator moves the point `0` by at most `E`, then
infinitely many elements of `G` move it by at most `K E`. -/
theorem exists_infinite (h : SelfCopies s Φ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H))
      (b : G → H), IsCocycle π b → ∀ E : ℝ, (∀ i, ‖b (s i)‖ ≤ E) → {g : G | ‖b g‖ ≤ K * E}.Infinite := by
  classical
  haveI := h.nonempty
  have hinj : ∀ y, Function.Injective (copy Φ y) := by
    intro y g g' hg
    refine h.injective y ?_
    show Φ (Pi.mulSingle y g) = Φ (Pi.mulSingle y g')
    rw [mulSingle_eq_spot, mulSingle_eq_spot]
    exact hg
  have hcard : 1 < Fintype.card Y := lt_of_le_of_lt (Nat.one_le_pow 2 c h.one_le) h.many
  -- so many places that one of them is calmer
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.one_pos h.one_le)
  have hc1 : (1 : ℝ) < Fintype.card Y / (c : ℝ) ^ 2 := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast h.many
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (16 * (Fintype.card I : ℝ)) hc1
  have hl' : 16 * Fintype.card I * ((c : ℝ) ^ (l + 1)) ^ 2 ≤ (Fintype.card Y : ℝ) ^ (l + 1) := by
    have h1 := hl.le.trans (pow_le_pow_right₀ hc1.le (Nat.le_add_right l 1))
    rw [div_pow, le_div_iff₀ (by positivity)] at h1
    calc 16 * Fintype.card I * ((c : ℝ) ^ (l + 1)) ^ 2
        = 16 * (Fintype.card I : ℝ) * ((c : ℝ) ^ 2) ^ (l + 1) := by ring
      _ ≤ (Fintype.card Y : ℝ) ^ (l + 1) := h1
  obtain ⟨U, hU, hUd, Ψ, hUcard, hUs, hUc⟩ := exists_iterate hinj h.short l
  haveI : Nonempty U := by
    rw [← Fintype.card_pos_iff, hUcard]
    exact pow_pos (Nat.lt_trans Nat.one_pos hcard) _
  -- the elements that occur in the averages have bounded length
  obtain ⟨F, hF, hFf, t, j, hj⟩ := exists_family h.isOfFinOrder
  have hlen : ∀ x : I × (U → F), ∃ n, Short s n (row Ψ (j x.1) x.2) := fun x => exists_short h.generate _
  choose len hlen using hlen
  let L : ℕ := ∑ x, len x
  have hL : ∀ x, len x ≤ L := fun x => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 16 * Fintype.card I * (L : ℝ) ^ 2 ≤ 2 * (m : ℝ) + 1 := by
    refine ⟨8 * Fintype.card I * L ^ 2, ?_⟩
    push_cast
    linarith
  have hC : (0 : ℝ) ≤ m * L := by positivity
  refine ⟨1 + 4 * (m * L), by positivity, ?_⟩
  intro H _ _ π b hb E hE
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE (Classical.arbitrary I))
  refine infinite_of_calm h.generate h.not_comm hinj (fun y => Fintype.exists_ne_of_one_lt_card hcard y) hb
    hC hE0 hE ?_
  intro π' b' hb' E' hE' hs'
  obtain ⟨u, z, hz, hu⟩ := calm_copy hb' (fun i => row Ψ (j i)) t (fun i i' u a k => row_comm Ψ (j i) (j i') u a k)
    (m := m) (L := L) (R := (c : ℝ) ^ (l + 1)) hE' hm
    (by
      rw [hUcard, Nat.cast_pow]
      exact hl')
    (fun i => by
      have h1 := (hUs i).norm_le hb' hE' hs'
      rw [Nat.cast_pow] at h1
      show ‖b' (Ψ fun _ => j i t)‖ ≤ _
      rw [hj]
      exact h1)
    (fun i k => ((hlen (i, k)).norm_le hb' hE' hs').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL (i, k))) hE'))
  refine ⟨copy Ψ u, (hUc u).1, (hUc u).2, z, hz.trans (le_of_eq (by ring)), fun i => ?_⟩
  have h1 : ‖b' (row Ψ (j i) (spot u t)) + π' (row Ψ (j i) (spot u t)) z - z‖ ≤ E' / 2 := hu i
  rw [row_spot, hj] at h1
  exact h1

/-- The same for every point `x`, which `g` moves by `b g + π g x - x`. -/
theorem exists_infinite_point (h : SelfCopies s Φ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H))
      (b : G → H), IsCocycle π b → ∀ (x : H) (E : ℝ), (∀ i, ‖b (s i) + π (s i) x - x‖ ≤ E) →
        {g : G | ‖b g + π g x - x‖ ≤ K * E}.Infinite := by
  obtain ⟨K, hK0, hK⟩ := h.exists_infinite
  exact ⟨K, hK0, fun H _ _ π b hb x E hE => hK H π _ (isCocycle_move hb x) E hE⟩

/-- **No proper action by affine isometries**: `G` does not have the Haagerup property. -/
theorem not_hasHaagerupProperty (h : SelfCopies s Φ c) : ¬ Haagerup.HasHaagerupProperty.{u, v} G := by
  rintro ⟨A⟩
  obtain ⟨K, -, hK⟩ := h.exists_infinite
  exact Set.not_infinite.mpr (A.proper _) (hK A.E A.π A.b A.isCocycle (∑ i, ‖A.b (s i)‖)
    fun i => Finset.single_le_sum (f := fun i => ‖A.b (s i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

/-- A vector `v` of an orthogonal representation with `⟨g v, v⟩ ≤ |v| ^ 2 / 2` for all but finitely many `g` is
at most `K` times as long as the distance by which the generators move it. -/
theorem exists_norm_le (h : SelfCopies s Φ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H))
      (x : H), (∀ᶠ g in cofinite, ⟪π g x, x⟫_ℝ ≤ ‖x‖ ^ 2 / 2) → ∀ E : ℝ, (∀ i, ‖π (s i) x - x‖ ≤ E) →
        ‖x‖ ≤ K * E := by
  obtain ⟨K, hK0, hK⟩ := h.exists_infinite
  refine ⟨K, hK0, ?_⟩
  intro H _ _ π x hx E hE
  have h1 := hK H π (fun g => π g x - x) (isCocycle_orbit π x) E hE
  obtain ⟨g, hg, hg'⟩ := ((frequently_cofinite_iff_infinite.mpr h1).and_eventually hx).exists
  refine le_trans (le_of_sq_le (norm_nonneg (π g x - x)) ?_) hg
  have h2 : ⟪π g x, x⟫_ℝ ≤ ‖x‖ ^ 2 / 2 := hg'
  rw [norm_sub_sq_real, (π g).norm_map]
  linarith

/-- **Spectral gap**, for orthogonal representations: if the coefficients tend to `0`, then every vector `x` is
moved by some generator by at least `d |x|`. -/
theorem spectral_gap_real (h : SelfCopies s Φ c) :
    ∃ d : ℝ, 0 < d ∧ ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (π : G →* (H ≃ₗᵢ[ℝ] H)),
      (∀ x y, Tendsto (fun g => ⟪π g x, y⟫_ℝ) cofinite (𝓝 0)) → ∀ x, ∃ i, d * ‖x‖ ≤ ‖π (s i) x - x‖ := by
  obtain ⟨K, hK0, hK⟩ := h.exists_norm_le
  have hd : (0 : ℝ) < 1 / (K + 1) := by positivity
  refine ⟨1 / (K + 1), hd, ?_⟩
  intro H _ _ π hπ x
  by_contra hno
  have h1 : ∀ i, ‖π (s i) x - x‖ < 1 / (K + 1) * ‖x‖ := fun i => not_le.mp fun h2 => hno ⟨i, h2⟩
  have hx : 0 < ‖x‖ := by
    have h2 := (norm_nonneg _).trans_lt (h1 (Classical.choice h.nonempty))
    exact (mul_pos_iff_of_pos_left hd).mp h2
  have h3 := hK H π x (((hπ x x).eventually_lt_const (half_pos (pow_pos hx 2))).mono
    fun g hg => le_of_lt hg) _ fun i => (h1 i).le
  have h4 : K * (1 / (K + 1) * ‖x‖) = ‖x‖ - 1 / (K + 1) * ‖x‖ := by
    have h6 : (K + 1) * (1 / (K + 1)) = 1 := mul_one_div_cancel (by positivity)
    calc K * (1 / (K + 1) * ‖x‖) = (K + 1) * (1 / (K + 1)) * ‖x‖ - 1 / (K + 1) * ‖x‖ := by ring
      _ = ‖x‖ - 1 / (K + 1) * ‖x‖ := by rw [h6, one_mul]
  have h5 : 0 < 1 / (K + 1) * ‖x‖ := mul_pos hd hx
  linarith

/-- **Spectral gap.**  There is a `d > 0` such that in every unitary representation of `G` whose coefficients
tend to `0`, every vector `x` is moved by some generator by at least `d |x|`. -/
theorem spectral_gap (h : SelfCopies s Φ c) :
    ∃ d : ℝ, 0 < d ∧ ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G →* (H ≃ₗᵢ[ℂ] H)),
      (∀ x y, Tendsto (fun g => ⟪π g x, y⟫_ℂ) cofinite (𝓝 0)) → ∀ x, ∃ i, d * ‖x‖ ≤ ‖π (s i) x - x‖ := by
  obtain ⟨d, hd, hgap⟩ := h.spectral_gap_real
  refine ⟨d, hd, ?_⟩
  intro H _ _ π hπ x
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  refine hgap H (realifyHom π) (fun x y => ?_) x
  have h1 := (Complex.continuous_re.tendsto 0).comp (hπ x y)
  rw [Complex.zero_re] at h1
  exact h1

/-- **`G` is not amenable.** -/
theorem not_isAmenable (h : SelfCopies s Φ c) : ¬ Amenability.IsAmenable G := by
  classical
  intro hA
  obtain ⟨K, hK0, hK⟩ := h.exists_norm_le
  have hE : (0 : ℝ) < 1 / (K + 1) := by positivity
  obtain ⟨A, hAne, hsmall⟩ := AmenableActionSofic.exists_folner hA
    (Finset.univ.image s ∪ Finset.univ.image fun i => (s i)⁻¹) (half_pos (pow_pos hE 2))
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hAne
  have hnorm : ‖PropertyTNonamenable.folnerVec A‖ = 1 := PropertyTNonamenable.norm_folnerVec A hAne
  -- the generators move the indicator function of the Følner set a little
  have hmove : ∀ i, ‖KazhdanFiniteGeneration.permutationRepresentation G G (s i) (PropertyTNonamenable.folnerVec A)
      - PropertyTNonamenable.folnerVec A‖ ≤ 1 / (K + 1) := by
    intro i
    refine le_of_sq_le hE.le ?_
    have h1 := hsmall (s i) (Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ i)))
    have h2 := hsmall (s i)⁻¹ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => (s i)⁻¹) (Finset.mem_univ i)))
    refine (PropertyTNonamenable.norm_folner_sub_sq_le A (s i)).trans ?_
    rw [PropertyTNonamenable.folnerCoeff_sq, ← div_eq_mul_inv, div_le_iff₀ hcard]
    linarith
  -- most elements move it to an orthogonal one
  have horth : ∀ᶠ g in cofinite,
      ⟪KazhdanFiniteGeneration.permutationRepresentation G G g (PropertyTNonamenable.folnerVec A),
        PropertyTNonamenable.folnerVec A⟫_ℝ ≤ ‖PropertyTNonamenable.folnerVec A‖ ^ 2 / 2 := by
    refine Filter.eventually_cofinite.mpr
      (((A ×ˢ A).image fun p => p.1 * p.2⁻¹).finite_toSet.subset fun g hg => ?_)
    by_contra hgA
    refine hg ?_
    have h1 : ⟪KazhdanFiniteGeneration.permutationRepresentation G G g (PropertyTNonamenable.folnerVec A),
        PropertyTNonamenable.folnerVec A⟫_ℝ = 0 := by
      rw [lp.inner_eq_tsum]
      refine (tsum_congr fun x => ?_).trans tsum_zero
      rw [KazhdanFiniteGeneration.permutationRepresentation_apply, smul_eq_mul,
        PropertyTNonamenable.folnerVec_apply, PropertyTNonamenable.folnerVec_apply]
      by_cases hx : x ∈ A
      · by_cases hx' : g⁻¹ * x ∈ A
        · refine absurd (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨(x, g⁻¹ * x), Finset.mem_product.mpr ⟨hx, hx'⟩, ?_⟩)) hgA
          show x * (g⁻¹ * x)⁻¹ = g
          group
        · rw [if_neg hx', inner_zero_left]
      · rw [if_neg hx, inner_zero_right]
    rw [h1]
    positivity
  have h1 := hK _ (KazhdanFiniteGeneration.permutationRepresentation G G) (PropertyTNonamenable.folnerVec A) horth
    _ hmove
  rw [hnorm, mul_one_div, le_div_iff₀ (by positivity)] at h1
  linarith

end SelfCopies

end

end GroupApproximation.Contracting
