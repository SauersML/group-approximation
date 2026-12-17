/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Roads.Stages
public import LightRoadNetworks.Roads.Fibres
public import LightRoadNetworks.Report
/-!
# The segments at one end of the roads

Finitely many pairs `p` are given, for each of them a point `y p` (one of its two points) and a unit vector `u p` (the
direction of the pair). In stage `i` the direction is replaced by a direction `w i p` from a finite set, at distance at most
`θ * (5 / 4) ^ i`, and `y p` by the corner of its box, moved by about `4 * H / 2 ^ i` in this direction. These points form a
way from `y p` to a point `Z p`. Pairs with the same boxes use the same segments. So the total length of the segments is at most
a constant times the sum over the stages of `H / 2 ^ i` times the number of boxes, plus the segments of the last stage.

`exists_side` is this statement. The number `σ` is `1` at the first point of a pair and `-1` at the second.
-/

@[expose] public section

namespace LightRoadNetworks

section Counting

variable {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

#report in /-- The number of values of `F (g₁ p) (g₂ p)`, if for each value of `g₁` there are at most `M` values of `g₂`. -/
theorem card_image_pair_le (T : Finset α) (g₁ : α → β) (g₂ : α → γ) (F : β → γ → δ) {M : ℝ}
    (h : ∀ t, (((T.filter fun p ↦ g₁ p = t).image g₂).card : ℝ) ≤ M) :
    ((T.image fun p ↦ F (g₁ p) (g₂ p)).card : ℝ) ≤ (T.image g₁).card * M := by
  classical
  have h1 : (T.image fun p ↦ F (g₁ p) (g₂ p)) = (T.image fun p ↦ (g₁ p, g₂ p)).image fun t ↦ F t.1 t.2 := by
    rw [Finset.image_image, Function.comp_def]
  have h2 : ((T.image fun p ↦ (g₁ p, g₂ p)).image Prod.fst) = T.image g₁ := by
    rw [Finset.image_image, Function.comp_def]
  have h3 := card_le_card_image_mul (T.image fun p ↦ (g₁ p, g₂ p)) Prod.fst (M := M) (by
    intro t _
    refine le_trans ?_ (h t)
    have h4 : ((T.image fun p ↦ (g₁ p, g₂ p)).filter fun x ↦ x.1 = t).card ≤
        ((T.filter fun p ↦ g₁ p = t).image g₂).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro x hx
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h5
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, h6⟩, rfl⟩)
      · intro x hx x' hx' e
        have h5 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have h6 := (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).2
        exact Prod.ext (h5.trans h6.symm) e
    exact_mod_cast h4)
  rw [h2] at h3
  refine le_trans ?_ h3
  rw [h1]
  exact_mod_cast Finset.card_image_le

#report in theorem sum_union_le_sum_add (S T : Finset β) (f : β → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ S ∪ T, f e ≤ ∑ e ∈ S, f e + ∑ e ∈ T, f e := by
  have h1 := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := f)
  have h2 : 0 ≤ ∑ e ∈ S ∩ T, f e := Finset.sum_nonneg fun e _ ↦ hf e
  linarith

#report in theorem sum_biUnion_range_le (n : ℕ) (S : ℕ → Finset β) (f : β → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ (Finset.range n).biUnion S, f e ≤ ∑ i ∈ Finset.range n, ∑ e ∈ S i, f e := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.biUnion_empty, Finset.sum_empty, Finset.sum_empty]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    exact (sum_union_le_sum_add _ _ f hf).trans (by linarith)

#report in theorem sum_image_le_mul (T : Finset α) (F : α → β) (f : β → ℝ) {L n : ℝ} (hL : 0 ≤ L) (h : ∀ p ∈ T, f (F p) ≤ L)
    (hn : ((T.image F).card : ℝ) ≤ n) : ∑ e ∈ T.image F, f e ≤ n * L := by
  refine (Finset.sum_le_card_nsmul _ _ L fun e he ↦ ?_).trans ?_
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
    exact h p hp
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn hL

end Counting

variable {d : ℕ}

/-- The point that belongs to a box in one stage: its corner, moved by `κ * h` in the direction of the box. -/
noncomputable def boxPoint (frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (o : Fin d) (κ h s : ℝ) (t : EuclideanSpace ℝ (Fin d) × (Fin d → ℤ)) : EuclideanSpace ℝ (Fin d) :=
  corner (frame t.1) o h s t.2 + (κ * h) • t.1

#report in /-- Where this point lies, seen from the point `y` in the box. -/
theorem boxPoint_spec (frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (o : Fin d) (hframe : ∀ w, ‖w‖ = 1 → frame w o = w) {σ κ h φ : ℝ} (hσ : (σ = 1 ∧ κ = 4) ∨ (σ = -1 ∧ κ = -3))
    (hh : 0 < h) (hφ : 0 < φ) {w u y : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (hwu : ‖w - u‖ ≤ φ) :
    ∃ (t : ℝ) (g : EuclideanSpace ℝ (Fin d)),
      boxPoint frame o κ h (φ * h) (w, boxIndex (frame w) o h (φ * h) y) = y + t • (σ • u) + g ∧ 3 * h ≤ t ∧ t ≤ 4 * h ∧
        ‖g‖ ≤ (4 + d) * (φ * h) := by
  obtain ⟨t, g, h1, h2, h3, h4⟩ := corner_spec (frame w) o hh (mul_pos hφ hh) y
  rw [hframe w hw] at h1
  obtain ⟨c, hc⟩ : ∃ c, c = corner (frame w) o h (φ * h) (boxIndex (frame w) o h (φ * h) y) := ⟨_, rfl⟩
  have h5 : boxPoint frame o κ h (φ * h) (w, boxIndex (frame w) o h (φ * h) y) = c + (κ * h) • w := by
    rw [hc]
    rfl
  rw [← hc] at h1
  have h6 : |κ * h - t| ≤ 4 * h := by
    rw [abs_le]
    rcases hσ with ⟨-, hκ⟩ | ⟨-, hκ⟩ <;> rw [hκ] <;> constructor <;> linarith
  have hσσ : σ * σ = 1 := by
    rcases hσ with ⟨h7, -⟩ | ⟨h7, -⟩ <;> rw [h7] <;> norm_num
  refine ⟨σ * (κ * h - t), (κ * h - t) • (w - u) - g, ?_, ?_, ?_, ?_⟩
  · have h7 : (σ * (κ * h - t)) • (σ • u) = (κ * h - t) • u := by
      rw [smul_smul]
      congr 1
      calc σ * (κ * h - t) * σ = σ * σ * (κ * h - t) := by ring
        _ = κ * h - t := by rw [hσσ, one_mul]
    rw [h5, h7, h1, smul_sub, sub_smul, sub_smul]
    abel
  · rcases hσ with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h7, h8] <;> linarith
  · rcases hσ with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h7, h8] <;> linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h7 : |κ * h - t| * ‖w - u‖ ≤ 4 * h * φ := mul_le_mul h6 hwu (norm_nonneg _) (by linarith)
    have h8 : (4 + (d : ℝ)) * (φ * h) = 4 * h * φ + d * (φ * h) := by ring
    rw [h8]
    linarith

#report in /-- Two points `y + t • v + g` and `y + t' • v + g'` with a unit vector `v`. -/
theorem dist_le_of_eq {v y z z' g g' : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hz : z = y + t • v + g) (hz' : z' = y + t' • v + g') : dist z z' ≤ t + t' + (‖g‖ + ‖g'‖) := by
  have h1 : z - z' = (t • v + g) - (t' • v + g') := by
    rw [hz, hz']
    abel
  have h2 : ∀ r : ℝ, 0 ≤ r → ‖r • v‖ = r := by
    intro r hr
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hr]
  rw [dist_eq_norm, h1]
  have h3 := norm_add_le (t • v) g
  have h4 := norm_add_le (t' • v) g'
  rw [h2 t ht] at h3
  rw [h2 t' ht'] at h4
  exact (norm_sub_le _ _).trans (by linarith)

#report in /-- **The segments at one end of the roads.** -/
theorem exists_side (o : Fin d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ H : ℝ) (I : ℕ), 0 < θ → 0 < H → θ * (5 / 4) ^ I ≤ 1 →
    4 / 5 ≤ θ * (5 / 4) ^ I → ∀ V : ℕ → Finset (EuclideanSpace ℝ (Fin d)), (∀ i ≤ I, ∀ w ∈ V i, ‖w‖ = 1) →
    (∀ i ≤ I, Sep (V i) (θ * (5 / 4) ^ i)) →
    ∀ frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    (∀ w, ‖w‖ = 1 → frame w o = w) →
    ∀ [DecidableEq (EuclideanSpace ℝ (Fin d))] [DecidableEq (EuclideanSpace ℝ (Fin d) × (Fin d → ℤ))]
      (T : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (y u : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (w : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    (∀ p ∈ T, ‖u p‖ = 1) → (∀ i ≤ I, ∀ p ∈ T, w i p ∈ V i) → (∀ i ≤ I, ∀ p ∈ T, ‖w i p - u p‖ ≤ θ * (5 / 4) ^ i) →
    ∀ σ κ : ℝ, (σ = 1 ∧ κ = 4) ∨ (σ = -1 ∧ κ = -3) →
    ∃ S : Finset (Sym2 (EuclideanSpace ℝ (Fin d))),
      (∀ p ∈ T, HasWay S (y p) (boxPoint frame o κ H (θ * H) (w 0 p, boxIndex (frame (w 0 p)) o H (θ * H) (y p)))
        (inner ℝ (σ • u p) (boxPoint frame o κ H (θ * H) (w 0 p, boxIndex (frame (w 0 p)) o H (θ * H) (y p)) - y p) +
          C * (θ ^ 2 * H + H * (1 / 2) ^ I))) ∧
      ∑ e ∈ S, edgeLength e ≤ C * (∑ i ∈ Finset.range (I + 1), H * (1 / 2) ^ i *
        ((T.image fun p ↦ (w i p, boxIndex (frame (w i p)) o (H * (1 / 2) ^ i) (θ * (5 / 4) ^ i * (H * (1 / 2) ^ i))
          (y p))).card : ℝ) + H * (1 / 2) ^ I * ((T.image y).card : ℝ)) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_card_le_of_sep (EuclideanSpace ℝ (Fin d)) 3
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 + d := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C₁ * (2 * (2 + 2 * d + 1) + 2) ^ d := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  have hC₁0 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg C₁
  refine ⟨10 * K ^ 2 + 2 * (4 + K) + 2 * (6 + 2 * K) * M + (4 + K) * C₁, by positivity, ?_⟩
  intro θ H I hθ hH hI hI' V hV1 hVs frame hframe _ _ T y u w hu hwV hwu σ κ hσ
  -- the numbers of the stages
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℝ, η = fun i ↦ H * (1 / 2) ^ i := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, φ = fun i ↦ θ * (5 / 4) ^ i := ⟨_, rfl⟩
  have hη' : ∀ i, H * (1 / 2 : ℝ) ^ i = η i := fun i ↦ by rw [hη]
  have hφ' : ∀ i, θ * (5 / 4 : ℝ) ^ i = φ i := fun i ↦ by rw [hφ]
  have hη0 : ∀ i, 0 < η i := fun i ↦ by
    rw [← hη']
    positivity
  have hφ0 : ∀ i, 0 < φ i := fun i ↦ by
    rw [← hφ']
    positivity
  have hηs : ∀ i, η (i + 1) = η i / 2 := fun i ↦ by
    rw [← hη', ← hη', pow_succ]
    ring
  have hφs : ∀ i, φ (i + 1) = φ i * (5 / 4) := fun i ↦ by
    rw [← hφ', ← hφ', pow_succ]
    ring
  have hφ1 : ∀ i ≤ I, φ i ≤ 1 := by
    intro i hi
    refine le_trans ?_ hI
    rw [← hφ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hθ.le
  have e0 : H = η 0 := by rw [← hη', pow_zero, mul_one]
  have e0' : θ = φ 0 := by rw [← hφ', pow_zero, mul_one]
  have hσu : ∀ p ∈ T, ‖σ • u p‖ = 1 := by
    intro p hp
    rw [norm_smul, hu p hp, mul_one]
    rcases hσ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, norm_one]
    · rw [h, norm_neg, norm_one]
  simp only [hη', hφ'] at hwu hI hI' hVs ⊢
  -- the boxes and the points of the stages
  let τ : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × (Fin d → ℤ) :=
    fun i p ↦ (w i p, boxIndex (frame (w i p)) o (η i) (φ i * η i) (y p))
  let Q : ℕ → EuclideanSpace ℝ (Fin d) × (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun i ↦ boxPoint frame o κ (η i) (φ i * η i)
  have hQ : ∀ i ≤ I, ∀ p ∈ T, ∃ (t : ℝ) (g : EuclideanSpace ℝ (Fin d)), Q i (τ i p) = y p + t • (σ • u p) + g ∧
      3 * η i ≤ t ∧ t ≤ 4 * η i ∧ ‖g‖ ≤ K * (φ i * η i) := by
    intro i hi p hp
    rw [hK]
    exact boxPoint_spec frame o hframe hσ (hη0 i) (hφ0 i) (hV1 i hi _ (hwV i hi p hp)) (hwu i hi p hp)
  have hφη : ∀ i ≤ I, φ i * η i ≤ η i := by
    intro i hi
    have h1 := mul_le_mul_of_nonneg_right (hφ1 i hi) (hη0 i).le
    rwa [one_mul] at h1
  -- the segments
  let S₁ : ℕ → Finset (Sym2 (EuclideanSpace ℝ (Fin d))) := fun i ↦ T.image fun p ↦ s(Q (i + 1) (τ (i + 1) p), Q i (τ i p))
  let S₂ : Finset (Sym2 (EuclideanSpace ℝ (Fin d))) := T.image fun p ↦ s(y p, Q I (τ I p))
  refine ⟨(Finset.range I).biUnion S₁ ∪ S₂, ?_, ?_⟩
  · -- the way
    intro p hp
    have h1 := hasWay_chain ((Finset.range I).biUnion S₁ ∪ S₂) (a := y p) (hσu p hp) hθ hH hK0 I (by rw [hφ']; exact hI)
      (fun i ↦ Q i (τ i p)) (fun i hi ↦ by
        rw [hη', hφ']
        exact hQ i hi p hp)
      (fun i hi ↦ Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩))
      (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
    have h2 : Q 0 (τ 0 p) = boxPoint frame o κ H (θ * H) (w 0 p, boxIndex (frame (w 0 p)) o H (θ * H) (y p)) := by
      change boxPoint frame o κ (η 0) (φ 0 * η 0) (w 0 p, boxIndex (frame (w 0 p)) o (η 0) (φ 0 * η 0) (y p)) = _
      rw [← e0, ← e0']
    have h1' : HasWay ((Finset.range I).biUnion S₁ ∪ S₂) (y p) (Q 0 (τ 0 p)) (inner ℝ (σ • u p) (Q 0 (τ 0 p) - y p) +
      (10 * K ^ 2 * θ ^ 2 * H + 2 * (4 + K) * (H * (1 / 2) ^ I))) := h1
    rw [h2, hη'] at h1'
    refine h1'.le ?_
    have h3 : 0 ≤ θ ^ 2 * H := by positivity
    have h4 := (hη0 I).le
    have h5 : 0 ≤ 2 * (6 + 2 * K) * M + (4 + K) * C₁ := by positivity
    have h6 : 0 ≤ 10 * K ^ 2 := by positivity
    have h7 : 0 ≤ 2 * (4 + K) := by positivity
    have h8 := mul_nonneg h5 (add_nonneg h3 h4)
    have h9 := mul_nonneg h6 h4
    have h10 := mul_nonneg h7 h3
    linarith
  · -- the length
    have hlen₁ : ∀ i < I, ∑ e ∈ S₁ i, edgeLength e ≤
        2 * (6 + 2 * K) * M * (η (i + 1) * ((T.image (τ (i + 1))).card : ℝ)) := by
      intro i hi
      have h1 : ((T.image fun p ↦ s(Q (i + 1) (τ (i + 1) p), Q i (τ i p))).card : ℝ) ≤ (T.image (τ (i + 1))).card * M := by
        refine card_image_pair_le T (τ (i + 1)) (τ i) (fun t t' ↦ s(Q (i + 1) t, Q i t')) fun t ↦ ?_
        rw [hM]
        refine card_stage_le frame o hframe (fun r hr x S h h' ↦ hC₁ r hr x S h h') (hη0 i) (hφ0 i) (hφ1 i hi.le) (V i)
          (hV1 i hi.le) (hVs i hi.le) (T.filter fun p ↦ τ (i + 1) p = t) y u (w i) (w (i + 1))
          (fun p hp ↦ hwV i hi.le p (Finset.mem_filter.1 hp).1) (fun p hp ↦ hwu i hi.le p (Finset.mem_filter.1 hp).1)
          (fun p hp ↦ hV1 (i + 1) hi _ (hwV (i + 1) hi p (Finset.mem_filter.1 hp).1))
          (fun p hp ↦ by
            rw [← hφs]
            exact hwu (i + 1) hi p (Finset.mem_filter.1 hp).1) t (fun p hp ↦ ?_)
        rw [← hφs, ← hηs]
        exact (Finset.mem_filter.1 hp).2
      have h2 := sum_image_le_mul T (fun p ↦ s(Q (i + 1) (τ (i + 1) p), Q i (τ i p))) edgeLength (L := (6 + 2 * K) * η i)
        (mul_nonneg (by linarith) (hη0 i).le) (fun p hp ↦ by
          obtain ⟨t, g, h3, h4, h5, h6⟩ := hQ (i + 1) hi p hp
          obtain ⟨t', g', h3', h4', h5', h6'⟩ := hQ i hi.le p hp
          have h7 := hφη i hi.le
          have h8 := hφη (i + 1) hi
          have h9 := hη0 i
          rw [hηs] at h4 h5 h8
          rw [hηs] at h6
          have h10 := dist_le_of_eq (hσu p hp) (by linarith) (by linarith) h3 h3'
          have h11 := mul_le_mul_of_nonneg_left h7 hK0
          have h12 := mul_le_mul_of_nonneg_left h8 hK0
          have h13 := mul_nonneg hK0 h9.le
          have h14 : (6 + 2 * K) * η i = 6 * η i + 2 * (K * η i) := by ring
          have h15 : K * (η i / 2) = K * η i / 2 := by ring
          rw [h15] at h12
          rw [edgeLength_mk, h14]
          linarith) h1
      refine h2.trans (le_of_eq ?_)
      rw [hηs]
      ring
    have hlen₂ : ∑ e ∈ S₂, edgeLength e ≤ (4 + K) * C₁ * (η I * ((T.image y).card : ℝ)) := by
      have h1 : ((T.image fun p ↦ s(y p, Q I (τ I p))).card : ℝ) ≤ (T.image y).card * C₁ := by
        refine card_image_pair_le T y (w I) (fun a v ↦ s(a, Q I (v, boxIndex (frame v) o (η I) (φ I * η I) a))) fun t ↦ ?_
        have h2 := hC₁ (φ I) (hφ0 I) 0 ((T.filter fun p ↦ y p = t).image (w I)) (fun v hv ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
          rw [dist_zero_right, hV1 I le_rfl _ (hwV I le_rfl p (Finset.mem_filter.1 hp).1)]
          linarith) (fun v hv v' hv' ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hv'
          exact hVs I le_rfl _ (hwV I le_rfl p (Finset.mem_filter.1 hp).1) _ (hwV I le_rfl p' (Finset.mem_filter.1 hp').1))
        exact_mod_cast h2
      have h2 := sum_image_le_mul T (fun p ↦ s(y p, Q I (τ I p))) edgeLength (L := (4 + K) * η I)
        (mul_nonneg (by linarith) (hη0 I).le) (fun p hp ↦ by
          obtain ⟨t, g, h3, h4, h5, h6⟩ := hQ I le_rfl p hp
          have h9 := hη0 I
          have h10 := dist_le_of_eq (z := y p) (t := 0) (g := 0) (hσu p hp) le_rfl (by linarith)
            (by rw [zero_smul, add_zero, add_zero]) h3
          have h11 := mul_le_mul_of_nonneg_left (hφη I le_rfl) hK0
          rw [norm_zero] at h10
          rw [edgeLength_mk]
          linarith) h1
      refine h2.trans (le_of_eq ?_)
      ring
    have h1 : ∑ i ∈ Finset.range I, ∑ e ∈ S₁ i, edgeLength e ≤
        2 * (6 + 2 * K) * M * ∑ i ∈ Finset.range (I + 1), η i * ((T.image (τ i)).card : ℝ) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      have h2 : 0 ≤ 2 * (6 + 2 * K) * M * (η 0 * ((T.image (τ 0)).card : ℝ)) :=
        mul_nonneg (mul_nonneg (by linarith) hM0) (mul_nonneg (hη0 0).le (Nat.cast_nonneg _))
      have h3 := Finset.sum_le_sum (s := Finset.range I) fun i hi ↦ hlen₁ i (Finset.mem_range.1 hi)
      linarith
    have h2 := sum_union_le_sum_add ((Finset.range I).biUnion S₁) S₂ edgeLength edgeLength_nonneg
    have h3 := sum_biUnion_range_le I S₁ edgeLength edgeLength_nonneg
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ i ∈ Finset.range (I + 1), η i * ((T.image (τ i)).card : ℝ) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = η I * ((T.image y).card : ℝ) := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη0 i).le (Nat.cast_nonneg _)
    have hY0 : 0 ≤ Y := by
      rw [hY]
      exact mul_nonneg (hη0 I).le (Nat.cast_nonneg _)
    rw [← hX] at h1
    rw [← hY] at hlen₂
    change _ ≤ _ * (∑ i ∈ Finset.range (I + 1), η i * ((T.image (τ i)).card : ℝ) + η I * ((T.image y).card : ℝ))
    rw [← hX, ← hY]
    have h4 : 0 ≤ 10 * K ^ 2 + 2 * (4 + K) := by positivity
    have h5 : 0 ≤ 2 * (6 + 2 * K) * M := by positivity
    have h6 : 0 ≤ (4 + K) * C₁ := by positivity
    have h7 := mul_nonneg h4 (add_nonneg hX0 hY0)
    have h8 := mul_nonneg h5 hY0
    have h9 := mul_nonneg h6 hX0
    linarith

end LightRoadNetworks
