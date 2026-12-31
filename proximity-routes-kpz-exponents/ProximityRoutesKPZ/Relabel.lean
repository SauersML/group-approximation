/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Copying independent contents to places chosen on the way

Contents `x i` of sources `i` are revealed one by one. Which source is revealed next, and to which
place its content is copied, may depend on what has been revealed. No source is revealed twice and
no place is written twice; places which are never written keep the content of a second, independent
sample. Then the places hold independent contents again. This is the exploration and copy of
Proposition 8.1 of chapter 1, for a Poisson process cut into cells.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Relabel

universe u v

variable {I : Type u} {β : Type v} [DecidableEq I] [MeasurableSpace β]

/-- After `n` revealed contents, the next source and the place where its content goes. -/
def Strategy (I : Type u) (β : Type v) := (n : ℕ) → (Fin n → β) → I × Option I

/-- The strategy after the first content `b` is known. -/
def Strategy.tail (σ : Strategy I β) (b : β) : Strategy I β :=
  fun n h => σ (n + 1) (Fin.cons b h)

/-- The first source. -/
def Strategy.src (σ : Strategy I β) : I := (σ 0 Fin.elim0).1

/-- The first place. -/
def Strategy.tgt (σ : Strategy I β) : Option I := (σ 0 Fin.elim0).2

/-- Writes the content at the place, if there is one and it is still free. -/
def write (t : Option I) (b : β) (y : I → β) (F : Finset I) : (I → β) × Finset I :=
  match t with
  | none => (y, F)
  | some t => if t ∈ F then (y, F) else (update y t b, insert t F)

/-- The places after `N` steps, with the contents `x` of the sources. The set `F` holds the places
which are written already. -/
def run : ℕ → Strategy I β → (I → β) → (I → β) → Finset I → (I → β) × Finset I
  | 0, _, _, y, F => (y, F)
  | N + 1, σ, x, y, F =>
    run N (σ.tail (x σ.src)) x (write σ.tgt (x σ.src) y F).1 (write σ.tgt (x σ.src) y F).2

/-- No source is revealed which is in `R` or has been revealed before. -/
def Fresh (R : Finset I) (σ : Strategy I β) : Prop :=
  ∀ (n : ℕ) (h : Fin n → β), (σ n h).1 ∉ R ∧
    ∀ (m : ℕ) (hm : m < n), (σ n h).1 ≠ (σ m fun i => h (Fin.castLE hm.le i)).1

lemma Fresh.src {R : Finset I} {σ : Strategy I β} (h : Fresh R σ) : σ.src ∉ R :=
  (h 0 Fin.elim0).1

lemma Fresh.tail {R : Finset I} {σ : Strategy I β} (h : Fresh R σ) (b : β) :
    Fresh (insert σ.src R) (σ.tail b) := by
  intro n g
  have big := h (n + 1) (Fin.cons b g)
  have first : (fun i : Fin 0 => (Fin.cons b g : Fin (n + 1) → β)
      (Fin.castLE (Nat.succ_pos n).le i)) = Fin.elim0 := funext fun i => i.elim0
  refine ⟨?_, fun m hm => ?_⟩
  · rw [Finset.mem_insert, not_or]
    refine ⟨?_, big.1⟩
    have := big.2 0 (Nat.succ_pos n)
    rw [first] at this
    exact this
  · have e : (fun i : Fin (m + 1) => (Fin.cons b g : Fin (n + 1) → β)
        (Fin.castLE (Nat.succ_lt_succ hm).le i))
        = Fin.cons b fun i => g (Fin.castLE hm.le i) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · rw [Fin.cons_succ]
        have : Fin.castLE (Nat.succ_lt_succ hm).le i.succ = (Fin.castLE hm.le i).succ := rfl
        rw [this, Fin.cons_succ]
    have := big.2 (m + 1) (Nat.succ_lt_succ hm)
    rw [e] at this
    exact this

/-- A source which is not revealed any more does not matter. -/
lemma run_update {i : I} (b : β) : ∀ (N : ℕ) (σ : Strategy I β) (R : Finset I), Fresh R σ →
    i ∈ R → ∀ (x y : I → β) (F : Finset I), run N σ (update x i b) y F = run N σ x y F
  | 0, _, _, _, _, _, _, _ => rfl
  | N + 1, σ, R, h, hi, x, y, F => by
    have ne : σ.src ≠ i := fun e => h.src (e ▸ hi)
    simp only [run, update_of_ne ne]
    exact run_update b N _ _ (h.tail _) (Finset.mem_insert_of_mem hi) _ _ _

/-- A written place keeps its content, whatever it is. -/
lemma run_written {t : I} (b : β) : ∀ (N : ℕ) (σ : Strategy I β) (x y : I → β) (F : Finset I),
    t ∈ F → (run N σ x (update y t b) F).1 = update (run N σ x y F).1 t b ∧
      t ∈ (run N σ x y F).2
  | 0, _, _, _, _, h => ⟨rfl, h⟩
  | N + 1, σ, x, y, F, h => by
    simp only [run]
    rcases ht : σ.tgt with _ | s
    · exact run_written b N _ x y F h
    by_cases hs : s ∈ F
    · simp only [write, if_pos hs]
      exact run_written b N _ x y F h
    · have ne : s ≠ t := fun e => hs (e ▸ h)
      simp only [write, if_neg hs]
      rw [update_comm ne.symm]
      exact run_written b N _ x _ _ (Finset.mem_insert_of_mem h)

/-! ### Measurability -/

lemma measurable_run [Countable I] : ∀ (N : ℕ) {α : Type (max u v)} [MeasurableSpace α]
    (σ : α → Strategy I β), (∀ (n : ℕ) (s : I × Option I),
      MeasurableSet {p : α × (Fin n → β) | σ p.1 n p.2 = s}) →
    ∀ (F : Finset I) {x y : α → I → β}, Measurable x → Measurable y →
      Measurable fun a => (run N (σ a) (x a) (y a) F).1
  | 0, _, _, _, _, _, _, _, _, hy => hy
  | N + 1, α, _, σ, hσ, F, x, y, hx, hy => by
    classical
    have part : ∀ s : I × Option I, MeasurableSet {a | σ a 0 Fin.elim0 = s} := by
      intro s
      exact (hσ 0 s).preimage (measurable_id.prodMk (measurable_const (a := Fin.elim0)))
    set g : I × Option I → α → I → β := fun s a =>
      (run N ((σ a).tail (x a s.1)) (x a) (write s.2 (x a s.1) (y a) F).1
        (write s.2 (x a s.1) (y a) F).2).1 with hg
    have gm : ∀ s, Measurable (g s) := by
      intro s
      have xs : Measurable fun a => x a s.1 := (measurable_pi_apply s.1).comp hx
      have tail : ∀ (n : ℕ) (r : I × Option I), MeasurableSet
          {p : α × (Fin n → β) | (σ p.1).tail (x p.1 s.1) n p.2 = r} := by
        intro n r
        have m : Measurable fun p : α × (Fin n → β) =>
            (p.1, (Fin.cons (x p.1 s.1) p.2 : Fin (n + 1) → β)) := by
          refine measurable_fst.prodMk (measurable_pi_iff.2 fun i => ?_)
          refine Fin.cases ?_ (fun i => ?_) i
          · exact xs.comp measurable_fst
          · exact (measurable_pi_apply i).comp measurable_snd
        exact (hσ (n + 1) r).preimage m
      have step : ∀ (G : Finset I) (y' : α → I → β), Measurable y' →
          Measurable fun a => (run N ((σ a).tail (x a s.1)) (x a) (y' a) G).1 :=
        fun G y' hy' => measurable_run N (fun a => (σ a).tail (x a s.1)) tail G hx hy'
      rcases s with ⟨i, _ | t⟩
      · exact step F y hy
      by_cases ht : t ∈ F
      · have e : g (i, some t) = fun a => (run N ((σ a).tail (x a i)) (x a) (y a) F).1 := by
          funext a
          simp only [hg, write, if_pos ht]
        rw [e]
        exact step F y hy
      · have e : g (i, some t) = fun a =>
            (run N ((σ a).tail (x a i)) (x a) (update (y a) t (x a i)) (insert t F)).1 := by
          funext a
          simp only [hg, write, if_neg ht]
        rw [e]
        refine step _ _ (measurable_pi_iff.2 fun k => ?_)
        by_cases hk : k = t
        · subst hk
          simpa only [update_self] using xs
        · simp only [update_of_ne hk]
          exact (measurable_pi_apply k).comp hy
    have e : (fun a => (run (N + 1) (σ a) (x a) (y a) F).1) = fun a => g (σ a 0 Fin.elim0) a :=
      rfl
    rw [e]
    refine measurable_of_countable_partition part gm
where
  measurable_of_countable_partition {α : Type (max u v)} [MeasurableSpace α]
      {k : α → I × Option I} {g : I × Option I → α → I → β}
      (hk : ∀ s, MeasurableSet {a | k a = s}) (hg : ∀ s, Measurable (g s)) :
      Measurable fun a => g (k a) a := by
    intro A hA
    have e : (fun a => g (k a) a) ⁻¹' A = ⋃ s, {a | k a = s} ∩ g s ⁻¹' A := by
      ext a
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun h => ⟨k a, rfl, h⟩, fun ⟨s, hs, h⟩ => hs ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun s => (hk s).inter (hg s hA)

/-! ### The law -/

/-- One coordinate of a product may be drawn again. -/
lemma map_update (ρ : I → Measure β) [∀ i, IsProbabilityMeasure (ρ i)] (i : I) :
    ((ρ i).prod (Measure.infinitePi ρ)).map (fun p => update p.2 i p.1)
      = Measure.infinitePi ρ := by
  have m : Measurable fun p : β × (I → β) => update p.2 i p.1 := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa only [update_self] using measurable_fst
    · simp only [update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet fun k hk => ht k hk)]
  by_cases hi : i ∈ s
  · have e : (fun p : β × (I → β) => update p.2 i p.1) ⁻¹' Set.pi s t
        = t i ×ˢ Set.pi (s.erase i) t := by
      ext p
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨by simpa using h i hi, fun k hk => ?_⟩
        simpa [update_of_ne hk.1] using h k hk.2
      · rintro ⟨h1, h2⟩ k hk
        by_cases e : k = i
        · subst e
          simpa using h1
        · rw [update_of_ne e]
          exact h2 k ⟨e, hk⟩
    rw [e, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun k hk => ht k (Finset.mem_of_mem_erase hk)),
      Finset.mul_prod_erase s (fun k => ρ k (t k)) hi]
  · have e : (fun p : β × (I → β) => update p.2 i p.1) ⁻¹' Set.pi s t
        = univ ×ˢ Set.pi s t := by
      ext p
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, true_and]
      refine forall₂_congr fun k hk => ?_
      rw [update_of_ne fun (e : k = i) => hi (e ▸ hk)]
    rw [e, Measure.prod_prod, measure_univ, one_mul, Measure.infinitePi_pi _ (fun k hk => ht k hk)]

lemma lintegral_resample (ρ : I → Measure β) [∀ i, IsProbabilityMeasure (ρ i)] (i : I)
    {f : (I → β) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.infinitePi ρ
      = ∫⁻ b, ∫⁻ x, f (update x i b) ∂Measure.infinitePi ρ ∂ρ i := by
  have m : Measurable fun p : β × (I → β) => update p.2 i p.1 := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa only [update_self] using measurable_fst
    · simp only [update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_snd
  conv_lhs => rw [← map_update ρ i]
  rw [lintegral_map hf m,
    lintegral_prod (fun p : β × (I → β) => f (update p.2 i p.1)) (hf.comp m).aemeasurable]

variable [Countable I] (ν : Measure β) [IsProbabilityMeasure ν]
  (ρ : I → Measure β) [∀ i, IsProbabilityMeasure (ρ i)]

/-- Whenever the content of a source goes to a place of `J`, the source has the law `ν`. -/
def Feeds (J : Set I) (σ : Strategy I β) : Prop :=
  ∀ (n : ℕ) (h : Fin n → β) (t : I), (σ n h).2 = some t → t ∈ J → ρ (σ n h).1 = ν

/-- **After finitely many steps the places of `J` hold independent contents of law `ν`.** -/
lemma lintegral_run (J : Set I) {G : (I → β) → ℝ≥0∞} (hG : Measurable G)
    (hJ : ∀ y y' : I → β, (∀ j ∈ J, y j = y' j) → G y = G y') :
    ∀ (N : ℕ) (σ : Strategy I β), (∀ (n : ℕ) (s : I × Option I),
        MeasurableSet {h : Fin n → β | σ n h = s}) →
      ∀ (R : Finset I), Fresh R σ → Feeds ν ρ J σ → ∀ F : Finset I,
        ∫⁻ x, ∫⁻ z, G (run N σ x z F).1 ∂Measure.infinitePi (fun _ : I => ν)
            ∂Measure.infinitePi ρ
          = ∫⁻ z, G z ∂Measure.infinitePi (fun _ : I => ν)
  | 0, σ, _, _, _, _, _ => by
    simp only [run, lintegral_const, measure_univ, mul_one]
  | N + 1, σ, hσ, R, fresh, feeds, F => by
    set μ := Measure.infinitePi (fun _ : I => ν) with hμ
    set μρ := Measure.infinitePi ρ with hμρ
    -- the later strategies, jointly measurable in the first content
    have tailm : ∀ (n : ℕ) (s : I × Option I),
        MeasurableSet {p : β × (Fin n → β) | σ.tail p.1 n p.2 = s} := by
      intro n s
      have m : Measurable fun p : β × (Fin n → β) =>
          (Fin.cons p.1 p.2 : Fin (n + 1) → β) := by
        refine measurable_pi_iff.2 fun i => ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · exact measurable_fst
        · exact (measurable_pi_apply i).comp measurable_snd
      exact (hσ (n + 1) s).preimage m
    have jm : ∀ (M : ℕ) (τ : Strategy I β), (∀ (n : ℕ) (s : I × Option I),
          MeasurableSet {h : Fin n → β | τ n h = s}) → ∀ G' : Finset I,
        Measurable fun p : (I → β) × (I → β) => G (run M τ p.1 p.2 G').1 := by
      intro M τ hτ G'
      refine hG.comp ?_
      have := measurable_run M (I := I) (β := β)
        (α := ULift.{u} ((I → β) × (I → β))) (fun _ => τ)
        (fun n s => (hτ n s).preimage measurable_snd) G'
        (x := fun a => a.down.1) (y := fun a => a.down.2)
        (measurable_fst.comp measurable_down) (measurable_snd.comp measurable_down)
      exact this.comp measurable_up
    have one : ∀ b : β, ∀ (n : ℕ) (s : I × Option I),
        MeasurableSet {h : Fin n → β | σ.tail b n h = s} := by
      intro b n s
      exact (tailm n s).preimage (measurable_const.prodMk measurable_id)
    set i := σ.src with hi
    set w : β → (I → β) → (I → β) := fun b z => (write σ.tgt b z F).1 with hw
    obtain ⟨F', hF'⟩ : ∃ F' : Finset I, F' = match σ.tgt with
        | none => F
        | some t => if t ∈ F then F else insert t F := ⟨_, rfl⟩
    have F'eq : ∀ (b : β) (z : I → β), (write σ.tgt b z F).2 = F' := by
      intro b z
      rw [hF']
      rcases σ.tgt with _ | t
      · rfl
      · simp only [write]
        split <;> rfl
    have step : ∀ x z, (run (N + 1) σ x z F).1 = (run N (σ.tail (x i)) x (w (x i) z) F').1 := by
      intro x z
      simp only [run, F'eq]
      rfl
    -- reveal the first content
    have reveal : ∫⁻ x, ∫⁻ z, G (run (N + 1) σ x z F).1 ∂μ ∂μρ
        = ∫⁻ b, ∫⁻ x, ∫⁻ z, G (run N (σ.tail b) x (w b z) F').1 ∂μ ∂μρ ∂ρ i := by
      have m : Measurable fun x => ∫⁻ z, G (run (N + 1) σ x z F).1 ∂μ :=
        (jm (N + 1) σ hσ F).lintegral_prod_right'
      rw [hμρ, lintegral_resample ρ i m]
      refine lintegral_congr fun b => lintegral_congr fun x => lintegral_congr fun z => ?_
      rw [step, update_self, run_update b N _ _ (fresh.tail b) (Finset.mem_insert_self _ _)]
    have ih : ∀ b, ∫⁻ x, ∫⁻ z, G (run N (σ.tail b) x z F').1 ∂μ ∂μρ = ∫⁻ z, G z ∂μ :=
      fun b => lintegral_run J hG hJ N (σ.tail b) (one b) _ (fresh.tail b)
        (fun n h t e ht => feeds (n + 1) (Fin.cons b h) t e ht) F'
    -- the written place
    have written : ∀ t : I, σ.tgt = some t → t ∉ F → ∀ b,
        ∫⁻ x, ∫⁻ z, G (run N (σ.tail b) x (w b z) F').1 ∂μ ∂μρ
          = ∫⁻ z, G (update z t b) ∂μ := by
      intro t ht tF b
      have ew : ∀ z, w b z = update z t b := by
        intro z
        simp only [hw, ht, write, if_neg tF]
      have tF' : t ∈ F' := by
        rw [← F'eq b (fun _ => b), ht]
        simp only [write, if_neg tF]
        exact Finset.mem_insert_self _ _
      have um : Measurable fun z : I → β => update z t b := by
        refine measurable_pi_iff.2 fun k => ?_
        by_cases hk : k = t
        · subst hk
          simp only [update_self]
          exact measurable_const
        · simp only [update_of_ne hk]
          exact measurable_pi_apply k
      have e : ∀ x z, (run N (σ.tail b) x (w b z) F').1
          = update (run N (σ.tail b) x z F').1 t b := by
        intro x z
        rw [ew]
        exact (run_written b N _ x z F' tF').1
      simp only [e]
      have := lintegral_run J (G := fun z => G (update z t b)) (hG.comp um)
        (fun y y' h => hJ _ _ fun j hj => by
          by_cases hk : j = t
          · subst hk
            simp
          · rw [update_of_ne hk, update_of_ne hk]
            exact h j hj)
        N (σ.tail b) (one b) _ (fresh.tail b)
        (fun n h s e hs => feeds (n + 1) (Fin.cons b h) s e hs) F'
      exact this
    rw [reveal]
    by_cases case : ∃ t, σ.tgt = some t ∧ t ∉ F
    · obtain ⟨t, ht, tF⟩ := case
      rw [lintegral_congr (written t ht tF)]
      by_cases tJ : t ∈ J
      · have e : ρ i = ν := feeds 0 Fin.elim0 t ht tJ
        rw [e]
        exact (lintegral_resample (fun _ : I => ν) t hG).symm
      · have e : ∀ b z, G (update z t b) = G z := fun b z =>
          hJ _ _ fun j hj => update_of_ne (fun (c : j = t) => tJ (c ▸ hj)) _ _
        simp only [e, lintegral_const, measure_univ, mul_one]
    · have ew : ∀ b z, w b z = z := by
        intro b z
        simp only [hw]
        rcases ht : σ.tgt with _ | t
        · rfl
        have tF : t ∈ F := by
          by_contra c
          exact case ⟨t, ht, c⟩
        simp only [write, if_pos tF]
      simp only [ew, ih, lintegral_const, measure_univ, mul_one]

/-! ### All steps -/

/-- The content of a place in the end. -/
noncomputable def final (σ : Strategy I β) (x z : I → β) (t : I) : β :=
  open Classical in
  if h : ∃ N, t ∈ (run N σ x z ∅).2 then (run (Nat.find h) σ x z ∅).1 t else z t

lemma run_add_one : ∀ (N : ℕ) (σ : Strategy I β) (x y : I → β) (F : Finset I) (t : I),
    t ∈ (run N σ x y F).2 → t ∈ (run (N + 1) σ x y F).2 ∧
      (run (N + 1) σ x y F).1 t = (run N σ x y F).1 t := by
  intro N
  have keep : ∀ (M : ℕ) (σ : Strategy I β) (x y : I → β) (F : Finset I) (t : I), t ∈ F →
      t ∈ (run M σ x y F).2 ∧ (run M σ x y F).1 t = y t := by
    intro M
    induction M with
    | zero => exact fun _ _ _ _ _ h => ⟨h, rfl⟩
    | succ M ih =>
      intro σ x y F t h
      simp only [run]
      rcases ht : σ.tgt with _ | s
      · exact ih _ x y F t h
      by_cases hs : s ∈ F
      · simp only [write, if_pos hs]
        exact ih _ x y F t h
      · have ne : t ≠ s := fun e => hs (e ▸ h)
        simp only [write, if_neg hs]
        obtain ⟨a, b⟩ := ih (σ.tail (x σ.src)) x (update y s (x σ.src)) (insert s F) t
          (Finset.mem_insert_of_mem h)
        exact ⟨a, b.trans (update_of_ne ne _ _)⟩
  induction N with
  | zero =>
    intro σ x y F t h
    exact keep 1 σ x y F t h
  | succ N ih =>
    intro σ x y F t h
    exact ih _ x _ _ t h

lemma run_stable (σ : Strategy I β) (x z : I → β) (t : I) {N M : ℕ} (h : N ≤ M)
    (ht : t ∈ (run N σ x z ∅).2) :
    t ∈ (run M σ x z ∅).2 ∧ (run M σ x z ∅).1 t = (run N σ x z ∅).1 t := by
  induction M, h using Nat.le_induction with
  | base => exact ⟨ht, rfl⟩
  | succ M _ ih =>
    obtain ⟨a, b⟩ := run_add_one M σ x z ∅ t ih.1
    exact ⟨a, b.trans ih.2⟩

/-- A place which is not written holds its second content. -/
lemma run_unwritten : ∀ (N : ℕ) (σ : Strategy I β) (x y : I → β) (F : Finset I) (t : I),
    t ∉ (run N σ x y F).2 → (run N σ x y F).1 t = y t
  | 0, _, _, _, _, _, _ => rfl
  | N + 1, σ, x, y, F, t, h => by
    simp only [run] at h ⊢
    rw [run_unwritten N _ x _ _ t h]
    rcases ht : σ.tgt with _ | s
    · rfl
    by_cases hs : s ∈ F
    · simp only [write, if_pos hs]
    · simp only [write, if_neg hs]
      refine update_of_ne (fun (e : t = s) => h ?_) _ _
      have mem : t ∈ (write σ.tgt (x σ.src) y F).2 := by
        rw [ht]
        simp only [write, if_neg hs]
        exact e ▸ Finset.mem_insert_self _ _
      exact (run_written (x σ.src) N _ x _ _ mem).2

lemma eventually_run (σ : Strategy I β) (x z : I → β) (t : I) :
    ∀ᶠ N in atTop, (run N σ x z ∅).1 t = final σ x z t := by
  classical
  unfold final
  by_cases h : ∃ N, t ∈ (run N σ x z ∅).2
  · refine eventually_atTop.2 ⟨Nat.find h, fun N hN => ?_⟩
    rw [dif_pos h]
    exact (run_stable σ x z t hN (Nat.find_spec h)).2
  · refine Eventually.of_forall fun N => ?_
    rw [dif_neg h]
    exact run_unwritten N σ x z ∅ t fun c => h ⟨N, c⟩

/-- **The places of `J` hold independent contents of law `ν` in the end.** -/
theorem lintegral_final (J : Set I) (σ : Strategy I β) (hσ : ∀ (n : ℕ) (s : I × Option I),
      MeasurableSet {h : Fin n → β | σ n h = s}) (fresh : Fresh ∅ σ) (feeds : Feeds ν ρ J σ)
    (s : Finset I) (hs : ↑s ⊆ J) (A : I → Set β) (hA : ∀ i, MeasurableSet (A i)) :
    ∫⁻ x, ∫⁻ z, (Set.pi s A).indicator 1 (final σ x z) ∂Measure.infinitePi (fun _ : I => ν)
        ∂Measure.infinitePi ρ = ∏ i ∈ s, ν (A i) := by
  classical
  set μ := Measure.infinitePi (fun _ : I => ν) with hμ
  set μρ := Measure.infinitePi ρ with hμρ
  set G : (I → β) → ℝ≥0∞ := (Set.pi s A).indicator 1 with hG
  have Pm : MeasurableSet (Set.pi (s : Set I) A) :=
    MeasurableSet.pi s.countable_toSet fun i _ => hA i
  have Gm : Measurable G := measurable_one.indicator Pm
  have G1 : ∀ y, G y ≤ 1 := by
    intro y
    exact indicator_le_self' (fun _ _ => zero_le) y
  have GJ : ∀ y y' : I → β, (∀ j ∈ J, y j = y' j) → G y = G y' := by
    intro y y' h
    have e : y ∈ Set.pi (s : Set I) A ↔ y' ∈ Set.pi (s : Set I) A :=
      forall₂_congr fun j hj => by rw [h j (hs hj)]
    simp only [hG, indicator, e, Pi.one_apply]
  have jm : ∀ N, Measurable fun p : (I → β) × (I → β) => G (run N σ p.1 p.2 ∅).1 := by
    intro N
    refine Gm.comp ?_
    have := measurable_run N (I := I) (β := β)
      (α := ULift.{u} ((I → β) × (I → β))) (fun _ => σ)
      (fun n s => (hσ n s).preimage measurable_snd) ∅
      (x := fun a => a.down.1) (y := fun a => a.down.2)
      (measurable_fst.comp measurable_down) (measurable_snd.comp measurable_down)
    exact this.comp measurable_up
  have lim : ∀ x z, Tendsto (fun N => G (run N σ x z ∅).1) atTop (𝓝 (G (final σ x z))) := by
    intro x z
    refine tendsto_nhds_of_eventually_eq ?_
    have all : ∀ᶠ N in atTop, ∀ t ∈ s, (run N σ x z ∅).1 t = final σ x z t :=
      (s.eventually_all).2 fun t _ => eventually_run σ x z t
    filter_upwards [all] with N hN
    have e : (run N σ x z ∅).1 ∈ Set.pi (s : Set I) A ↔ final σ x z ∈ Set.pi (s : Set I) A :=
      forall₂_congr fun j hj => by rw [hN j hj]
    simp only [hG, indicator, e, Pi.one_apply]
  have inner : ∀ x, Tendsto (fun N => ∫⁻ z, G (run N σ x z ∅).1 ∂μ) atTop
      (𝓝 (∫⁻ z, G (final σ x z) ∂μ)) := by
    intro x
    exact tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun N => (jm N).comp measurable_prodMk_left) (fun N => Eventually.of_forall fun _ => G1 _)
      (by simp) (Eventually.of_forall fun z => lim x z)
  have outer : Tendsto (fun N => ∫⁻ x, ∫⁻ z, G (run N σ x z ∅).1 ∂μ ∂μρ) atTop
      (𝓝 (∫⁻ x, ∫⁻ z, G (final σ x z) ∂μ ∂μρ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun N => (jm N).lintegral_prod_right') (fun N => Eventually.of_forall fun x => ?_)
      (by simp) (Eventually.of_forall inner)
    refine (lintegral_mono fun z => G1 _).trans (le_of_eq ?_)
    simp
  have const : ∀ N, ∫⁻ x, ∫⁻ z, G (run N σ x z ∅).1 ∂μ ∂μρ = ∫⁻ z, G z ∂μ :=
    fun N => lintegral_run ν ρ J Gm GJ N σ hσ ∅ fresh feeds ∅
  simp only [const] at outer
  rw [← tendsto_nhds_unique tendsto_const_nhds outer, hG, lintegral_indicator_one Pm, hμ,
    Measure.infinitePi_pi _ (fun i _ => hA i)]

end Relabel
end ProximityRoutesKPZ
