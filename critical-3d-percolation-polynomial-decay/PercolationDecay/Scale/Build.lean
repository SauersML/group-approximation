/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Scale.Variance
public import PercolationDecay.Scale.Covering
public import PercolationDecay.Z3.Subunit
public import PercolationDecay.Path.Gadget

/-!
# Polynomial decay of the critical one-arm probability on the cubic lattice

A regular scale below which the arm probability does not decay polynomially
gives the two estimates that the block exploration needs, at a parameter
below the critical one. That exploration then percolates, a contradiction.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
open OAI OAI.CriticalZ3 PercolationDecay.Net

namespace PercolationDecay

/-- Either there are regular scales or the arm probability decays polynomially. -/
theorem regular_or_decay (q : Set.Icc (0 : ℝ) 1) (hq : 0 < (q : ℝ)) {ε : ℝ}
    (hε : 0 < ε) (L : ℕ) :
    (∃ m, Regular q ε L m) ∨
      ∃ C α : ℝ, 0 < α ∧ ∀ n : ℕ, 1 ≤ n → arm_prob q n ≤ C * (n : ℝ) ^ (-α) := by
  have pos : ∀ n, 0 < arm_prob q n :=
    fun n => lt_of_lt_of_le (pow_pos hq _) (pow_le_arm_prob q _)
  set f : ℕ → ℝ := fun j => -Real.logb 2 (arm_prob q (2 ^ j)) with hf
  have mono : Monotone f := by
    intro i j hij
    refine neg_le_neg (Real.logb_le_logb_of_le one_lt_two (pos _) ?_)
    exact arm_prob_antitone q (Nat.pow_le_pow_right (by norm_num) hij)
  have eq : ∀ j, arm_prob q (2 ^ j) = (2 : ℝ) ^ (-f j) := by
    intro j
    simp only [hf, neg_neg]
    rw [Real.rpow_logb two_pos (by norm_num) (pos _)]
  have f0 : 0 ≤ f 0 :=
    neg_nonneg.2 (Real.logb_nonpos one_lt_two (pos _).le (arm_prob_le_one q _))
  by_cases h : ∀ J0, ∃ J ≥ J0, f J < ε / 48 * J
  · left
    obtain ⟨J, hJ, small⟩ := h (max (3 * L) 6)
    have J6 : 6 ≤ J := le_trans (le_max_right _ _) hJ
    have J3 : 3 * L ≤ J := le_trans (le_max_left _ _) hJ
    have J6' : (6 : ℝ) ≤ J := by exact_mod_cast J6
    have hyp : 12 * (f J - f 0) < ε * (J - 3) := by
      have := mul_le_mul_of_nonneg_left J6' hε.le
      nlinarith
    obtain ⟨m, m1, m2, reg⟩ := good_scale mono hε hyp
    refine ⟨m, by omega, fun i hi => ?_⟩
    have := reg i (by omega)
    rw [abs_le] at this
    constructor
    · rw [eq i, eq m, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [this.1])
    · rw [eq i, eq m, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [this.2])
  · right
    push Not at h
    obtain ⟨J0, hJ0⟩ := h
    set α := ε / 48 with hα
    have α0 : 0 < α := by positivity
    refine ⟨(2 : ℝ) ^ (α * (J0 + 1)), α, α0, fun n hn => ?_⟩
    set J := Nat.log 2 n with hJ
    have low : 2 ^ J ≤ n := Nat.pow_log_le_self 2 (by omega)
    have high : n < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have npos : (0 : ℝ) < n := by exact_mod_cast hn
    have pw : (2 : ℝ) ^ (-(α * (J + 1))) ≤ (n : ℝ) ^ (-α) := by
      have : (n : ℝ) ≤ (2 : ℝ) ^ ((J : ℝ) + 1) := by
        rw [show ((J : ℝ) + 1) = ((J + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        exact_mod_cast high.le
      have := Real.rpow_le_rpow_of_nonpos npos this (neg_nonpos.2 α0.le)
      rw [← Real.rpow_mul zero_le_two] at this
      refine le_trans (le_of_eq ?_) this
      congr 1
      ring
    have bound : (2 : ℝ) ^ (α * ((J0 : ℝ) - J)) ≤ (2 : ℝ) ^ (α * (J0 + 1))
        * (n : ℝ) ^ (-α) := by
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left pw (Real.rpow_nonneg zero_le_two _))
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    refine le_trans ?_ bound
    by_cases c : J0 ≤ J
    · refine (arm_prob_antitone q low).trans ?_
      rw [eq J]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have := hJ0 J c
      have := mul_nonneg α0.le (Nat.cast_nonneg (α := ℝ) J0)
      nlinarith
    · refine (arm_prob_le_one q n).trans (Real.one_le_rpow one_le_two ?_)
      have : (J : ℝ) ≤ J0 := by exact_mod_cast (by omega : J ≤ J0)
      exact mul_nonneg α0.le (by linarith)

theorem card_bonds_le (x : Vertex) {h H : ℕ} (hH : h ≤ H) :
    (bonds x h).card ≤ (bonds 0 H).card := by
  have sub : bonds x h ⊆ (bonds 0 H).image fun e => (e.1 + x, e.2) := by
    intro e he
    rw [bonds, mem_internalBonds] at he
    have mem : ∀ y, y ∈ cube x h → y - x ∈ cube 0 H := by
      intro y hy
      rw [mem_cube] at hy ⊢
      intro i
      have := hy i
      simp only [Pi.sub_apply, Pi.zero_apply]
      omega
    refine mem_image.2 ⟨(e.1 - x, e.2), ?_, by simp⟩
    rw [bonds, mem_internalBonds]
    refine ⟨mem _ he.1, ?_⟩
    have : step (e.1 - x) e.2 = step e.1 e.2 - x := by
      funext i
      simp only [step, Pi.sub_apply]
      ring
    rw [this]
    exact mem _ he.2
  exact (card_le_card sub).trans card_image_le

/-- The distance from a point to a box. -/
def boxDist (B : Box) (y : Vertex) : ℕ :=
  univ.sup fun i => (max (B.lower i - y i) (y i - B.upper i)).toNat

theorem boxDist_le_iff (B : Box) (y : Vertex) (n : ℕ) :
    boxDist B y ≤ n ↔ (B.expand n).Contains y := by
  rw [boxDist, Finset.sup_le_iff]
  simp only [mem_univ, true_implies, Box.Contains, Box.expand]
  exact forall_congr' fun i => by omega

theorem boxDist_le_add (B : Box) (a b : Vertex) :
    boxDist B a ≤ boxDist B b + dist a b := by
  refine Finset.sup_le fun i _ => ?_
  have h1 : (max (B.lower i - b i) (b i - B.upper i)).toNat ≤ boxDist B b :=
    le_sup (f := fun i => (max (B.lower i - b i) (b i - B.upper i)).toNat) (mem_univ i)
  have h2 := le_dist a b i
  omega

theorem exists_value {α : Type*} (d : α → ℕ) (R : α → α → Prop)
    (hR : ∀ a b, R a b → d a ≤ d b + 1) (k : ℕ) :
    ∀ (a : α) (t : List α), (a :: t).IsChain R → k ≤ d a →
      (∃ w ∈ a :: t, d w ≤ k) → ∃ v ∈ a :: t, d v = k := by
  intro a t
  induction t generalizing a with
  | nil =>
    intro _ ha ⟨w, hw, wk⟩
    rw [List.mem_singleton] at hw
    exact ⟨a, List.mem_singleton_self _, le_antisymm (hw ▸ wk) ha⟩
  | cons b t ih =>
    intro c ha ⟨w, hw, wk⟩
    by_cases e : d a = k
    · exact ⟨a, List.mem_cons_self, e⟩
    rw [List.isChain_cons_cons] at c
    have wt : w ∈ b :: t := by
      rcases List.mem_cons.1 hw with h | h
      · rw [h] at wk; omega
      · exact h
    have := hR a b c.1
    obtain ⟨v, hv, vk⟩ := ih b c.2 (by omega) ⟨w, wt, wk⟩
    exact ⟨v, List.mem_cons_of_mem _ hv, vk⟩

/-- A regular scale gives the data of the block exploration below `q`. -/
theorem scale_data (q₀ : Set.Icc (0 : ℝ) 1) (hq : 0 < (q₀ : ℝ))
    (H : ∀ ε > (0 : ℝ), ∀ L, ∃ m, Regular q₀ ε L m) :
    ∃ sc : ScaleData .bond, sc.p = q₀ := by
  obtain ⟨δ, η, hδ, hη, budget⟩ := CriticalScales.error_budgets
    CriticalScales.contourError_pos
    (CriticalScales.contourError_lt_half.trans (by norm_num))
  set μ := min δ η with hμ
  have μ0 : 0 < μ := lt_min hδ.1 hη.1
  have μ1 : μ < 1 := lt_of_le_of_lt (min_le_left _ _) hδ.2
  set δ1 := (μ / 2) ^ 3 / 2 with hδ1
  have δ10 : 0 < δ1 := div_pos (pow_pos (half_pos μ0) 3) two_pos
  have δ1μ : δ1 ≤ μ / 4 := by
    have : (μ / 2) ^ 3 ≤ μ / 2 :=
      pow_le_of_le_one (by linarith) (by linarith) (by norm_num)
    rw [hδ1]
    linarith
  obtain ⟨ε, εpos, L, F⟩ := faces_reached q₀ hq δ10
  obtain ⟨m, reg⟩ := H ε εpos L
  obtain ⟨r300, faces⟩ := F m reg
  set r := 2 ^ m with hr
  set R := r / 300 with hR
  set N0 := (bonds 0 (10 * r)).card with hN0
  set M : ℝ := ((R : ℝ) + 1) * N0 with hM
  have M0 : 0 ≤ M := by positivity
  set τ := min ((q₀ : ℝ) / 2) (δ1 / (2 * M + 2)) with hτ
  have τ0 : 0 < τ := lt_min (half_pos hq) (div_pos δ10 (by linarith))
  have τq : τ ≤ q₀ / 2 := min_le_left _ _
  have Mτ : M * τ ≤ δ1 / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right _ _ : τ ≤ δ1 / (2 * M + 2)) M0
    refine this.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  let q : Set.Icc (0 : ℝ) 1 := ⟨q₀ - τ, by linarith, by linarith [q₀.2.2]⟩
  have qv : (q : ℝ) = q₀ - τ := rfl
  have shift : ∀ (J : Finset Bond) (A : Set BondConfig), Det J A → (J.card : ℝ) ≤ M →
      Pr q A ≤ Pr q₀ A + δ1 / 2 := by
    intro J A hA hJ
    have := law_lipschitz J q q₀ A hA
    have e : |(q : ℝ) - q₀| = τ := by
      rw [qv, sub_sub_cancel_left, abs_neg, abs_of_pos τ0]
    rw [e] at this
    exact this.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right hJ τ0.le).trans Mτ))
  have root : ∀ (c : Vertex) (f : FaceIndex),
      1 - δ < (ProductCylinder.law (fun _ : Model.bond.Bit => q)).real
        (Model.SeedReaches .bond c (4 * r) (10 * r) (QuarterFace c (10 * r) f)) := by
    intro c f
    rw [Model.seedReaches_bond]
    change 1 - δ < Pr q (bondSeedReaches c (4 * r) (10 * r) (QuarterFace c (10 * r) f))
    set A := bondSeedReaches c (4 * r) (10 * r) (QuarterFace c (10 * r) f) with hA
    have detA : Det (bonds c (10 * r)) A :=
      bondSeedReaches_determined c (4 * r) (10 * r) _
    set l : Fin 3 := f.1 + 1 with hl
    have lf : l ≠ f.1 := by
      rw [hl]
      generalize f.1 = j
      revert j
      decide
    let x : Fin (R + 1) → Vertex := fun k i =>
      c i + (if f.2 i then 1 else -1) *
        ((2 * r : ℕ) - (if i = l then (k.val : ℤ) else 0))
    have kR : ∀ k : Fin (R + 1), k.val ≤ r := fun k => by
      have := k.isLt
      omega
    have xc : ∀ k i, (f.2 i = true → c i + (2 * r : ℕ) - (if i = l then (k.val : ℤ) else 0)
          = x k i) ∧ (f.2 i = false → c i - (2 * r : ℕ)
          + (if i = l then (k.val : ℤ) else 0) = x k i) := by
      intro k i
      constructor
      · intro h
        simp only [x, h, if_true]
        ring
      · intro h
        simp only [x, h, Bool.false_eq_true, if_false]
        ring
    have near : ∀ k i, (x k i - c i).natAbs ≤ 2 * r := by
      intro k i
      have := kR k
      have := xc k i
      cases hf : f.2 i
      · have := (xc k i).2 hf
        split_ifs at this <;> omega
      · have := (xc k i).1 hf
        split_ifs at this <;> omega
    have sep : ∀ i j : Fin (R + 1), Nat.dist i j ≤ dist (x i) (x j) := by
      intro i j
      have := le_dist (x i) (x j) l
      have e : (x i l - x j l).natAbs = Nat.dist i j := by
        have a := xc i l
        have b := xc j l
        simp only [if_true] at a b
        unfold Nat.dist
        cases hf : f.2 l
        · have := a.2 hf
          have := b.2 hf
          omega
        · have := a.1 hf
          have := b.1 hf
          omega
      omega
    have small := faces x (fun _ => 8 * r)
      (fun k => Auto.ofSigned (faceSymmetry (x k) f))
      (fun k => faceSymmetry_zero (x k) f) sep (fun _ => by omega)
    have sub : Aᶜ ⊆ ⋂ k, (reach (x k) (8 * r)
        ((Auto.ofSigned (faceSymmetry (x k) f)).v ''
          QuarterFace 0 (8 * r) canonicalFace))ᶜ := by
      intro ω hω
      refine Set.mem_iInter.2 fun k hk => hω ?_
      obtain ⟨y, hy, path⟩ := mem_reach.1 hk
      have img : (Auto.ofSigned (faceSymmetry (x k) f)).v ''
          QuarterFace 0 (8 * r) canonicalFace = QuarterFace (x k) (8 * r) f := by
        change (faceSymmetry (x k) f).vertex '' _ = _
        rw [← quarterFace_preimage (x k) (8 * r) f, Set.image_preimage_eq]
        exact (faceSymmetry (x k) f).vertex.surjective
      rw [img] at hy
      have cubes : cube (x k) (8 * r) ⊆ cube c (10 * r) := by
        intro z hz
        rw [mem_cube] at hz ⊢
        intro i
        have := hz i
        have := near k i
        omega
      refine ⟨x k, ?_, y, ?_, ?_⟩
      · rw [mem_cube]
        intro i
        have := near k i
        omega
      · have kr := kR k
        have klt : k.val ≤ 2 * r := by omega
        refine ⟨?_, fun i hi => ?_⟩
        · have h1 := hy.1
          have h2 := xc k f.1
          rw [if_neg (Ne.symm lf)] at h2
          cases hf : f.2 f.1
          · rw [hf] at h1
            have := h2.2 hf
            simp only [Bool.false_eq_true, if_false] at h1 ⊢
            omega
          · rw [hf] at h1
            have := h2.1 hf
            simp only [if_true] at h1 ⊢
            omega
        · have h1 := hy.2 i hi
          have h2 := xc k i
          cases hf : f.2 i
          · rw [hf] at h1
            have := h2.2 hf
            simp only [Bool.false_eq_true, if_false] at h1 ⊢
            split_ifs at this <;> omega
          · rw [hf] at h1
            have := h2.1 hf
            simp only [if_true] at h1 ⊢
            split_ifs at this <;> omega
      · exact Relation.ReflTransGen.mono
          (fun a b s => ⟨cubes s.1, cubes s.2.1, s.2.2⟩) _ _ path
    have c0 : Pr q₀ Aᶜ ≤ δ1 := (measureReal_mono sub).trans small
    have card : ((bonds c (10 * r)).card : ℝ) ≤ M := by
      have : (bonds c (10 * r)).card ≤ N0 := card_bonds_le c le_rfl
      have : ((bonds c (10 * r)).card : ℝ) ≤ N0 := by exact_mod_cast this
      refine this.trans ?_
      rw [hM]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by have := Nat.cast_nonneg (α := ℝ) R; linarith)
    have c1 := shift _ _ detA.compl card
    have compl : Pr q Aᶜ = 1 - Pr q A :=
      probReal_compl_eq_one_sub detA.measurable
    have := min_le_left δ η
    linarith
  have extension : ∀ (G : LatticeGraph) (pp : Model.bond.Bit → Set.Icc (0 : ℝ) 1)
      (D : Set Vertex), G.ContainsSet D → Model.bond.UniformOn pp q D →
      ∀ o : G.Node, o.1 ∉ D → ∀ (B : Box) (T : Set Vertex),
      (∀ x, (B.expand R).Contains x → x ∈ D) →
      (∀ u, (B.expand R).Contains u → ∃ n ∈ ({2 * r, 2 * r + 1, 10 * r} : Finset ℕ),
        ∃ S : SignedSymmetry, ∃ c : Vertex, ∃ f : FaceIndex, S.vertex c = u ∧
        (∀ x ∈ cube u n, x ∈ D) ∧ S.vertex '' QuarterFace c n f ⊆ T) →
      (ProductCylinder.law pp).real {ω | G.Meets .bond ω o {x | B.Contains x} ∧
        ¬ G.Meets .bond ω o T} < η := by
    intro G pp D hG hp o ho B T hB hI
    let ends : G.edges → G.Node × G.Node := fun e =>
      (⟨e.1.1, G.left_mem e.1 e.2⟩, ⟨step e.1.1 e.1.2, G.right_mem e.1 e.2⟩)
    set p : G.edges → ℝ := fun e => (pp e.1 : ℝ) with hpdef
    have pprob : IsProb p := fun e => (pp e.1).2
    have adj : ∀ (ξ : G.edges → Bool) (a b : G.Node),
        Adj ends ξ a b ↔ G.BondAdj (ProductCylinder.extend G.edges ξ) a b := by
      intro ξ a b
      constructor
      · rintro ⟨e, he, h⟩
        refine ⟨e.1, e.2, ?_, by simp [ProductCylinder.extend, e.2, he]⟩
        rcases h with h | h <;> simp only [ends, Prod.mk.injEq] at h <;>
          obtain ⟨h1, h2⟩ := h
        · exact Or.inl ⟨(congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩
        · exact Or.inr ⟨(congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩
      · rintro ⟨e, he, h, ho'⟩
        refine ⟨⟨e, he⟩, by simpa [ProductCylinder.extend, he] using ho', ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm))
        · exact Or.inr (Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm))
    have conn : ∀ (ξ : G.edges → Bool) (a b : G.Node),
        Conn ends ξ a b ↔ G.BondConn (ProductCylinder.extend G.edges ξ) a b := by
      intro ξ a b
      have : Adj ends ξ = G.BondAdj (ProductCylinder.extend G.edges ξ) := by
        funext u v
        exact propext (adj ξ u v)
      unfold Conn LatticeGraph.BondConn
      rw [this]
    set A : Set G.Node := {y | B.Contains y.1} with hA
    set T' : Set G.Node := {y | y.1 ∈ T} with hT'
    have event : (ProductCylinder.law pp).real
          {ω | G.Meets .bond ω o {x | B.Contains x} ∧ ¬ G.Meets .bond ω o T}
        = ex p (fun ξ => ind ((∃ a ∈ A, Conn ends ξ o a)
            ∧ ¬ ∃ t ∈ T', Conn ends ξ o t)) := by
      rw [law_eq_ex G.edges pp]
      swap
      · intro ω ω' e
        have a : G.Meets .bond ω' o {x | B.Contains x}
            = G.Meets .bond ω o {x | B.Contains x} :=
          G.meets_determined .bond o _ ω ω' e
        have b : G.Meets .bond ω' o T = G.Meets .bond ω o T :=
          G.meets_determined .bond o _ ω ω' e
        simp only [Set.mem_ofPred_eq, a, b]
      refine ex_congr fun ξ _ => congrArg ind (propext ?_)
      simp only [Set.mem_ofPred_eq, conn]
      exact Iff.rfl
    have path : ∀ l : List G.Node, l.head? = some o → (∃ a ∈ A, a ∈ l) →
        l.IsChain (fun a b => a = b ∨ SAdj ends a b) →
        ex p (fun ξ => ind (∀ v ∈ l, ¬ ∃ t ∈ T', Conn ends ξ t v)) ≤ (η / 2) ^ 3 := by
      intro l head ⟨a, ha, al⟩ chain
      obtain ⟨t, rfl⟩ : ∃ t, l = o :: t := by
        cases l with
        | nil => simp at head
        | cons b t =>
          rw [List.head?_cons, Option.some.injEq] at head
          exact ⟨t, by rw [head]⟩
      have far : R < boxDist B o.1 := by
        by_contra h
        exact ho (hB _ ((boxDist_le_iff B o.1 R).1 (not_lt.1 h)))
      have stepd : ∀ u v : G.Node, (u = v ∨ SAdj ends u v) →
          boxDist B u.1 ≤ boxDist B v.1 + 1 := by
        intro u v h
        have d1 : dist u.1 v.1 ≤ 1 := by
          rcases h with rfl | ⟨e, h⟩
          · rw [dist_self]; omega
          have nb : NearestNeighbor e.1.1 (step e.1.1 e.1.2) := ⟨e.1.2, Or.inl rfl⟩
          rcases h with h | h <;> simp only [ends, Prod.mk.injEq] at h <;>
            obtain ⟨h1, h2⟩ := h <;> rw [← h1, ← h2]
          · exact dist_neighbor nb
          · rw [dist_comm]; exact dist_neighbor nb
        exact (boxDist_le_add B u.1 v.1).trans (by omega)
      have a0 : boxDist B a.1 = 0 := by
        refine Nat.le_zero.1 ((boxDist_le_iff B a.1 0).2 ?_)
        intro i
        have := ha i
        simpa [Box.expand] using this
      have pick : ∀ k : Fin (R + 1), ∃ v ∈ o :: t, boxDist B v.1 = k.val := by
        intro k
        have := k.isLt
        exact exists_value (fun v : G.Node => boxDist B v.1) _ stepd k.val o t chain
          (by omega) ⟨a, al, by omega⟩
      choose v vl vd using pick
      have vB : ∀ k, (B.expand R).Contains (v k).1 := by
        intro k
        refine (boxDist_le_iff B _ R).1 ?_
        have := vd k
        have := k.isLt
        omega
      choose n hn S c f Sc cubeD faceT using fun k => hI (v k).1 (vB k)
      have nr : ∀ k, 2 * r ≤ n k ∧ n k ≤ 10 * r := by
        intro k
        have := hn k
        simp only [mem_insert, mem_singleton] at this
        omega
      let Φ : Fin (R + 1) → Auto := fun k =>
        (Auto.ofSigned (faceSymmetry (c k) (f k))).trans (Auto.ofSigned (S k))
      have Φ0 : ∀ k, (Φ k).v 0 = (v k).1 := by
        intro k
        change (S k).vertex ((faceSymmetry (c k) (f k)).vertex 0) = _
        rw [faceSymmetry_zero, Sc]
      have sep : ∀ i j : Fin (R + 1), Nat.dist i j ≤ dist (v i).1 (v j).1 := by
        intro i j
        have a := boxDist_le_add B (v i).1 (v j).1
        have b := boxDist_le_add B (v j).1 (v i).1
        rw [dist_comm] at b
        rw [vd, vd] at a b
        unfold Nat.dist
        omega
      set Dk := ⋂ k, (reach (v k).1 (n k)
        ((Φ k).v '' QuarterFace 0 (n k) canonicalFace))ᶜ with hDk
      have small : Pr q₀ Dk ≤ δ1 := faces (fun k => (v k).1) n Φ Φ0 sep nr
      set J := univ.biUnion fun k => bonds (v k).1 (n k) with hJ
      have detD : Det J Dk := Det.iInter fun k =>
        ((det_reach _ _ _).mono (subset_biUnion_of_mem
          (fun k => bonds (v k).1 (n k)) (mem_univ k))).compl
      have inD : ∀ e ∈ J, Model.bond.Internal D e := by
        intro e he
        obtain ⟨k, _, he⟩ := mem_biUnion.1 he
        rw [bonds, mem_internalBonds] at he
        exact ⟨cubeD k _ he.1, cubeD k _ he.2⟩
      have JG : J ⊆ G.edges := fun e he => hG.2 e (inD e he).1 (inD e he).2
      have imp : ∀ ξ : G.edges → Bool,
          (∀ w ∈ o :: t, ¬ ∃ s ∈ T', Conn ends ξ s w) →
          ProductCylinder.extend G.edges ξ ∈ Dk := by
        intro ξ h
        refine Set.mem_iInter.2 fun k hk => h (v k) (vl k) ?_
        obtain ⟨y, hy, walk⟩ := mem_reach.1 hk
        have lift : ∀ z, Relation.ReflTransGen
              (Within (cube (v k).1 (n k))
                (BondOpen (ProductCylinder.extend G.edges ξ))) (v k).1 z →
            ∃ hz : z ∈ G.vertices, Conn ends ξ (v k) ⟨z, hz⟩ := by
          intro z hz
          induction hz with
          | refl => exact ⟨(v k).2, Conn.refl _ _ _⟩
          | @tail a' b' _ s ih =>
            obtain ⟨ha', c'⟩ := ih
            have hb' : b' ∈ G.vertices := hG.1 _ (cubeD k _ s.2.1)
            refine ⟨hb', c'.tail ((adj ξ _ _).2 ?_)⟩
            rcases s.2.2 with ⟨i, e, o'⟩ | ⟨i, e, o'⟩
            · exact ⟨(a', i), hG.2 _ (cubeD k _ s.1) (by rw [← e]; exact cubeD k _ s.2.1),
                Or.inl ⟨rfl, e⟩, o'⟩
            · exact ⟨(b', i), hG.2 _ (cubeD k _ s.2.1) (by rw [← e]; exact cubeD k _ s.1),
                Or.inr ⟨rfl, e⟩, o'⟩
        obtain ⟨hyG, c'⟩ := lift y walk
        have yT : y ∈ T := by
          refine faceT k ?_
          have img : (Φ k).v '' QuarterFace 0 (n k) canonicalFace
              = (S k).vertex '' QuarterFace (c k) (n k) (f k) := by
            have e : (faceSymmetry (c k) (f k)).vertex '' QuarterFace 0 (n k) canonicalFace
                = QuarterFace (c k) (n k) (f k) := by
              rw [← quarterFace_preimage (c k) (n k) (f k), Set.image_preimage_eq]
              exact (faceSymmetry (c k) (f k)).vertex.surjective
            rw [← e, Set.image_image]
            rfl
          rwa [img] at hy
        exact ⟨⟨y, hyG⟩, yT, c'.symm⟩
      have le : ex p (fun ξ => ind (∀ w ∈ o :: t, ¬ ∃ s ∈ T', Conn ends ξ s w))
          ≤ (ProductCylinder.law pp).real Dk := by
        rw [law_eq_ex G.edges pp Dk (detD.mono JG)]
        exact ex_mono pprob fun ξ _ => ind_mono (imp ξ)
      have same : (ProductCylinder.law pp).real Dk = Pr q Dk :=
        ProductCylinder.probability_congr_parameters J pp (fun _ => q)
          (fun e he => hp e (inD e he)) Dk (fun ω ω' e => propext (detD ω ω' e))
      have card : (J.card : ℝ) ≤ M := by
        have : J.card ≤ (R + 1) * N0 := by
          refine card_biUnion_le.trans ?_
          refine (sum_le_sum fun k _ => card_bonds_le (v k).1 (nr k).2).trans ?_
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hM]
        exact_mod_cast this
      have := shift J Dk detD card
      have μη : μ ≤ η := min_le_right _ _
      have cube3 : (μ / 2) ^ 3 ≤ (η / 2) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      have e : δ1 = (μ / 2) ^ 3 / 2 := hδ1
      have := pow_nonneg (show 0 ≤ μ / 2 by linarith) 3
      linarith
    rw [event]
    have main := comparison ends pprob o A T' (half_pos hη.1).le path
    refine lt_of_le_of_lt main ?_
    have le1 : ex p (fun ξ => ind (∃ a ∈ A, Conn ends ξ o a)) ≤ 1 :=
      (ex_mono pprob fun ξ _ => ind_le_one _).trans_eq (ex_const p 1)
    have := mul_le_mul_of_nonneg_left le1 (half_pos hη.1).le
    have := hη.1
    linarith
  exact ⟨{ p := q₀, q := q, q_pos := by rw [qv]; linarith, q_lt := by rw [qv]; linarith,
           δ := δ, η := η, δ_range := hδ, η_range := hη, failure_budget := budget,
           R := R, r := r, R_pos := by omega, large_r := by omega,
           root := root, extension := extension }, rfl⟩

/-- Polynomial decay of the one-arm probability at `p_c`, bond percolation on the
cubic lattice. -/
theorem bond_one_arm_decay : ∃ C α : ℝ, 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
    (bondLaw bondCritical).real {ω | ∃ y ∈ cubeBoundary 0 n, BondConnected ω 0 y}
      ≤ C * (n : ℝ) ^ (-α) := by
  have set_eq : ∀ n, {ω : BondConfig | ∃ y ∈ cubeBoundary 0 n, BondConnected ω 0 y}
      = arm 0 n := by
    intro n
    ext ω
    constructor
    · rintro ⟨y, hy, c⟩
      exact arm_of_connected c (mem_cubeBoundary_iff.1 hy).ge
    · intro h
      obtain ⟨y, hy, c⟩ := mem_reach.1 h
      exact ⟨y, hy, connected_of_within c⟩
  rcases eq_or_lt_of_le bondCritical_mem.1 with h0 | h0
  · refine ⟨0, 1, one_pos, fun n hn => ?_⟩
    have hm : MeasurableSet (arm 0 n) := measurable_reach _ _ _
    rw [zero_mul, ← h0, bondLaw_zero, set_eq, measureReal_def,
      Measure.dirac_apply' _ hm,
      Set.indicator_of_notMem, ENNReal.toReal_zero]
    intro h
    obtain ⟨y, hy, c⟩ := mem_reach.1 h
    have : y = 0 := by
      have c' := connected_of_within c
      have : ∀ z, BondConnected (fun _ => false) 0 z → z = 0 := by
        intro z hz
        induction hz with
        | refl => rfl
        | tail _ s _ =>
          rcases s with ⟨i, _, o⟩ | ⟨i, _, o⟩ <;> exact (Bool.false_ne_true o).elim
      exact this y c'
    rw [this, mem_cubeBoundary_iff, dist_self] at hy
    omega
  set q₀ := parameter bondCritical with hq0
  have qv : (q₀ : ℝ) = bondCritical := parameter_coe bondCritical_mem
  have qpos : 0 < (q₀ : ℝ) := by rw [qv]; exact h0
  have law : ∀ n, (bondLaw bondCritical).real
      {ω | ∃ y ∈ cubeBoundary 0 n, BondConnected ω 0 y} = arm_prob q₀ n := by
    intro n
    rw [set_eq]
    rfl
  simp only [law]
  by_contra no
  have H : ∀ ε > (0 : ℝ), ∀ L, ∃ m, Regular q₀ ε L m :=
    fun ε hε L => (regular_or_decay q₀ qpos hε L).resolve_right no
  obtain ⟨sc, hsc⟩ := scale_data q₀ qpos H
  have perc := Coarse.scales_percolate sc
  have below : (sc.q : ℝ) < bondCritical := by
    have := sc.q_lt
    rwa [hsc, qv] at this
  have zero := bond_subcritical_origin sc.q.2 below
  exact (ne_of_gt perc) zero

end PercolationDecay
