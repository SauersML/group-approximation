import GroupApproximation.Growth.Analytic.Blend
import GroupApproximation.Growth.Sign.Main
import GroupApproximation.Growth.Sign.Rule

/-!
# From increasing test functions to square summable ones

The comparison of growth rules is made for the quantity `J`, with increasing test functions that
agree with a reference function `a` up to something summable.  The passage from small `k` to `k = 1`
in `Rings.tendsto_of_small_blend` is made for correlations of square summable functions.  This file
links the two.

* `chain_eq_later`: the functions in the definition of `J` are the ones in `Rings.later`.
* `hasSum_diff`: if each test function is a difference of two others, the correlation is a finite
sum   of values of `J` with signs.  The reference function cancels in the last place.
* `tendsto_diff`: so limits of `J` for all choices give the limit of the correlation.
-/

set_option autoImplicit false

open Filter Topology
open scoped Nat

namespace GroupApproximation.Growth.Rings

open Sign (Bdd Factor J)

section OneRule

variable {Ω I I' : Type*} [Fintype I] [Fintype I'] {R : Rings Ω I} {R' : Rings Ω I'}

/-! ### The semigroup is linear -/

theorem Tame.bdd_mul {H f : Ω → ℝ} (hH : Bdd H) (hf : R.Tame f) : R.Tame (H * f) := by
  intro x
  obtain ⟨M, hM⟩ := hH
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  refine ⟨M * C, B, mul_nonneg hM0 hC, hB, fun l ↦ ?_⟩
  rw [Pi.mul_apply, abs_mul, mul_assoc]
  exact mul_le_mul (hM _) (h l) (abs_nonneg _) hM0

theorem Tame.mul_add {f g : Ω → ℝ} (hf : R.Tame f) (hg : R.Tame g) (c : ℝ) :
    R.Tame fun y ↦ c * f y + g y := by
  intro x
  obtain ⟨C, B, hC, hB, h⟩ := hf x
  obtain ⟨C', B', hC', hB', h'⟩ := hg x
  refine ⟨|c| * C + C', B + B', by positivity, by positivity, fun l ↦ ?_⟩
  have h1 : B ^ l.length ≤ (B + B') ^ l.length := pow_le_pow_left₀ hB (by linarith) _
  have h2 : B' ^ l.length ≤ (B + B') ^ l.length := pow_le_pow_left₀ hB' (by linarith) _
  calc |c * f (R.run x l) + g (R.run x l)|
      ≤ |c| * |f (R.run x l)| + |g (R.run x l)| := by
        rw [← abs_mul]
        exact abs_add_le _ _
    _ ≤ |c| * (C * (B + B') ^ l.length) + C' * (B + B') ^ l.length :=
        add_le_add
          (mul_le_mul_of_nonneg_left ((h l).trans (mul_le_mul_of_nonneg_left h1 hC)) (abs_nonneg c))
          ((h' l).trans (mul_le_mul_of_nonneg_left h2 hC'))
    _ = (|c| * C + C') * (B + B') ^ l.length := by ring

theorem semi_mul_add {f g : Ω → ℝ} (hf : R.Tame f) (hg : R.Tame g) (c t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ c * f y + g y) x = c * R.semi t f x + R.semi t g x := by
  have h1 := ((hasSum_semi hf t x).mul_left c).add (hasSum_semi hg t x)
  have h2 := hasSum_semi (hf.mul_add hg c) t x
  have e : ∀ n : ℕ, (R.gen ^ n) (fun y ↦ c * f y + g y) x =
      c * (R.gen ^ n) f x + (R.gen ^ n) g x := by
    intro n
    have e1 : (R.gen ^ n) (c • f + g) = c • (R.gen ^ n) f + (R.gen ^ n) g := by
      rw [map_add, map_smul]
    exact congrFun e1 x
  have e2 : (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (R.gen ^ n) (fun y ↦ c * f y + g y) x) = fun n : ℕ ↦
      c * (t ^ n / (n ! : ℝ) * (R.gen ^ n) f x) + t ^ n / (n ! : ℝ) * (R.gen ^ n) g x :=
    funext fun n ↦ by
      rw [e n]
      ring
  rw [e2] at h2
  exact h2.unique h1

theorem tame_list_sum {κ : Type*} (c : κ → ℝ) (f : κ → Ω → ℝ) (hf : ∀ i, R.Tame (f i))
    (s : List κ) : R.Tame fun y ↦ (s.map fun i ↦ c i * f i y).sum := by
  induction s with
  | nil => exact tame_of_bounded (M := 0) fun x ↦ le_of_eq abs_zero
  | cons i s ih =>
    have e : (fun y ↦ ((i :: s).map fun i ↦ c i * f i y).sum) =
        fun y ↦ c i * f i y + (s.map fun i ↦ c i * f i y).sum :=
      funext fun y ↦ by rw [List.map_cons, List.sum_cons]
    rw [e]
    exact (hf i).mul_add ih (c i)

theorem semi_list_sum {κ : Type*} (c : κ → ℝ) (f : κ → Ω → ℝ) (hf : ∀ i, R.Tame (f i)) (t : ℝ)
    (x : Ω) (s : List κ) : R.semi t (fun y ↦ (s.map fun i ↦ c i * f i y).sum) x =
      (s.map fun i ↦ c i * R.semi t (f i) x).sum := by
  induction s with
  | nil =>
    change ∑' l : List I, R.weight t l * 0 = 0
    simp only [mul_zero, tsum_zero]
  | cons i s ih =>
    have e : (fun y ↦ ((i :: s).map fun i ↦ c i * f i y).sum) =
        fun y ↦ c i * f i y + (s.map fun i ↦ c i * f i y).sum :=
      funext fun y ↦ by rw [List.map_cons, List.sum_cons]
    rw [e, semi_mul_add (hf i) (tame_list_sum c f hf s), ih, List.map_cons, List.sum_cons]

/-! ### Chains -/

theorem tame_chain {G : Ω → ℝ} (hG : R.Tame G) (l : List ((Ω → ℝ) × ℝ)) (hl : ∀ p ∈ l, Bdd p.1) :
    R.Tame (Sign.chain R.gen l G) := by
  induction l with
  | nil => exact hG
  | cons p l ih =>
    obtain ⟨H, t⟩ := p
    have h1 := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    have h2 : R.Tame (H * R.semi t (Sign.chain R.gen l G)) :=
      (h1.semi t).bdd_mul (hl (H, t) List.mem_cons_self)
    rw [← Sign.flow_gen h1] at h2
    exact h2

/-- One step of a chain, with the semigroup defined by the clocks. -/
theorem chain_cons {G : Ω → ℝ} (hG : R.Tame G) (p : (Ω → ℝ) × ℝ) (l : List ((Ω → ℝ) × ℝ))
    (hl : ∀ p ∈ l, Bdd p.1) (x : Ω) :
    Sign.chain R.gen (p :: l) G x = p.1 x * R.semi p.2 (Sign.chain R.gen l G) x := by
  obtain ⟨H, t⟩ := p
  exact congrArg (fun u : Ω → ℝ ↦ H x * u x) (Sign.flow_gen (tame_chain hG l hl) t)

/-- The functions and times of a chain after its first function: each time comes together with the
function that follows it. -/
def delay {X : Type*} : ℝ → List ((X → ℝ) × ℝ) → List (ℝ × (X → ℝ))
  | t, [] => [(t, 1)]
  | t, p :: l => (t, p.1) :: delay p.2 l

/-- **A chain is its first function times what comes later.** -/
theorem chain_eq_later {G : Ω → ℝ} (hG : R.Tame G) (l : List ((Ω → ℝ) × ℝ))
    (hl : ∀ p ∈ l, Bdd p.1) (H : Ω → ℝ) (t : ℝ) (x : Ω) :
    Sign.chain R.gen ((H, t) :: l) G x = H x * R.later (delay t l) G x := by
  induction l generalizing H t x with
  | nil =>
    have e : (fun y ↦ (1 : Ω → ℝ) y * R.later [] G y) = G := funext fun y ↦ one_mul (G y)
    exact (chain_cons hG (H, t) [] hl x).trans
      (congrArg (fun u : Ω → ℝ ↦ H x * R.semi t u x) e.symm)
  | cons p l ih =>
    have hl' : ∀ q ∈ l, Bdd q.1 := fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    have e : Sign.chain R.gen (p :: l) G = fun y ↦ p.1 y * R.later (delay p.2 l) G y :=
      funext fun y ↦ ih hl' p.1 p.2 y
    exact (chain_cons hG (H, t) (p :: l) hl x).trans
      (congrArg (fun u : Ω → ℝ ↦ H x * R.semi t u x) e)

theorem chain_sub {G G' : Ω → ℝ} (hG : R.Tame G) (hG' : R.Tame G') (l : List ((Ω → ℝ) × ℝ))
    (hl : ∀ p ∈ l, Bdd p.1) (x : Ω) :
    Sign.chain R.gen l (G - G') x = Sign.chain R.gen l G x - Sign.chain R.gen l G' x := by
  have h0 : R.Tame (G - G') := by
    have e : G - G' = fun y ↦ (-1) * G' y + G y := funext fun y ↦ by
      rw [Pi.sub_apply]
      ring
    rw [e]
    exact hG'.mul_add hG (-1)
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    have hl' : ∀ q ∈ l, Bdd q.1 := fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    have e : Sign.chain R.gen l (G - G') =
        fun y ↦ (-1) * Sign.chain R.gen l G' y + Sign.chain R.gen l G y := funext fun y ↦ by
      rw [ih hl' y]
      ring
    rw [chain_cons h0 p l hl', chain_cons hG p l hl', chain_cons hG' p l hl', e,
      semi_mul_add (tame_chain hG' l hl') (tame_chain hG l hl')]
    ring

/-! ### Differences of test functions -/

/-- For the entry `(H, H', t)` the test function is the difference `H - H'`. -/
def diff {X : Type*} (L : List ((X → ℝ) × (X → ℝ) × ℝ)) : List ((X → ℝ) × ℝ) :=
  L.map fun p ↦ (p.1 - p.2.1, p.2.2)

/-- All words of length `n` in two letters. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)

/-- The sign of a word: `-1` for each letter `true`. -/
def sign : List Bool → ℝ
  | [] => 1
  | false :: w => sign w
  | true :: w => -sign w

/-- The word chooses `H` or `H'` from each entry `(H, H', t)`: the letter `true` stands for `H'`. -/
def pick {X : Type*} : List Bool → List ((X → ℝ) × (X → ℝ) × ℝ) → List ((X → ℝ) × ℝ)
  | b :: w, p :: L => (cond b p.2.1 p.1, p.2.2) :: pick w L
  | _, _ => []

/-- What holds for all given functions holds for each choice. -/
theorem forall_pick {X : Type*} {P : (X → ℝ) → ℝ → Prop} (w : List Bool)
    (L : List ((X → ℝ) × (X → ℝ) × ℝ)) (h : ∀ p ∈ L, P p.1 p.2.2 ∧ P p.2.1 p.2.2) :
    ∀ q ∈ pick w L, P q.1 q.2 := by
  induction w generalizing L with
  | nil => exact fun q hq ↦ absurd hq List.not_mem_nil
  | cons b w ih =>
    cases L with
    | nil =>
      intro q hq
      exact absurd hq List.not_mem_nil
    | cons p L =>
      have h1 := ih L fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
      have h2 := h p List.mem_cons_self
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq'
      · cases b
        · exact h2.1
        · exact h2.2
      · exact h1 q hq'

theorem bdd_sub {X : Type*} {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f - g) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨M', hM'⟩ := hg
  refine ⟨M + M', fun x ↦ ?_⟩
  rw [Pi.sub_apply]
  exact (abs_sub_le_add _ _).trans (add_le_add (hM x) (hM' x))

theorem bdd_diff {X : Type*} {L : List ((X → ℝ) × (X → ℝ) × ℝ)}
    (h : ∀ p ∈ L, Bdd p.1 ∧ Bdd p.2.1) : ∀ q ∈ diff L, Bdd q.1 := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact bdd_sub (h p hp).1 (h p hp).2

/-- A chain is linear in each of its functions. -/
theorem chain_diff {G : Ω → ℝ} (hG : R.Tame G) (L : List ((Ω → ℝ) × (Ω → ℝ) × ℝ))
    (h : ∀ p ∈ L, Bdd p.1 ∧ Bdd p.2.1) (x : Ω) :
    Sign.chain R.gen (diff L) G x =
      ((words L.length).map fun w ↦ sign w * Sign.chain R.gen (pick w L) G x).sum := by
  induction L generalizing x with
  | nil =>
    change G x = 1 * G x + 0
    rw [one_mul, add_zero]
  | cons p L ih =>
    have hL : ∀ q ∈ L, Bdd q.1 ∧ Bdd q.2.1 := fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have hb : ∀ w, ∀ q ∈ pick w L, Bdd q.1 := fun w ↦ forall_pick (P := fun f _ ↦ Bdd f) w L hL
    have e : Sign.chain R.gen (diff L) G =
        fun y ↦ ((words L.length).map fun w ↦ sign w * Sign.chain R.gen (pick w L) G y).sum :=
      funext fun y ↦ ih hL y
    have h1 : Sign.chain R.gen (diff (p :: L)) G x = (p.1 x - p.2.1 x) *
        ((words L.length).map fun w ↦
          sign w * R.semi p.2.2 (Sign.chain R.gen (pick w L) G) x).sum := by
      have h2 : Sign.chain R.gen (diff (p :: L)) G x =
          (p.1 - p.2.1) x * R.semi p.2.2 (Sign.chain R.gen (diff L) G) x :=
        chain_cons hG (p.1 - p.2.1, p.2.2) (diff L) (bdd_diff hL) x
      rw [h2, e, semi_list_sum sign (fun w ↦ Sign.chain R.gen (pick w L) G)
        (fun w ↦ tame_chain hG _ (hb w)), Pi.sub_apply]
    have h3 : ∀ w, sign (false :: w) * Sign.chain R.gen (pick (false :: w) (p :: L)) G x =
        p.1 x * (sign w * R.semi p.2.2 (Sign.chain R.gen (pick w L) G) x) := by
      intro w
      have h4 : Sign.chain R.gen (pick (false :: w) (p :: L)) G x =
          p.1 x * R.semi p.2.2 (Sign.chain R.gen (pick w L) G) x :=
        chain_cons hG (p.1, p.2.2) (pick w L) (hb w) x
      have h5 : sign (false :: w) = sign w := rfl
      rw [h4, h5]
      ring
    have h6 : ∀ w, sign (true :: w) * Sign.chain R.gen (pick (true :: w) (p :: L)) G x =
        -p.2.1 x * (sign w * R.semi p.2.2 (Sign.chain R.gen (pick w L) G) x) := by
      intro w
      have h4 : Sign.chain R.gen (pick (true :: w) (p :: L)) G x =
          p.2.1 x * R.semi p.2.2 (Sign.chain R.gen (pick w L) G) x :=
        chain_cons hG (p.2.1, p.2.2) (pick w L) (hb w) x
      have h5 : sign (true :: w) = -sign w := rfl
      rw [h4, h5]
      ring
    have h7 : words (p :: L).length =
        (words L.length).map (List.cons false) ++ (words L.length).map (List.cons true) := rfl
    rw [h1, h7, List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def, h3, h6, List.sum_map_mul_left]
    ring

theorem hasSum_list {X κ : Type*} {f : κ → X → ℝ} {S : κ → ℝ} (c : κ → ℝ) (s : List κ)
    (h : ∀ i ∈ s, HasSum (f i) (S i)) :
    HasSum (fun x ↦ (s.map fun i ↦ c i * f i x).sum) (s.map fun i ↦ c i * S i).sum := by
  induction s with
  | nil => exact hasSum_zero
  | cons i s ih =>
    have h1 := ((h i List.mem_cons_self).mul_left (c i)).add
      (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    have e : (fun x ↦ ((i :: s).map fun i ↦ c i * f i x).sum) =
        fun x ↦ c i * f i x + (s.map fun i ↦ c i * f i x).sum :=
      funext fun x ↦ by rw [List.map_cons, List.sum_cons]
    rw [e, List.map_cons, List.sum_cons]
    exact h1

/-- **The correlation of differences is a sum of values of `J` with signs.**  The reference function
`a` cancels between `G` and `G'`. -/
theorem hasSum_diff (hadj : IsAdjoint (fun _ ↦ 1) R R' 0) (hR : R.Nonneg) {a : Ω → ℝ}
    (ha : Summable fun x ↦ 1 * R.gen a x) {L : List ((Ω → ℝ) × (Ω → ℝ) × ℝ)}
    (hL : ∀ p ∈ L, Factor (fun _ ↦ 1) a p.1 ∧ Factor (fun _ ↦ 1) a p.2.1) {G G' : Ω → ℝ}
    (hG : Bdd G) (hG' : Bdd G') (hGa : Summable fun x ↦ 1 * (G x - a x))
    (hGa' : Summable fun x ↦ 1 * (G' x - a x)) :
    HasSum (fun x ↦ Sign.chain R.gen (diff L) (G - G') x)
      ((words L.length).map fun w ↦ sign w *
        (J (fun _ ↦ 1) a R.gen (pick w L) G - J (fun _ ↦ 1) a R.gen (pick w L) G')).sum := by
  have hd := Sign.dual_gen hadj (fun _ ↦ zero_le_one) hR
  have hT : ∀ {F : Ω → ℝ}, Bdd F → R.Tame F := fun hF ↦ by
    obtain ⟨M, hM⟩ := hF
    exact tame_of_bounded hM
  have hb : ∀ p ∈ L, Bdd p.1 ∧ Bdd p.2.1 := fun p hp ↦ ⟨(hL p hp).1.1, (hL p hp).2.1⟩
  have h1 : ∀ w, HasSum (fun x ↦ Sign.chain R.gen (pick w L) (G - G') x)
      (J (fun _ ↦ 1) a R.gen (pick w L) G - J (fun _ ↦ 1) a R.gen (pick w L) G') := by
    intro w
    have hf : ∀ q ∈ pick w L, Factor (fun _ ↦ 1) a q.1 :=
      forall_pick (P := fun f _ ↦ Factor (fun _ ↦ 1) a f) w L hL
    have h2 := (Sign.summable_chain hd ha hGa (pick w L) hf).hasSum
    have h3 := (Sign.summable_chain hd ha hGa' (pick w L) hf).hasSum
    have e : (fun x ↦ Sign.chain R.gen (pick w L) (G - G') x) = fun x ↦
        1 * (Sign.chain R.gen (pick w L) G x - a x) -
          1 * (Sign.chain R.gen (pick w L) G' x - a x) := funext fun x ↦ by
      rw [chain_sub (hT hG) (hT hG') _ fun q hq ↦ (hf q hq).1]
      ring
    rw [e]
    exact h2.sub h3
  have e : (fun x ↦ Sign.chain R.gen (diff L) (G - G') x) = fun x ↦
      ((words L.length).map fun w ↦ sign w * Sign.chain R.gen (pick w L) (G - G') x).sum :=
    funext fun x ↦ chain_diff (hT (bdd_sub hG hG')) L hb x
  rw [e]
  exact hasSum_list sign (words L.length) fun w _ ↦ h1 w

end OneRule

/-- **Limits of `J` give limits of correlations.**  For each `T` and `N` let `L T N` be a list of
`n` entries `(H, H', t)`, and let `G T N`, `G' T N` be two last functions.  Suppose that for each
choice of one function from each entry `c T * J` has a limit in `N`, and that these limits converge
in `T`.  Then the correlation of the differences, if it has limits `φ T` in `N`, converges in `T` to
the sum of the limits of `J` with signs.  For rules that depend on `k`, but with limits of `J` that
do not, the limit of the correlation does not depend on `k` either. -/
theorem tendsto_diff {τ ν : Type*} {lT : Filter τ} {lN : Filter ν} [lN.NeBot] {Ω I I' : ν → Type*}
    [∀ N, Fintype (I N)] [∀ N, Fintype (I' N)] {R : ∀ N, Rings (Ω N) (I N)}
    {R' : ∀ N, Rings (Ω N) (I' N)} (hadj : ∀ N, IsAdjoint (fun _ ↦ 1) (R N) (R' N) 0)
    (hR : ∀ N, (R N).Nonneg) {a : ∀ N, Ω N → ℝ} (ha : ∀ N, Summable fun x ↦ 1 * (R N).gen (a N) x)
    {n : ℕ} {L : τ → ∀ N, List ((Ω N → ℝ) × (Ω N → ℝ) × ℝ)} (hn : ∀ T N, (L T N).length = n)
    (hL : ∀ T N, ∀ p ∈ L T N,
      Factor (fun _ ↦ 1) (a N) p.1 ∧ Factor (fun _ ↦ 1) (a N) p.2.1)
    {G G' : τ → ∀ N, Ω N → ℝ} (hG : ∀ T N, Bdd (G T N)) (hG' : ∀ T N, Bdd (G' T N))
    (hGa : ∀ T N, Summable fun x ↦ 1 * (G T N x - a N x))
    (hGa' : ∀ T N, Summable fun x ↦ 1 * (G' T N x - a N x))
    {c φ : τ → ℝ} {ψ ψ' : List Bool → τ → ℝ} {j j' : List Bool → ℝ}
    (hφ : ∀ᶠ T in lT, Tendsto (fun N ↦ c T *
      ∑' x, Sign.chain (R N).gen (diff (L T N)) (G T N - G' T N) x) lN (𝓝 (φ T)))
    (hψ : ∀ w ∈ words n, ∀ᶠ T in lT, Tendsto (fun N ↦ c T *
      J (fun _ ↦ 1) (a N) (R N).gen (pick w (L T N)) (G T N)) lN (𝓝 (ψ w T)))
    (hψ' : ∀ w ∈ words n, ∀ᶠ T in lT, Tendsto (fun N ↦ c T *
      J (fun _ ↦ 1) (a N) (R N).gen (pick w (L T N)) (G' T N)) lN (𝓝 (ψ' w T)))
    (hj : ∀ w ∈ words n, Tendsto (ψ w) lT (𝓝 (j w)))
    (hj' : ∀ w ∈ words n, Tendsto (ψ' w) lT (𝓝 (j' w))) :
    Tendsto φ lT (𝓝 ((words n).map fun w ↦ sign w * (j w - j' w)).sum) := by
  have h1 : Tendsto (fun T ↦ ((words n).map fun w ↦ sign w * (ψ w T - ψ' w T)).sum) lT
      (𝓝 ((words n).map fun w ↦ sign w * (j w - j' w)).sum) :=
    tendsto_list_sum (words n) fun w hw ↦ ((hj w hw).sub (hj' w hw)).const_mul (sign w)
  refine h1.congr' ?_
  have h2 := (eventually_all_finite (List.finite_toSet (words n))).2 hψ
  have h3 := (eventually_all_finite (List.finite_toSet (words n))).2 hψ'
  filter_upwards [hφ, h2, h3] with T hT hT2 hT3
  refine tendsto_nhds_unique ?_ hT
  have h4 : Tendsto (fun N ↦ ((words n).map fun w ↦ sign w *
      (c T * J (fun _ ↦ 1) (a N) (R N).gen (pick w (L T N)) (G T N) -
        c T * J (fun _ ↦ 1) (a N) (R N).gen (pick w (L T N)) (G' T N))).sum) lN
      (𝓝 ((words n).map fun w ↦ sign w * (ψ w T - ψ' w T)).sum) :=
    tendsto_list_sum (words n) fun w hw ↦ ((hT2 w hw).sub (hT3 w hw)).const_mul (sign w)
  refine h4.congr fun N ↦ ?_
  have h5 := (hasSum_diff (hadj N) (hR N) (ha N) (hL T N) (hG T N) (hG' T N) (hGa T N)
    (hGa' T N)).tsum_eq
  rw [hn T N] at h5
  rw [h5, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun w _ ↦ ?_)
  ring

end GroupApproximation.Growth.Rings
