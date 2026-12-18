import GroupApproximation.KExclusion.Equilibrium.Order
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Rings

/-!
# Two rows with the same clocks are ordered, for jumps in both directions

Jumps to the right have the rate `p`, jumps to the left the rate `q`.  Take a random pair of rows
with at most `K` particles at every place, whose law the shift keeps, and let both rows see the same
rings.  Suppose that the mean rate of change is zero for every bounded function of finitely many
places (`Balanced`).  This is what one gets from a law that the motion keeps.

* `ae_hopLoss`: almost surely a ring of a clock with a positive rate takes nothing away from the
  gaps between the two rows.
* `integral_hops`: the same is then true after every finite list of such rings.
* `ae_ordered`: if `p + q > 0`, then almost surely one of the two rows is at most the other.

One direction with a positive rate is enough for the last point, by `Calm.ordered`.

*Credit.*  The argument is the one of T. M. Liggett for the exclusion process, *Interacting Particle
Systems* (1985), Chapter VIII; for the class of processes to which K-exclusion belongs,
C. Bahadoran, H. Guiol, K. Ravishankar and E. Saada, arXiv:1701.07994, Lemma 3.2.
-/

set_option autoImplicit false

open Filter MeasureTheory Set

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

variable {K : ℕ} {F : Finset ℤ} {f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ}

/-! ### Functions of finitely many places -/

/-- After a ring of the clock `c` the function depends on the two ends of its bond, too. -/
theorem local_hop (hf : Local F f) (c : ℤ × Bool) :
    Local (insert c.1 (insert (c.1 + 1) F)) fun z ↦ f (hopPair K c z) := by
  intro z z' h
  refine hf _ _ fun j hj ↦ ?_
  have h0 := h c.1 (Finset.mem_insert_self _ _)
  have h1 := h (c.1 + 1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h2 := h j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
  exact ⟨hop_congr h0.1 h1.1 h2.1, hop_congr h0.2 h1.2 h2.2⟩

theorem gap_congr {z z' : (ℤ → ℕ) × (ℤ → ℕ)} {j : ℤ} (h1 : z.1 j = z'.1 j) (h2 : z.2 j = z'.2 j) :
    gap z j = gap z' j := by
  unfold gap
  rw [h1, h2]

/-- The loss depends on the two ends of the bond only. -/
theorem hopLoss_congr {c : ℤ × Bool} {z z' : (ℤ → ℕ) × (ℤ → ℕ)}
    (h0 : z.1 c.1 = z'.1 c.1 ∧ z.2 c.1 = z'.2 c.1)
    (h1 : z.1 (c.1 + 1) = z'.1 (c.1 + 1) ∧ z.2 (c.1 + 1) = z'.2 (c.1 + 1)) :
    hopLoss K c z = hopLoss K c z' := by
  have e0 : gap z c.1 = gap z' c.1 := gap_congr h0.1 h0.2
  have e1 : gap z (c.1 + 1) = gap z' (c.1 + 1) := gap_congr h1.1 h1.2
  have e2 : gap (hopPair K c z) c.1 = gap (hopPair K c z') c.1 :=
    gap_congr (hop_congr h0.1 h1.1 h0.1) (hop_congr h0.2 h1.2 h0.2)
  have e3 : gap (hopPair K c z) (c.1 + 1) = gap (hopPair K c z') (c.1 + 1) :=
    gap_congr (hop_congr h0.1 h1.1 h1.1) (hop_congr h0.2 h1.2 h1.2)
  unfold hopLoss
  rw [e0, e1, e2, e3]

/-! ### The mean rate of change -/

/-- The rate at which the value of `f` changes, if both rows see the same rings and only the bonds
in `S` ring. -/
noncomputable def pairChange (K : ℕ) (p q : ℝ) (S : Finset ℤ) (f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ)
    (z : (ℤ → ℕ) × (ℤ → ℕ)) : ℝ :=
  ∑ i ∈ S, (p * (f (hopPair K (i, true) z) - f z) + q * (f (hopPair K (i, false) z) - f z))

/-- **The mean rate of change is zero**, for every bounded function of the places in a finite set
`F`.  The set `S` has to contain all bonds that touch a place in `F`. -/
def Balanced (K : ℕ) (p q : ℝ) (π : Measure ((ℤ → ℕ) × (ℤ → ℕ))) : Prop :=
  ∀ (F S : Finset ℤ) (f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ) (M : ℝ), Local F f → (∀ z, |f z| ≤ M) →
    (∀ i, i ∉ S → i ∉ F ∧ i + 1 ∉ F) → ∫ z, pairChange K p q S f z ∂π = 0

/-- Two numbers that are not negative, with weights that are not negative, add up to zero: then each
one with a positive weight is zero. -/
theorem eq_zero_of_rate {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {a : Bool → ℝ} (ha : ∀ e, 0 ≤ a e)
    (h : p * a true + q * a false = 0) {d : Bool} (hd : 0 < (if d then p else q)) : a d = 0 := by
  have h1 : 0 ≤ p * a true := mul_nonneg hp (ha true)
  have h2 : 0 ≤ q * a false := mul_nonneg hq (ha false)
  cases d with
  | false =>
    have h3 : 0 < q := by simpa using hd
    have h4 : q * a false = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left h3.ne'
  | true =>
    have h3 : 0 < p := by simpa using hd
    have h4 : p * a true = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left h3.ne'

section Still

variable {p q : ℝ} {π : Measure ((ℤ → ℕ) × (ℤ → ℕ))} [IsProbabilityMeasure π]

theorem integrable_hop (hf : Local F f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) (c : ℤ × Bool) :
    Integrable (fun z ↦ f (hopPair K c z)) π :=
  (local_hop hf c).integrable (fun _ ↦ hM _) π

/-- The mean rate of change, written with the means after one ring. -/
theorem Balanced.sum_eq_zero (hπ : Balanced K p q π) (hf : Local F f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) {S : Finset ℤ} (hS : ∀ i, i ∉ S → i ∉ F ∧ i + 1 ∉ F) :
    ∑ i ∈ S, (p * ((∫ z, f (hopPair K (i, true) z) ∂π) - ∫ z, f z ∂π) +
      q * ((∫ z, f (hopPair K (i, false) z) ∂π) - ∫ z, f z ∂π)) = 0 := by
  have i0 : Integrable f π := hf.integrable hM π
  have i1 : ∀ c, Integrable (fun z ↦ f (hopPair K c z)) π := fun c ↦ integrable_hop hf hM c
  have i2 : ∀ c, Integrable (fun z ↦ f (hopPair K c z) - f z) π := fun c ↦ (i1 c).sub i0
  have i3 : ∀ (r : ℝ) (c : ℤ × Bool), Integrable (fun z ↦ r * (f (hopPair K c z) - f z)) π :=
    fun r c ↦ (i2 c).const_mul r
  have i4 : ∀ i : ℤ, Integrable (fun z ↦ p * (f (hopPair K (i, true) z) - f z) +
      q * (f (hopPair K (i, false) z) - f z)) π := fun i ↦ (i3 p (i, true)).add (i3 q (i, false))
  have h : ∫ z, pairChange K p q S f z ∂π =
      ∑ i ∈ S, ∫ z, (p * (f (hopPair K (i, true) z) - f z) +
        q * (f (hopPair K (i, false) z) - f z)) ∂π := integral_finsetSum S fun i _ ↦ i4 i
  refine Eq.trans ?_ (h.symm.trans (hπ F S f M hf hM hS))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_add (i3 p (i, true)) (i3 q (i, false)), integral_const_mul, integral_const_mul,
    integral_sub (i1 (i, true)) i0, integral_sub (i1 (i, false)) i0]

/-- **If a function `f ≥ 0` of finitely many places has mean zero, then also after a ring of a clock
with a positive rate.** -/
theorem integral_hop (hp : 0 ≤ p) (hq : 0 ≤ q) (hπ : Balanced K p q π) (hf : Local F f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (h0 : ∀ z, 0 ≤ f z) (hf0 : ∫ z, f z ∂π = 0) {d : Bool}
    (hd : 0 < (if d then p else q)) (i : ℤ) : ∫ z, f (hopPair K (i, d) z) ∂π = 0 := by
  let S : Finset ℤ := insert i (F ∪ F.image fun j ↦ j - 1)
  have hS : ∀ j, j ∉ S → j ∉ F ∧ j + 1 ∉ F := by
    intro j hj
    refine ⟨fun h ↦ hj (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)), fun h ↦ hj ?_⟩
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j + 1, h, ?_⟩))
    omega
  have h1 : ∑ j ∈ S, (p * (∫ z, f (hopPair K (j, true) z) ∂π) +
      q * (∫ z, f (hopPair K (j, false) z) ∂π)) = 0 := by
    have h := hπ.sum_eq_zero hf hM hS
    simpa only [hf0, sub_zero] using h
  have h2 : ∀ c, 0 ≤ ∫ z, f (hopPair K c z) ∂π := fun c ↦ integral_nonneg fun z ↦ h0 _
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (s := S)
    (f := fun j : ℤ ↦ p * (∫ z, f (hopPair K (j, true) z) ∂π) +
      q * (∫ z, f (hopPair K (j, false) z) ∂π))
    fun j _ ↦ add_nonneg (mul_nonneg hp (h2 (j, true))) (mul_nonneg hq (h2 (j, false)))).1 h1
  exact eq_zero_of_rate hp hq (a := fun e ↦ ∫ z, f (hopPair K (i, e) z) ∂π) (fun e ↦ h2 (i, e))
    (h3 i (Finset.mem_insert_self _ _)) hd

/-- The same for every finite list of rings in a direction with a positive rate. -/
theorem integral_hops (hp : 0 ≤ p) (hq : 0 ≤ q) (hπ : Balanced K p q π) (hf : Local F f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (h0 : ∀ z, 0 ≤ f z) (hf0 : ∫ z, f z ∂π = 0) {d : Bool}
    (hd : 0 < (if d then p else q)) (l : List ℤ) :
    ∃ F' : Finset ℤ, Local F' (fun z ↦ f (hopsPair K d l z)) ∧
      ∫ z, f (hopsPair K d l z) ∂π = 0 := by
  induction l with
  | nil => exact ⟨F, hf, hf0⟩
  | cons i l ih =>
    obtain ⟨F', h1, h2⟩ := ih
    exact ⟨insert i (insert (i + 1) F'), local_hop h1 (i, d),
      integral_hop hp hq hπ h1 (fun _ ↦ hM _) (fun _ ↦ h0 _) h2 hd i⟩

/-! ### Nothing is lost -/

/-- **Almost surely a ring of a clock with a positive rate takes nothing away from the gaps.** -/
theorem ae_hopLoss (hp : 0 ≤ p) (hq : 0 ≤ q) (hQ : π (atMost K ×ˢ atMost K)ᶜ = 0)
    (hS : π.map (Prod.map shift shift) = π) (hπ : Balanced K p q π) {d : Bool}
    (hd : 0 < (if d then p else q)) (i : ℤ) : ∀ᵐ z ∂π, hopLoss K (i, d) z = 0 := by
  -- the gap at `j`, cut off where it is too large
  let f : ℤ → (ℤ → ℕ) × (ℤ → ℕ) → ℝ := fun j z ↦ ((min (gap z j) (2 * K) : ℕ) : ℝ)
  have hL : ∀ j, Local {j} (f j) := by
    intro j z z' h
    have h1 := h j (Finset.mem_singleton_self j)
    have h2 : gap z j = gap z' j := gap_congr h1.1 h1.2
    change ((min (gap z j) (2 * K) : ℕ) : ℝ) = ((min (gap z' j) (2 * K) : ℕ) : ℝ)
    rw [h2]
  have hM : ∀ j z, |f j z| ≤ ((2 * K : ℕ) : ℝ) := by
    intro j z
    have h1 : 0 ≤ f j z := Nat.cast_nonneg _
    rw [abs_of_nonneg h1]
    exact Nat.cast_le.2 (min_le_right _ _)
  have hf : ∀ z ∈ atMost K ×ˢ atMost K, ∀ j, f j z = gap z j := by
    intro z hz j
    have h1 : z.1 j ≤ K := hz.1 j
    have h2 : z.2 j ≤ K := hz.2 j
    have h3 : gap z j ≤ 2 * K := by
      unfold gap
      omega
    change ((min (gap z j) (2 * K) : ℕ) : ℝ) = gap z j
    rw [min_eq_left h3]
  have i0 : ∀ j, Integrable (f j) π := fun j ↦ (hL j).integrable (hM j) π
  have i1 : ∀ j c, Integrable (fun z ↦ f j (hopPair K c z)) π := fun j c ↦
    integrable_hop (hL j) (hM j) c
  -- the mean change of the gap at `i`
  have hne : i - 1 ≠ i := by omega
  have h1 := hπ.sum_eq_zero (hL i) (hM i) (S := {i - 1, i}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk ⊢
    constructor <;> omega
  rw [Finset.sum_pair hne] at h1
  -- all places are alike
  have hm : Measurable (Prod.map shift shift : (ℤ → ℕ) × (ℤ → ℕ) → (ℤ → ℕ) × (ℤ → ℕ)) :=
    measurable_shift.prodMap measurable_shift
  have hs : ∀ g : (ℤ → ℕ) × (ℤ → ℕ) → ℝ, AEStronglyMeasurable g π →
      ∫ z, g z ∂π = ∫ z, g (Prod.map shift shift z) ∂π := by
    intro g hg
    have h := integral_map (μ := π) hm.aemeasurable (f := g) (by rw [hS]; exact hg)
    rw [hS] at h
    exact h
  have h2 : ∫ z, f i z ∂π = ∫ z, f (i + 1) z ∂π :=
    (hs (f i) (i0 i).aestronglyMeasurable).trans (integral_congr_ae (ae_of_all _ fun z ↦ rfl))
  have h3 : ∀ e : Bool, ∫ z, f i (hopPair K (i - 1, e) z) ∂π =
      ∫ z, f (i + 1) (hopPair K (i, e) z) ∂π := by
    intro e
    refine (hs (fun z ↦ f i (hopPair K (i - 1, e) z))
      (i1 i (i - 1, e)).aestronglyMeasurable).trans ?_
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have e0 : i - 1 + 1 = i := by omega
    have e1 : hop K (i - 1, e) (shift z.1) = shift (hop K (i - 1 + 1, e) z.1) :=
      hop_shift K (i - 1, e) z.1
    have e2 : hop K (i - 1, e) (shift z.2) = shift (hop K (i - 1 + 1, e) z.2) :=
      hop_shift K (i - 1, e) z.2
    rw [e0] at e1 e2
    have e3 : hopPair K (i - 1, e) (Prod.map shift shift z) =
        Prod.map shift shift (hopPair K (i, e) z) := Prod.ext e1 e2
    exact (congrArg (f i) e3).trans rfl
  -- so the mean losses, with the rates as weights, add up to zero
  have i3 : Integrable (fun z ↦ f i z + f (i + 1) z) π := (i0 i).add (i0 (i + 1))
  have i4 : ∀ e : Bool, Integrable
      (fun z ↦ f i (hopPair K (i, e) z) + f (i + 1) (hopPair K (i, e) z)) π := fun e ↦
    (i1 i (i, e)).add (i1 (i + 1) (i, e))
  have i5 : ∀ e : Bool, Integrable (fun z ↦ f i z + f (i + 1) z -
      (f i (hopPair K (i, e) z) + f (i + 1) (hopPair K (i, e) z))) π := fun e ↦ i3.sub (i4 e)
  have h4 : ∀ e : Bool, ∀ᵐ z ∂π, f i z + f (i + 1) z -
      (f i (hopPair K (i, e) z) + f (i + 1) (hopPair K (i, e) z)) = hopLoss K (i, e) z := by
    intro e
    filter_upwards [ae_mem_of_compl_null hQ] with z hz
    have hz' : hopPair K (i, e) z ∈ atMost K ×ˢ atMost K :=
      ⟨hop_le hz.1 (i, e), hop_le hz.2 (i, e)⟩
    have h5 : gap (hopPair K (i, e) z) i + gap (hopPair K (i, e) z) (i + 1) ≤
        gap z i + gap z (i + 1) := gap_hop_le K (i, e) z
    have h6 : hopLoss K (i, e) z = gap z i + gap z (i + 1) -
        (gap (hopPair K (i, e) z) i + gap (hopPair K (i, e) z) (i + 1)) := rfl
    have h7 : hopLoss K (i, e) z +
        (gap (hopPair K (i, e) z) i + gap (hopPair K (i, e) z) (i + 1)) =
          gap z i + gap z (i + 1) := by omega
    have h8 : (hopLoss K (i, e) z : ℝ) +
        ((gap (hopPair K (i, e) z) i : ℝ) + gap (hopPair K (i, e) z) (i + 1)) =
          gap z i + gap z (i + 1) := by exact_mod_cast h7
    rw [hf z hz, hf z hz, hf _ hz', hf _ hz']
    linarith
  have h5 : ∀ e : Bool, ∫ z, (hopLoss K (i, e) z : ℝ) ∂π =
      (∫ z, f i z ∂π) + (∫ z, f (i + 1) z ∂π) -
        ((∫ z, f i (hopPair K (i, e) z) ∂π) + ∫ z, f (i + 1) (hopPair K (i, e) z) ∂π) := by
    intro e
    refine (integral_congr_ae (h4 e)).symm.trans ?_
    rw [integral_sub i3 (i4 e), integral_add (i0 i) (i0 (i + 1)),
      integral_add (i1 i (i, e)) (i1 (i + 1) (i, e))]
  have h6 : p * (∫ z, (hopLoss K (i, true) z : ℝ) ∂π) +
      q * (∫ z, (hopLoss K (i, false) z : ℝ) ∂π) = 0 := by
    rw [h3 true, h3 false] at h1
    rw [h5 true, h5 false]
    linear_combination (-1 : ℝ) * h1 - (p + q) * h2
  have h7 : ∫ z, (hopLoss K (i, d) z : ℝ) ∂π = 0 :=
    eq_zero_of_rate hp hq (a := fun e ↦ ∫ z, (hopLoss K (i, e) z : ℝ) ∂π)
      (fun e ↦ integral_nonneg fun z ↦ Nat.cast_nonneg _) h6 hd
  have i6 : Integrable (fun z ↦ (hopLoss K (i, d) z : ℝ)) π := (i5 d).congr (h4 d)
  have h8 := (integral_eq_zero_iff_of_nonneg (μ := π) (f := fun z ↦ (hopLoss K (i, d) z : ℝ))
    (fun z ↦ Nat.cast_nonneg _) i6).1 h7
  filter_upwards [h8] with z hz
  have hz' : (hopLoss K (i, d) z : ℝ) = 0 := hz
  exact Nat.cast_eq_zero.1 hz'

/-- **Two rows with the same clocks, in a law in balance, are ordered**, as soon as particles jump
at all. -/
theorem ae_ordered (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
    (hQ : π (atMost K ×ˢ atMost K)ᶜ = 0) (hS : π.map (Prod.map shift shift) = π)
    (hπ : Balanced K p q π) : ∀ᵐ z ∂π, z.1 ≤ z.2 ∨ z.2 ≤ z.1 := by
  obtain ⟨d, hd⟩ : ∃ d : Bool, 0 < (if d then p else q) := by
    rcases hp.lt_or_eq with h | h
    · exact ⟨true, by simpa using h⟩
    · have h' : 0 < q := by linarith
      exact ⟨false, by simpa using h'⟩
  have h1 : ∀ (l : List ℤ) (i : ℤ), ∀ᵐ z ∂π, hopLoss K (i, d) (hopsPair K d l z) = 0 := by
    intro l i
    let f : (ℤ → ℕ) × (ℤ → ℕ) → ℝ := fun z ↦ ((min (hopLoss K (i, d) z) 1 : ℕ) : ℝ)
    have hL : Local {i, i + 1} f := by
      intro z z' h
      have a := h i (Finset.mem_insert_self _ _)
      have b := h (i + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h2 : hopLoss K (i, d) z = hopLoss K (i, d) z' := hopLoss_congr (c := (i, d)) a b
      change ((min (hopLoss K (i, d) z) 1 : ℕ) : ℝ) = ((min (hopLoss K (i, d) z') 1 : ℕ) : ℝ)
      rw [h2]
    have h0 : ∀ z, 0 ≤ f z := fun z ↦ Nat.cast_nonneg _
    have hM : ∀ z, |f z| ≤ ((1 : ℕ) : ℝ) := fun z ↦ by
      rw [abs_of_nonneg (h0 z)]
      exact Nat.cast_le.2 (min_le_right _ _)
    have hf0 : ∫ z, f z ∂π = 0 := by
      refine integral_eq_zero_of_ae ((ae_hopLoss hp hq hQ hS hπ hd i).mono fun z hz ↦ ?_)
      change ((min (hopLoss K (i, d) z) 1 : ℕ) : ℝ) = 0
      rw [hz, Nat.zero_min, Nat.cast_zero]
    obtain ⟨F', h2, h3⟩ := integral_hops hp hq hπ hL hM h0 hf0 hd l
    have h4 := (integral_eq_zero_iff_of_nonneg (μ := π) (f := fun z ↦ f (hopsPair K d l z))
      (fun z ↦ h0 _) (h2.integrable (fun z ↦ hM _) π)).1 h3
    filter_upwards [h4] with z hz
    have hz' : ((min (hopLoss K (i, d) (hopsPair K d l z)) 1 : ℕ) : ℝ) = 0 := hz
    have h5 : min (hopLoss K (i, d) (hopsPair K d l z)) 1 = 0 := Nat.cast_eq_zero.1 hz'
    omega
  have h2 : ∀ᵐ z ∂π, Calm K d z := ae_all_iff.2 fun l ↦ ae_all_iff.2 fun i ↦ h1 l i
  filter_upwards [h2, ae_mem_of_compl_null hQ] with z h3 h4
  exact h3.ordered h4.1 h4.2

end Still

end GroupApproximation.KExclusion.Equilibrium.TwoWay
