/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Apart
public import ProximityRoutesKPZ.Ch3.Truncate
public import ProximityRoutesKPZ.Ch2.CrossTools

/-!
# Chapter 3, Lemma 1.1: contacts with similar values are close

For two contacts at the same scale, delays and tolerance, the places are at a distance bounded by a
power of the tolerance and of the difference of their values.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence

namespace ProximityRoutesKPZ
namespace Ch3

open Cut

variable {M : Map} {J L : ℕ} {q q' : ℤ × ℤ}

lemma trace_strip (h : Valid M) {x y z : ℂ} {l : List ℂ} (w : Walk M x y l) (my : OnMap M y)
    (hz : z ∈ Trace l) : OnMap M z := by
  obtain ⟨-, l2, -, w2, -⟩ := walk_through h l x y w z hz
  exact onMap_of_walk w2 my

/-- The horizontal ray from `f` to the side `σ`. -/
def Ray (f : ℂ) (σ : ℝ) : Set ℂ := (fun s : ℝ => f + ((σ * s : ℝ) : ℂ)) '' Ici 0

lemma ray_preconnected (f : ℂ) (σ : ℝ) : IsPreconnected (Ray f σ) :=
  isPreconnected_Ici.image _
    (continuous_const.add (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).continuousOn

lemma mem_ray_self (f : ℂ) (σ : ℝ) : f ∈ Ray f σ :=
  ⟨0, self_mem_Ici, by simp⟩

lemma ray_unbounded (f c : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ρ : ℝ) :
    ∃ y ∈ Ray f σ, ρ < dist y c := by
  set s : ℝ := |ρ| + |f.re| + |c.re| + 1 with hs
  have s0 : 0 ≤ s := by positivity
  refine ⟨_, ⟨s, s0, rfl⟩, ?_⟩
  have h1 := Complex.abs_re_le_norm (f + ((σ * s : ℝ) : ℂ) - c)
  rw [← dist_eq_norm, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h1
  have h2 : ρ < |f.re + σ * s - c.re| := by
    have a1 := le_abs_self ρ
    have a2 := neg_abs_le f.re
    have a3 := le_abs_self f.re
    have a4 := neg_abs_le c.re
    have a5 := le_abs_self c.re
    rcases hσ with e | e
    · rw [e, one_mul]
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      linarith
    · rw [e, neg_one_mul]
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      linarith
  linarith

/-- The points of a ray which leaves the strip to the side `σ`. -/
lemma ray_re {f z : ℂ} {σ : ℝ} (hz : z ∈ Ray f σ) :
    ∃ s : ℝ, 0 ≤ s ∧ z.re = f.re + σ * s ∧ z.im = f.im := by
  obtain ⟨s, hs, e⟩ := hz
  refine ⟨s, hs, ?_, ?_⟩
  · rw [← e, Complex.add_re, Complex.ofReal_re]
  · rw [← e, Complex.add_im, Complex.ofReal_im, add_zero]

lemma segment_ray {a f : ℂ} {T σ : ℝ} (T0 : 0 ≤ T) (e : f = a + ((σ * T : ℝ) : ℂ)) {z : ℂ}
    (hz : z ∈ segment ℝ f a) : z ∈ Ray a σ := by
  rw [segment_symm, segment_eq_image'] at hz
  obtain ⟨u, hu, ez⟩ := hz
  refine ⟨u * T, mul_nonneg hu.1 T0, ?_⟩
  dsimp only
  rw [← ez]
  change a + ((σ * (u * T) : ℝ) : ℂ) = a + u • (f - a)
  rw [e, Complex.real_smul]
  push_cast
  ring

/-- Going away from the disc keeps the distance. -/
lemma dist_ray {a p z : ℂ} {σ : ℝ} (side : σ = 1 ∧ p.re ≤ a.re ∨ σ = -1 ∧ a.re ≤ p.re)
    (hz : z ∈ Ray a σ) : dist a p ≤ dist z p := by
  obtain ⟨s, s0, zr, zi⟩ := ray_re hz
  rw [dist_eq_norm, dist_eq_norm]
  have key : Complex.normSq (a - p) ≤ Complex.normSq (z - p) := by
    rw [Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_re,
      Complex.sub_im, Complex.sub_im, zr, zi]
    refine add_le_add ?_ le_rfl
    rcases side with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e, one_mul]
      nlinarith
    · rw [e, neg_one_mul]
      nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key

/-- A route of a contact: a walk of the map with its outer end and the side on which it can be
left. -/
structure Route (M : Map) (p : ℂ) (R : ℝ) (o g : ℂ) (σ : ℝ) (l : List ℂ) : Prop where
  head : l.head? = some o
  last : l.getLast? = some g
  map : ∀ z ∈ Trace l, OnMap M z
  near : dist g p ≤ R
  face : σ = -1 ∧ o.re = 0 ∨ σ = 1 ∧ o.re = M.n

/-- **The planar step of Lemma 1.1**: six routes, three to each of two places. -/
lemma routes_false (h : Valid M) {p p' : ℂ} {R : ℝ} (R0 : 0 < R) (far : 2 * R < dist p p')
    (pm : 0 ≤ p.re ∧ p.re ≤ M.n) (pm' : 0 ≤ p'.re ∧ p'.re ≤ M.n) (o o' g g' : Fin 3 → ℂ)
    (σ : Fin 3 → ℝ) (l l' : Fin 3 → List ℂ) (r : ∀ k, Route M p R (o k) (g k) (σ k) (l k))
    (r' : ∀ k, Route M p' R (o' k) (g' k) (σ k) (l' k))
    (source : ∀ k, σ k = -1 → o' k = o k)
    (one : ∀ i j, i ≠ j → σ i = 1 → σ j = -1)
    (away : ∀ k, ∀ z ∈ Trace (l k), R < dist z p')
    (away' : ∀ k, ∀ z ∈ Trace (l' k), R < dist z p)
    (meet : ∀ i j, i ≠ j → ∀ z ∈ Trace (l i), z ∈ Trace (l j) → dist z p < R)
    (meet' : ∀ i j, i ≠ j → ∀ z ∈ Trace (l' i), z ∈ Trace (l' j) → dist z p' < R)
    (cross : ∀ i j, i ≠ j → ∀ z ∈ Trace (l i), z ∉ Trace (l' j))
    (height : ∀ i j, i ≠ j → σ i = -1 → σ j = -1 → (o i).im ≠ (o j).im) : False := by
  set T : ℝ := R + 1 with hT
  have T0 : 0 ≤ T := by linarith
  set f : Fin 3 → ℂ := fun k => o k + ((σ k * T : ℝ) : ℂ) with hf
  set f' : Fin 3 → ℂ := fun k => o' k + ((σ k * T : ℝ) : ℂ) with hf'
  have side : ∀ k, σ k = -1 ∨ σ k = 1 := fun k => (r k).face.imp And.left And.left
  -- a ray leaves the strip
  have outside : ∀ (k : Fin 3) (a : ℂ), (σ k = -1 ∧ a.re = 0 ∨ σ k = 1 ∧ a.re = M.n) →
      ∀ z ∈ Ray a (σ k), 0 ≤ z.re → z.re ≤ M.n → z = a := by
    intro k a ha z hz z0 zn
    obtain ⟨s, s0, zr, zi⟩ := ray_re hz
    have s00 : s = 0 := by
      rcases ha with ⟨e, ar⟩ | ⟨e, ar⟩
      · rw [e, ar] at zr
        linarith
      · rw [e, ar] at zr
        linarith
    refine Complex.ext ?_ zi
    rw [zr, s00, mul_zero, add_zero]
  -- far points
  have farpt : ∀ (k : Fin 3) (a c : ℂ), (σ k = -1 ∧ a.re = 0 ∨ σ k = 1 ∧ a.re = M.n) →
      0 ≤ c.re → c.re ≤ M.n → ∀ z ∈ Ray (a + ((σ k * T : ℝ) : ℂ)) (σ k), R < dist z c := by
    intro k a c ha c0 cn z hz
    obtain ⟨s, s0, zr, -⟩ := ray_re hz
    rw [Complex.add_re, Complex.ofReal_re] at zr
    have h1 := Complex.abs_re_le_norm (z - c)
    rw [← dist_eq_norm, Complex.sub_re] at h1
    refine lt_of_lt_of_le ?_ h1
    rcases ha with ⟨e, ar⟩ | ⟨e, ar⟩
    · rw [e, ar] at zr
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      linarith
    · rw [e, ar] at zr
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      linarith
  have face' : ∀ k, σ k = -1 ∧ (o' k).re = 0 ∨ σ k = 1 ∧ (o' k).re = M.n := fun k => (r' k).face
  -- the walk with its piece of the ray
  have shape : ∀ (p0 g0 a : ℂ) (k : Fin 3) (m : List ℂ), Route M p0 R a g0 (σ k) m →
      ∀ z, z ∈ Trace ((a + ((σ k * T : ℝ) : ℂ)) :: m) ↔
        z ∈ segment ℝ (a + ((σ k * T : ℝ) : ℂ)) a ∨ z ∈ Trace m := by
    intro p0 g0 a k m rm z
    have hd := rm.head
    rcases m with _ | ⟨b, t⟩
    · simp at hd
    · simp only [List.head?_cons, Option.some.injEq] at hd
      subst hd
      rfl
  have on_ray : ∀ (k : Fin 3) (a z : ℂ), z ∈ segment ℝ (a + ((σ k * T : ℝ) : ℂ)) a →
      z ∈ Ray a (σ k) := fun k a z hz => segment_ray T0 rfl hz
  have toward : ∀ (k : Fin 3) (a c : ℂ), (σ k = -1 ∧ a.re = 0 ∨ σ k = 1 ∧ a.re = M.n) →
      0 ≤ c.re → c.re ≤ M.n → ∀ z ∈ Ray a (σ k), dist a c ≤ dist z c := by
    intro k a c ha c0 cn z hz
    refine dist_ray ?_ hz
    rcases ha with ⟨e, ar⟩ | ⟨e, ar⟩
    · exact Or.inr ⟨e, by rw [ar]; exact c0⟩
    · exact Or.inl ⟨e, by rw [ar]; exact cn⟩
  have om : ∀ k, o k ∈ Trace (l k) := fun k => head_mem_trace _ _ (r k).head
  have om' : ∀ k, o' k ∈ Trace (l' k) := fun k => head_mem_trace _ _ (r' k).head
  -- two rays of different routes meet only on the walks
  have rays : ∀ (i j : Fin 3), i ≠ j → ∀ (a b z : ℂ),
      (σ i = -1 ∧ a.re = 0 ∨ σ i = 1 ∧ a.re = M.n) →
      (σ j = -1 ∧ b.re = 0 ∨ σ j = 1 ∧ b.re = M.n) →
      (σ i = -1 → σ j = -1 → a.im ≠ b.im) →
      z ∈ Ray a (σ i) → z ∈ Ray b (σ j) → z = a ∧ z = b := by
    intro i j ij a b z ha hb ne za zb
    by_cases st : 0 ≤ z.re ∧ z.re ≤ M.n
    · exact ⟨outside i a ha z za st.1 st.2, outside j b hb z zb st.1 st.2⟩
    exfalso
    obtain ⟨s, s0, zr, zi⟩ := ray_re za
    obtain ⟨t, t0, wr, wi⟩ := ray_re zb
    have n0 := h.n_nonneg
    rcases ha with ⟨e, ar⟩ | ⟨e, ar⟩ <;> rcases hb with ⟨e', br⟩ | ⟨e', br⟩
    · exact ne e e' (zi.symm.trans wi)
    · rw [e, ar] at zr
      rw [e', br] at wr
      exact st ⟨by linarith, by linarith⟩
    · rw [e, ar] at zr
      rw [e', br] at wr
      exact st ⟨by linarith, by linarith⟩
    · have := one i j ij e
      rw [e'] at this
      norm_num at this
  -- a point of two extended routes of different kinds is on both walks
  have both : ∀ (i j : Fin 3), i ≠ j → ∀ (p0 p1 g0 g1 a b : ℂ) (m n : List ℂ),
      Route M p0 R a g0 (σ i) m → Route M p1 R b g1 (σ j) n →
      (σ i = -1 → σ j = -1 → a.im ≠ b.im) → ∀ z,
      z ∈ Trace ((a + ((σ i * T : ℝ) : ℂ)) :: m) →
      z ∈ Trace ((b + ((σ j * T : ℝ) : ℂ)) :: n) → z ∈ Trace m ∧ z ∈ Trace n := by
    intro i j ij p0 p1 g0 g1 a b m n rm rn ne z z1 z2
    have am : a ∈ Trace m := head_mem_trace _ _ rm.head
    have bn : b ∈ Trace n := head_mem_trace _ _ rn.head
    rcases (shape p0 g0 a i m rm z).1 z1 with u | u <;>
      rcases (shape p1 g1 b j n rn z).1 z2 with v | v
    · obtain ⟨e1, e2⟩ := rays i j ij a b z rm.face rn.face ne (on_ray i a z u) (on_ray j b z v)
      have x1 : z ∈ Trace m := by rw [e1]; exact am
      have x2 : z ∈ Trace n := by rw [e2]; exact bn
      exact ⟨x1, x2⟩
    · have mz := rn.map z v
      have e := outside i a rm.face z (on_ray i a z u) mz.1.1 mz.1.2
      have x1 : z ∈ Trace m := by rw [e]; exact am
      exact ⟨x1, v⟩
    · have mz := rm.map z u
      have e := outside j b rn.face z (on_ray j b z v) mz.1.1 mz.1.2
      have x2 : z ∈ Trace n := by rw [e]; exact bn
      exact ⟨u, x2⟩
    · exact ⟨u, v⟩
  -- a far point of one route is on no other
  have lone : ∀ (i j : Fin 3), i ≠ j → ∀ (p1 g1 a b : ℂ) (n : List ℂ),
      (σ i = -1 ∧ a.re = 0 ∨ σ i = 1 ∧ a.re = M.n) → Route M p1 R b g1 (σ j) n →
      (σ i = -1 → σ j = -1 → a.im ≠ b.im) → ∀ z, z ∈ Ray a (σ i) →
      (z.re < 0 ∨ M.n < z.re) → z ∉ Trace ((b + ((σ j * T : ℝ) : ℂ)) :: n) := by
    intro i j ij p1 g1 a b n ha rn ne z za out z2
    rcases (shape p1 g1 b j n rn z).1 z2 with v | v
    · obtain ⟨-, e⟩ := rays i j ij a b z ha rn.face ne za (on_ray j b z v)
      have := rn.map b (head_mem_trace _ _ rn.head)
      rw [← e] at this
      rcases out with x | x
      · exact absurd this.1.1 (not_le.2 x)
      · exact absurd this.1.2 (not_le.2 x)
    · have := rn.map z v
      rcases out with x | x
      · exact absurd this.1.1 (not_le.2 x)
      · exact absurd this.1.2 (not_le.2 x)
  -- the heights
  have ht : ∀ i j, i ≠ j → σ i = -1 → σ j = -1 → (o i).im ≠ (o j).im := height
  have htb : ∀ i j, i ≠ j → σ i = -1 → σ j = -1 → (o i).im ≠ (o' j).im := by
    intro i j ij a b
    rw [source j b]
    exact ht i j ij a b
  have htc : ∀ i j, i ≠ j → σ i = -1 → σ j = -1 → (o' i).im ≠ (o' j).im := by
    intro i j ij a b
    rw [source i a]
    exact htb i j ij a b
  -- outside the strip beyond a far point
  have beyond : ∀ (k : Fin 3) (a z : ℂ), (σ k = -1 ∧ a.re = 0 ∨ σ k = 1 ∧ a.re = M.n) →
      z ∈ Ray (a + ((σ k * T : ℝ) : ℂ)) (σ k) →
      z ∈ Ray a (σ k) ∧ (z.re < 0 ∨ M.n < z.re) := by
    intro k a z ha hz
    obtain ⟨s, s0, e⟩ := hz
    replace s0 : 0 ≤ s := s0
    refine ⟨⟨T + s, add_nonneg T0 s0, ?_⟩, ?_⟩
    · dsimp only at e ⊢
      rw [← e]
      push_cast
      ring
    · have zr : z.re = a.re + σ k * T + σ k * s := by
        rw [← e, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
      rcases ha with ⟨e1, ar⟩ | ⟨e1, ar⟩
      · rw [e1, ar] at zr
        exact Or.inl (by linarith)
      · rw [e1, ar] at zr
        exact Or.inr (by linarith)
  -- the segment between the two far points of one kind
  have between : ∀ k, ∀ z ∈ segment ℝ (f k) (f' k),
      (σ k = -1 → z = f k) ∧ (σ k = 1 → z.re = M.n + T) := by
    intro k z hz
    constructor
    · intro e
      have : f' k = f k := by
        rw [hf, hf']
        dsimp only
        rw [source k e]
      rw [this, segment_same] at hz
      exact hz
    · intro e
      have a1 : (o k).re = M.n := by
        rcases (r k).face with ⟨x, -⟩ | ⟨-, x⟩
        · rw [e] at x
          norm_num at x
        · exact x
      have a2 : (o' k).re = M.n := by
        rcases face' k with ⟨x, -⟩ | ⟨-, x⟩
        · rw [e] at x
          norm_num at x
        · exact x
      have e1 : f k ∈ {w : ℂ | w.re = M.n + T} := by
        change (o k + ((σ k * T : ℝ) : ℂ)).re = M.n + T
        rw [Complex.add_re, Complex.ofReal_re, e, one_mul, a1]
      have e2 : f' k ∈ {w : ℂ | w.re = M.n + T} := by
        change (o' k + ((σ k * T : ℝ) : ℂ)).re = M.n + T
        rw [Complex.add_re, Complex.ofReal_re, e, one_mul, a2]
      have cv : Convex ℝ {w : ℂ | w.re = M.n + T} :=
        (convex_singleton (M.n + T)).linear_preimage Complex.reLm
      exact cv.segment_subset e1 e2 hz
  -- such a point is on a ray of its kind, outside the strip
  have btw : ∀ k, ∀ z ∈ segment ℝ (f k) (f' k),
      z = f k ∨ (σ k = 1 ∧ z.re = M.n + T) := by
    intro k z hz
    rcases side k with e | e
    · exact Or.inl ((between k z hz).1 e)
    · exact Or.inr ⟨e, (between k z hz).2 e⟩
  have no_walk : ∀ (z : ℂ), (z.re < 0 ∨ M.n < z.re) → ∀ (p1 g1 b : ℂ) (j : Fin 3) (n : List ℂ),
      Route M p1 R b g1 (σ j) n → z ∉ Trace n := by
    intro z out p1 g1 b j n rn hz
    have := rn.map z hz
    rcases out with x | x
    · exact absurd this.1.1 (not_le.2 x)
    · exact absurd this.1.2 (not_le.2 x)
  have seg_out : ∀ i j, i ≠ j → ∀ z ∈ segment ℝ (f i) (f' i),
      z ∉ Trace (f j :: l j) ∧ z ∉ Trace (f' j :: l' j) ∧ z ∉ segment ℝ (f j) (f' j) := by
    intro i j ij z hz
    have zout : z.re < 0 ∨ M.n < z.re := by
      rcases btw i z hz with e | ⟨-, e⟩
      · have := (beyond i (o i) (f i) (r i).face (mem_ray_self _ _)).2
        rw [e]
        exact this
      · exact Or.inr (by rw [e]; linarith)
    have other : ∀ (p1 g1 b : ℂ) (n : List ℂ), Route M p1 R b g1 (σ j) n →
        (σ i = -1 → σ j = -1 → (o i).im ≠ b.im) →
        z ∉ Trace ((b + ((σ j * T : ℝ) : ℂ)) :: n) := by
      intro p1 g1 b n rn ne
      rcases btw i z hz with e | ⟨e1, e2⟩
      · have hb := beyond i (o i) (f i) (r i).face (mem_ray_self _ _)
        rw [← e] at hb
        exact lone i j ij p1 g1 (o i) b n (r i).face rn ne z hb.1 hb.2
      · intro z2
        have e3 := one i j ij e1
        rcases (shape p1 g1 b j n rn z).1 z2 with v | v
        · have rv := on_ray j b z v
          obtain ⟨s, s0, zr, -⟩ := ray_re rv
          have br : b.re = 0 := by
            rcases rn.face with ⟨-, x⟩ | ⟨x, -⟩
            · exact x
            · rw [e3] at x
              norm_num at x
          rw [e3, br] at zr
          have n0 := h.n_nonneg
          linarith
        · exact no_walk z zout _ _ _ _ _ rn v
    refine ⟨other _ _ _ _ (r j) (ht i j ij), other _ _ _ _ (r' j) (htb i j ij), fun hz' => ?_⟩
    have n0 := h.n_nonneg
    rcases btw i z hz with e | ⟨e1, e2⟩
    · rcases btw j z hz' with e' | ⟨e1', e2'⟩
      · have hb := beyond i (o i) (f i) (r i).face (mem_ray_self _ _)
        have hb' := beyond j (o j) (f j) (r j).face (mem_ray_self _ _)
        rw [← e] at hb
        rw [← e'] at hb'
        obtain ⟨x1, x2⟩ := rays i j ij (o i) (o j) z (r i).face (r j).face (ht i j ij) hb.1 hb'.1
        have := (r i).map (o i) (om i)
        rw [← x1] at this
        rcases zout with x | x
        · exact absurd this.1.1 (not_le.2 x)
        · exact absurd this.1.2 (not_le.2 x)
      · have e3 := one j i (Ne.symm ij) e1'
        have zr : z.re = -T := by
          rw [e]
          change (o i + ((σ i * T : ℝ) : ℂ)).re = -T
          have a1 : (o i).re = 0 := by
            rcases (r i).face with ⟨-, x⟩ | ⟨x, -⟩
            · exact x
            · rw [e3] at x
              norm_num at x
          rw [Complex.add_re, Complex.ofReal_re, e3, a1, neg_one_mul, zero_add]
        linarith
    · have e3 := one i j ij e1
      have x := (between j z hz').1 e3
      have zr : z.re = -T := by
        rw [x]
        change (o j + ((σ j * T : ℝ) : ℂ)).re = -T
        have a1 : (o j).re = 0 := by
          rcases (r j).face with ⟨-, y⟩ | ⟨y, -⟩
          · exact y
          · rw [e3] at y
            norm_num at y
        rw [Complex.add_re, Complex.ofReal_re, e3, a1, neg_one_mul, zero_add]
      linarith
  have ext_away : ∀ (k : Fin 3) (p0 g0 a c : ℂ) (m : List ℂ), Route M p0 R a g0 (σ k) m →
      0 ≤ c.re → c.re ≤ M.n → (∀ z ∈ Trace m, R < dist z c) →
      ∀ z ∈ Trace ((a + ((σ k * T : ℝ) : ℂ)) :: m), R < dist z c := by
    intro k p0 g0 a c m rm c0 cn av z hz
    rcases (shape p0 g0 a k m rm z).1 hz with u | u
    · exact (av a (head_mem_trace _ _ rm.head)).trans_le
        (toward k a c rm.face c0 cn z (on_ray k a z u))
    · exact av z u
  have last_cons : ∀ (a g0 : ℂ) (m : List ℂ) (x : ℂ), m.getLast? = some g0 →
      (x :: m).getLast? = some g0 := by
    intro a g0 m x hm
    rw [List.getLast?_cons, hm, Option.getD_some]
  have nf : ∀ (k : Fin 3) (a c : ℂ), (σ k = -1 ∧ a.re = 0 ∨ σ k = 1 ∧ a.re = M.n) →
      0 ≤ c.re → c.re ≤ M.n → R < dist (a + ((σ k * T : ℝ) : ℂ)) c := fun k a c ha c0 cn =>
    farpt k a c ha c0 cn _ (mem_ray_self _ _)
  refine no_two_places R0 far (fun k => f k :: l k) (fun k => f' k :: l' k) f f' g g'
    (fun k => rfl) (fun k => last_cons 0 _ _ _ (r k).last) (fun k => rfl)
    (fun k => last_cons 0 _ _ _ (r' k).last) (fun k => nf k _ _ (r k).face pm.1 pm.2)
    (fun k => nf k _ _ (face' k) pm'.1 pm'.2) (fun k => (r k).near) (fun k => (r' k).near)
    (fun k => ext_away k _ _ _ _ _ (r k) pm'.1 pm'.2 (away k))
    (fun k => ext_away k _ _ _ _ _ (r' k) pm.1 pm.2 (away' k))
    (fun k z hz => ?_) (fun i j ij z z1 z2 => ?_) (fun i j ij z z1 z2 => ?_)
    (fun i j ij z z1 z2 => ?_) seg_out (fun k => Ray (f k) (σ k))
    (fun k => ray_preconnected _ _) (fun k => mem_ray_self _ _)
    (fun k ρ => ray_unbounded _ _ ((side k).symm) ρ)
    (fun k z hz => ⟨farpt k _ _ (r k).face pm.1 pm.2 z hz,
      farpt k _ _ (r k).face pm'.1 pm'.2 z hz⟩) (fun i j ij z hz => ?_)
  · -- the joining segments are far from both discs
    rcases side k with e | e
    · have x := (between k z hz).1 e
      rw [x]
      exact ⟨nf k _ _ (r k).face pm.1 pm.2, nf k _ _ (r k).face pm'.1 pm'.2⟩
    · have x := (between k z hz).2 e
      have key : ∀ c : ℂ, c.re ≤ M.n → R < dist z c := by
        intro c cn
        have h1 := Complex.abs_re_le_norm (z - c)
        rw [← dist_eq_norm, Complex.sub_re, x] at h1
        refine lt_of_lt_of_le ?_ ((le_abs_self _).trans h1)
        linarith
      exact ⟨key p pm.2, key p' pm'.2⟩
  · obtain ⟨x1, x2⟩ := both i j ij _ _ _ _ _ _ _ _ (r i) (r j) (ht i j ij) z z1 z2
    exact meet i j ij z x1 x2
  · obtain ⟨x1, x2⟩ := both i j ij _ _ _ _ _ _ _ _ (r' i) (r' j) (htc i j ij) z z1 z2
    exact meet' i j ij z x1 x2
  · obtain ⟨x1, x2⟩ := both i j ij _ _ _ _ _ _ _ _ (r i) (r' j) (htb i j ij) z z1 z2
    exact cross i j ij z x1 x2
  · obtain ⟨x1, x2⟩ := beyond i (o i) z (r i).face hz
    exact ⟨lone i j ij _ _ _ _ _ (r i).face (r j) (ht i j ij) z x1 x2,
      lone i j ij _ _ _ _ _ (r i).face (r' j) (htb i j ij) z x1 x2, fun hz' => by
        rcases btw j z hz' with e | ⟨e1, e2⟩
        · have hb := beyond j (o j) z (r j).face (by rw [e]; exact mem_ray_self _ _)
          obtain ⟨y1, -⟩ := rays i j ij (o i) (o j) z (r i).face (r j).face (ht i j ij) x1 hb.1
          have := (r i).map (o i) (om i)
          rw [← y1] at this
          rcases x2 with x | x
          · exact absurd this.1.1 (not_le.2 x)
          · exact absurd this.1.2 (not_le.2 x)
        · have e3 := one j i (Ne.symm ij) e1
          obtain ⟨s, s0, zr, -⟩ := ray_re x1
          have br : (o i).re = 0 := by
            rcases (r i).face with ⟨-, x⟩ | ⟨x, -⟩
            · exact x
            · rw [e3] at x
              norm_num at x
          rw [e3, br] at zr
          have n0 := h.n_nonneg
          linarith⟩

end Ch3
end ProximityRoutesKPZ
