module

public import SmoothAsphericalDimFour.Geometry.LAsph
public import SmoothAsphericalDimFour.Geometry.LPoints
public import SmoothAsphericalDimFour.Geometry.Lsharp

/-!
# The history is a history of the graph of `L`

The vertices of the history are the vertices of the triangulated complex `L`, and two of them are
joined at time `0` exactly if they lie in a common triangle.  So the graph of the complex of `L` has
a universal voltage with values in an iterated HNN extension of `ℤ`.
-/

@[expose] public section

noncomputable section

namespace SmoothAsphericalDimFour.Aspherical.LData

open Timed Planes Squares

set_option maxRecDepth 100000

/-! ## The points -/

def ptT (u : ℕ) : ℤ × ℤ × ℤ × ℤ := (ptcTree.get [] (u / 16)).getD (u % 16) (0, 0, 0, 0)

def pt (u : ℕ) : Fin 4 → ℤ := ![(ptT u).1, (ptT u).2.1, (ptT u).2.2.1, (ptT u).2.2.2]

def code (d : Fin 4 → ℤ) : ℕ :=
  (d 0 + 100).toNat + 200 * (d 1 + 100).toNat + 40000 * (d 2 + 100).toNat +
    8000000 * (d 3 + 100).toNat

def index (d : Fin 4 → ℤ) : ℕ := idxTree.get 1360 (code d)

/-! ## The squares -/

def sq (s : ℕ) : Thicken.Cell 4 := squaresL.getD s fun _ ↦ (0, false)

def dirs (q : Thicken.Cell 4) : List (Fin 4) := (List.finRange 4).filter fun l ↦ (q l).2

def d1 (s : ℕ) : Fin 4 := (dirs (sq s)).getD 0 0

def d2 (s : ℕ) : Fin 4 := (dirs (sq s)).getD 1 0

/-- The `cx`-th centre of the `s`-th square. -/
def cen (s cx : ℕ) : Fin 4 → ℤ := fun l ↦
  4 * (sq s l).1 + (if l = d1 s then 2 * ((cx % 2 : ℕ) : ℤ) + 1 else 0) +
    (if l = d2 s then 2 * ((cx / 2 : ℕ) : ℤ) + 1 else 0)

/-- The corner of the square around a centre. -/
def corner (s cx : ℕ) (a b : ℤ) : Fin 4 → ℤ := cen s cx + unit (d1 s) a + unit (d2 s) b

/-- The three vertices of the `k`-th triangle around a centre. -/
def tpts (s cx k : ℕ) : List (Fin 4 → ℤ) :=
  [cen s cx,
    ![corner s cx (-1) (-1), corner s cx 1 (-1), corner s cx 1 1, corner s cx (-1) 1]
      (Fin.ofNat 4 k),
    ![corner s cx 1 (-1), corner s cx 1 1, corner s cx (-1) 1, corner s cx (-1) (-1)]
      (Fin.ofNat 4 k)]

/-! ## The checks -/

def sqOk (s : ℕ) : Bool :=
  decide (d1 s ≠ d2 s) && (List.finRange 4).all (fun l ↦ (sq s l).2 == (l == d1 s || l == d2 s))

def triPtsOk (s : ℕ) : Bool :=
  (List.range 4).all fun cx ↦ (List.range 4).all fun k ↦
    (tpts s cx k).all fun p ↦ (tpts s cx k).all fun p' ↦
      decide (index p < 1360) && decide (pt (index p) = p) &&
        (decide (p = p') || adjb data 0 (index p) (index p'))

def ptOk (u : ℕ) : Bool := index (pt u) == u

def witOk (u : ℕ) : Bool :=
  (data.nb u).all fun e ↦
    ((wtcTree.get [] (u / 8)).getD (u % 8) []).any fun w ↦
      w.1 == e.v && decide (w.2.1 < 175) && decide (w.2.2.1 < 4) && decide (w.2.2.2 < 4) &&
        (tpts w.2.1 w.2.2.1 w.2.2.2).any (fun p ↦ decide (p = pt u)) &&
        (tpts w.2.1 w.2.2.1 w.2.2.2).any (fun p ↦ decide (p = pt e.v))

theorem nonisolated :
    (List.range' 0 1360).all (fun u ↦ !(data.nb u).isEmpty) = true := by decide +kernel

theorem len_squares : squaresL.length = 175 := by decide +kernel

theorem sqok_0 : (List.range' 0 35).all
    sqOk = true := by decide +kernel

theorem sqok_1 : (List.range' 35 35).all
    sqOk = true := by decide +kernel

theorem sqok_2 : (List.range' 70 35).all
    sqOk = true := by decide +kernel

theorem sqok_3 : (List.range' 105 35).all
    sqOk = true := by decide +kernel

theorem sqok_4 : (List.range' 140 35).all
    sqOk = true := by decide +kernel

theorem sqok : ∀ k, 0 ≤ k → k < 175 → sqOk k = true :=
  (glue (of_all sqok_0)
    (glue (of_all sqok_1)
    (glue (of_all sqok_2)
    (glue (of_all sqok_3)
    (of_all sqok_4)))))

theorem tpok_0 : (List.range' 0 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_1 : (List.range' 13 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_2 : (List.range' 26 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_3 : (List.range' 39 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_4 : (List.range' 52 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_5 : (List.range' 65 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_6 : (List.range' 78 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_7 : (List.range' 91 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_8 : (List.range' 104 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_9 : (List.range' 117 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_10 : (List.range' 130 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_11 : (List.range' 143 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_12 : (List.range' 156 13).all
    triPtsOk = true := by decide +kernel

theorem tpok_13 : (List.range' 169 6).all
    triPtsOk = true := by decide +kernel

theorem tpok : ∀ k, 0 ≤ k → k < 175 → triPtsOk k = true :=
  (glue (of_all tpok_0)
    (glue (of_all tpok_1)
    (glue (of_all tpok_2)
    (glue (of_all tpok_3)
    (glue (of_all tpok_4)
    (glue (of_all tpok_5)
    (glue (of_all tpok_6)
    (glue (of_all tpok_7)
    (glue (of_all tpok_8)
    (glue (of_all tpok_9)
    (glue (of_all tpok_10)
    (glue (of_all tpok_11)
    (glue (of_all tpok_12)
    (of_all tpok_13))))))))))))))

theorem ptok_0 : (List.range' 0 170).all
    ptOk = true := by decide +kernel

theorem ptok_1 : (List.range' 170 170).all
    ptOk = true := by decide +kernel

theorem ptok_2 : (List.range' 340 170).all
    ptOk = true := by decide +kernel

theorem ptok_3 : (List.range' 510 170).all
    ptOk = true := by decide +kernel

theorem ptok_4 : (List.range' 680 170).all
    ptOk = true := by decide +kernel

theorem ptok_5 : (List.range' 850 170).all
    ptOk = true := by decide +kernel

theorem ptok_6 : (List.range' 1020 170).all
    ptOk = true := by decide +kernel

theorem ptok_7 : (List.range' 1190 170).all
    ptOk = true := by decide +kernel

theorem ptok : ∀ k, 0 ≤ k → k < 1360 → ptOk k = true :=
  (glue (of_all ptok_0)
    (glue (of_all ptok_1)
    (glue (of_all ptok_2)
    (glue (of_all ptok_3)
    (glue (of_all ptok_4)
    (glue (of_all ptok_5)
    (glue (of_all ptok_6)
    (of_all ptok_7))))))))

theorem witok_0 : (List.range' 0 85).all
    witOk = true := by decide +kernel

theorem witok_1 : (List.range' 85 85).all
    witOk = true := by decide +kernel

theorem witok_2 : (List.range' 170 85).all
    witOk = true := by decide +kernel

theorem witok_3 : (List.range' 255 85).all
    witOk = true := by decide +kernel

theorem witok_4 : (List.range' 340 85).all
    witOk = true := by decide +kernel

theorem witok_5 : (List.range' 425 85).all
    witOk = true := by decide +kernel

theorem witok_6 : (List.range' 510 85).all
    witOk = true := by decide +kernel

theorem witok_7 : (List.range' 595 85).all
    witOk = true := by decide +kernel

theorem witok_8 : (List.range' 680 85).all
    witOk = true := by decide +kernel

theorem witok_9 : (List.range' 765 85).all
    witOk = true := by decide +kernel

theorem witok_10 : (List.range' 850 85).all
    witOk = true := by decide +kernel

theorem witok_11 : (List.range' 935 85).all
    witOk = true := by decide +kernel

theorem witok_12 : (List.range' 1020 85).all
    witOk = true := by decide +kernel

theorem witok_13 : (List.range' 1105 85).all
    witOk = true := by decide +kernel

theorem witok_14 : (List.range' 1190 85).all
    witOk = true := by decide +kernel

theorem witok_15 : (List.range' 1275 85).all
    witOk = true := by decide +kernel

theorem witok : ∀ k, 0 ≤ k → k < 1360 → witOk k = true :=
  (glue (of_all witok_0)
    (glue (of_all witok_1)
    (glue (of_all witok_2)
    (glue (of_all witok_3)
    (glue (of_all witok_4)
    (glue (of_all witok_5)
    (glue (of_all witok_6)
    (glue (of_all witok_7)
    (glue (of_all witok_8)
    (glue (of_all witok_9)
    (glue (of_all witok_10)
    (glue (of_all witok_11)
    (glue (of_all witok_12)
    (glue (of_all witok_13)
    (glue (of_all witok_14)
    (of_all witok_15))))))))))))))))

/-! ## The isomorphism -/

theorem sq_spec {s : ℕ} (h : s < 175) :
    d1 s ≠ d2 s ∧ ∀ l, (sq s l).2 = true ↔ l = d1 s ∨ l = d2 s := by
  have k := sqok s (Nat.zero_le _) h
  simp only [sqOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at k
  refine ⟨k.1, fun l ↦ ?_⟩
  rw [k.2 l (List.mem_finRange l), Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

theorem sq_mem {s : ℕ} (h : s < 175) : sq s ∈ squaresL := by
  have h' : s < squaresL.length := by rw [len_squares]; exact h
  rw [sq, List.getD_eq_getElem _ _ h']
  exact List.getElem_mem h'

theorem cen_mem {s cx : ℕ} (hs : s < 175) (hx : cx < 4) : cen s cx ∈ centresL := by
  obtain ⟨ne, dir⟩ := sq_spec hs
  refine Finset.mem_biUnion.2 ⟨sq s, List.mem_toFinset.2 (sq_mem hs), ?_⟩
  rw [centres, Fintype.mem_piFinset]
  intro l
  have a : cx % 2 = 0 ∨ cx % 2 = 1 := by omega
  have b : cx / 2 = 0 ∨ cx / 2 = 1 := by omega
  by_cases h : (sq s l).2 = true
  · rw [if_pos h, Finset.mem_insert, Finset.mem_singleton, cen]
    rcases (dir l).1 h with rfl | rfl
    · rw [if_pos rfl, if_neg ne]
      rcases a with a | a <;> rw [a] <;> push_cast <;> omega
    · rw [if_neg ne.symm, if_pos rfl]
      rcases b with b | b <;> rw [b] <;> push_cast <;> omega
  · rw [if_neg h, Finset.mem_singleton, cen, if_neg fun e ↦ h ((dir l).2 (Or.inl e)),
      if_neg fun e ↦ h ((dir l).2 (Or.inr e)), add_zero, add_zero]

theorem corner_even {s cx : ℕ} (hs : s < 175) {a b : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (l : Fin 4) : Even (corner s cx a b l) := by
  obtain ⟨ne, -⟩ := sq_spec hs
  rw [Int.even_iff]
  simp only [corner, cen, Pi.add_apply, unit, Pi.single_apply]
  by_cases h1 : l = d1 s
  · have h2 : l ≠ d2 s := h1 ▸ ne
    simp only [if_pos h1, if_neg h2]
    omega
  · by_cases h2 : l = d2 s
    · simp only [if_neg h1, if_pos h2]
      omega
    · simp only [if_neg h1, if_neg h2]
      omega

/-- The three points of a triangle lie in a triangle of `L`. -/
theorem sqSimp_of {s cx k : ℕ} (hs : s < 175) (hx : cx < 4) (hk : k < 4)
    {S : Finset (Fin 4 → ℤ)} (hS : ∀ p ∈ S, p ∈ tpts s cx k) : SqSimp centresL S := by
  obtain ⟨ne, -⟩ := sq_spec hs
  have one : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have neg : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  have step : ∀ (v : Fin 4 → ℤ) (hv : ∀ l, Even (v l)) (i j : Fin 4) (hij : i ≠ j) (σ ς : ℤ)
      (hσ : σ = 1 ∨ σ = -1) (hς : ς = 1 ∨ ς = -1),
      v + (unit i σ + unit j ς) = cen s cx → ∀ w, v + unit i (2 * σ) = w →
      (∀ p ∈ S, p = cen s cx ∨ p = v ∨ p = w) → SqSimp centresL S := by
    intro v hv i j hij σ ς hσ hς hc w hw h
    let t : TriData := ⟨v, i, j, σ, ς, hv, hij, hσ, hς⟩
    refine Or.inr ⟨t, ?_, fun p hp ↦ t.mem_verts.2 ?_⟩
    · change v + (unit i σ + unit j ς) ∈ centresL
      rw [hc]
      exact cen_mem hs hx
    · rcases h p hp with e | e | e
      · exact Or.inr (Or.inr (e.trans hc.symm))
      · exact Or.inl e
      · exact Or.inr (Or.inl (e.trans hw.symm))
  have m : ∀ p ∈ S, p = cen s cx ∨
      p = ![corner s cx (-1) (-1), corner s cx 1 (-1), corner s cx 1 1, corner s cx (-1) 1]
        (Fin.ofNat 4 k) ∨
      p = ![corner s cx 1 (-1), corner s cx 1 1, corner s cx (-1) 1, corner s cx (-1) (-1)]
        (Fin.ofNat 4 k) := fun p hp ↦ by
    simpa [tpts] using hS p hp
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl
  · refine step _ (corner_even hs neg neg) (d1 s) (d2 s) ne 1 1 one one ?_ _ ?_ m <;>
      funext l <;> simp only [corner, Pi.add_apply, unit, Pi.single_apply] <;>
      split_ifs <;> omega
  · refine step _ (corner_even hs one neg) (d2 s) (d1 s) ne.symm 1 (-1) one neg ?_ _ ?_ m <;>
      funext l <;> simp only [corner, Pi.add_apply, unit, Pi.single_apply] <;>
      split_ifs <;> omega
  · refine step _ (corner_even hs one one) (d1 s) (d2 s) ne (-1) (-1) neg neg ?_ _ ?_ m <;>
      funext l <;> simp only [corner, Pi.add_apply, unit, Pi.single_apply] <;>
      split_ifs <;> omega
  · refine step _ (corner_even hs neg one) (d2 s) (d1 s) ne.symm (-1) 1 neg one ?_ _ ?_ m <;>
      funext l <;> simp only [corner, Pi.add_apply, unit, Pi.single_apply] <;>
      split_ifs <;> omega

/-- Every triangle of `L` is one of the listed ones. -/
theorem exists_tpts (t : TriData) (ht : t.centre ∈ centresL) :
    ∃ s < 175, ∃ cx < 4, ∃ k < 4, ∀ p ∈ t.verts, p ∈ tpts s cx k := by
  obtain ⟨q, hq, hc⟩ := Finset.mem_biUnion.1 ht
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hq)
  have hs' : s < 175 := by rw [len_squares] at hs; exact hs
  have eq : squaresL[s] = sq s := (List.getD_eq_getElem _ _ hs).symm
  rw [eq, centres, Fintype.mem_piFinset] at hc
  obtain ⟨ne, dir⟩ := sq_spec hs'
  have c1 := hc (d1 s)
  rw [if_pos ((dir _).2 (Or.inl rfl)), Finset.mem_insert, Finset.mem_singleton] at c1
  have c2 := hc (d2 s)
  rw [if_pos ((dir _).2 (Or.inr rfl)), Finset.mem_insert, Finset.mem_singleton] at c2
  obtain ⟨x, hx, ex⟩ : ∃ x : ℕ, x < 2 ∧ t.centre (d1 s) = 4 * (sq s (d1 s)).1 + 2 * (x : ℤ) + 1 :=
    c1.elim (fun h ↦ ⟨0, by omega, by omega⟩) fun h ↦ ⟨1, by omega, by omega⟩
  obtain ⟨y, hy, ey⟩ : ∃ y : ℕ, y < 2 ∧ t.centre (d2 s) = 4 * (sq s (d2 s)).1 + 2 * (y : ℤ) + 1 :=
    c2.elim (fun h ↦ ⟨0, by omega, by omega⟩) fun h ↦ ⟨1, by omega, by omega⟩
  have a : (x + 2 * y) % 2 = x := by omega
  have b : (x + 2 * y) / 2 = y := by omega
  have hcen : cen s (x + 2 * y) = t.centre := by
    funext l
    rw [cen, a, b]
    by_cases h1 : l = d1 s
    · subst h1
      rw [if_pos rfl, if_neg ne, ex]
      ring
    by_cases h2 : l = d2 s
    · subst h2
      rw [if_neg h1, if_pos rfl, ey]
      ring
    · have := hc l
      rw [if_neg fun h ↦ ((dir l).1 h).elim h1 h2, Finset.mem_singleton] at this
      rw [if_neg h1, if_neg h2, this, add_zero, add_zero]
  -- the two directions of the triangle are those of the square
  have odd : ∀ l, l = t.i ∨ l = t.j → l = d1 s ∨ l = d2 s := by
    intro l hl
    by_contra h
    have := hc l
    rw [if_neg fun k ↦ h ((dir l).1 k), Finset.mem_singleton] at this
    have ev := Int.even_iff.1 (t.even l)
    have e : t.centre l = t.v l + (unit t.i t.σ l + unit t.j t.ς l) := rfl
    simp only [unit, Pi.single_apply] at e
    rcases hl with rfl | rfl
    · rw [if_pos rfl, if_neg t.ne] at e
      rcases t.hσ with h' | h' <;> omega
    · rw [if_neg t.ne.symm, if_pos rfl] at e
      rcases t.hς with h' | h' <;> omega
  have fin : ∀ k < 4, (∀ p, p = t.v ∨ p = t.corner →
      p = ![corner s (x + 2 * y) (-1) (-1), corner s (x + 2 * y) 1 (-1),
        corner s (x + 2 * y) 1 1, corner s (x + 2 * y) (-1) 1] (Fin.ofNat 4 k) ∨
      p = ![corner s (x + 2 * y) 1 (-1), corner s (x + 2 * y) 1 1,
        corner s (x + 2 * y) (-1) 1, corner s (x + 2 * y) (-1) (-1)] (Fin.ofNat 4 k)) →
      ∃ s < 175, ∃ cx < 4, ∃ k < 4, ∀ p ∈ t.verts, p ∈ tpts s cx k := by
    intro k hk h
    refine ⟨s, hs', x + 2 * y, by omega, k, hk, fun p hp ↦ ?_⟩
    rw [tpts, List.mem_cons, List.mem_cons, List.mem_singleton]
    rcases t.mem_verts.1 hp with e | e | e
    · exact Or.inr (h p (Or.inl e))
    · exact Or.inr (h p (Or.inr e))
    · exact Or.inl (e.trans hcen.symm)
  -- the corner and the other corner of the side
  have vert : ∀ a b : ℤ, t.centre = t.v + unit (d1 s) a + unit (d2 s) b →
      t.v = corner s (x + 2 * y) (-a) (-b) := by
    intro a b h
    funext l
    have := congrFun h l
    simp only [corner, hcen, Pi.add_apply, unit, Pi.single_apply] at this ⊢
    split_ifs at this ⊢ <;> omega
  have hcentre : t.centre = t.v + (unit t.i t.σ + unit t.j t.ς) := rfl
  have hcorner : t.corner = t.v + unit t.i (2 * t.σ) := rfl
  have hij : t.i = d1 s ∧ t.j = d2 s ∨ t.i = d2 s ∧ t.j = d1 s := by
    rcases odd t.i (Or.inl rfl) with h | h <;> rcases odd t.j (Or.inr rfl) with h' | h'
    · exact absurd (h.trans h'.symm) t.ne
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) t.ne
  rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have v := vert t.σ t.ς (by rw [hcentre, hi, hj, add_assoc])
    have w : t.corner = corner s (x + 2 * y) t.σ (-t.ς) := by
      rw [hcorner, hi, v]
      funext l
      simp only [corner, Pi.add_apply, unit, Pi.single_apply]
      split_ifs <;> omega
    rcases t.hσ with a | a <;> rcases t.hς with b | b <;> rw [a, b] at v w <;>
      simp only [neg_neg] at v w
    · refine fin 0 (by omega) fun p h ↦ ?_
      rcases h with rfl | rfl
      · exact Or.inl v
      · exact Or.inr w
    · refine fin 2 (by omega) fun p h ↦ ?_
      rcases h with rfl | rfl
      · exact Or.inr v
      · exact Or.inl w
    · refine fin 0 (by omega) fun p h ↦ ?_
      rcases h with rfl | rfl
      · exact Or.inr v
      · exact Or.inl w
    · refine fin 2 (by omega) fun p h ↦ ?_
      rcases h with rfl | rfl
      · exact Or.inl v
      · exact Or.inr w
  · have v := vert t.ς t.σ (by rw [hcentre, hi, hj, add_comm (unit (d2 s) t.σ), add_assoc])
    have w : t.corner = corner s (x + 2 * y) (-t.ς) t.σ := by
      rw [hcorner, hi, v]
      funext l
      simp only [corner, Pi.add_apply, unit, Pi.single_apply]
      split_ifs <;> omega
    rcases t.hσ with a | a <;> rcases t.hς with b | b <;> rw [a, b] at v w <;>
      simp only [neg_neg] at v w
    · refine fin 3 (by omega) fun p h ↦ ?_
      rcases h with rfl | rfl
      · exact Or.inr v
      · exact Or.inl w
    · refine fin 3 (by omega) fun p h ↦ ?_
      rcases h with rfl | rfl
      · exact Or.inl v
      · exact Or.inr w
    · refine fin 1 (by omega) fun p h ↦ ?_
      rcases h with rfl | rfl
      · exact Or.inl v
      · exact Or.inr w
    · refine fin 1 (by omega) fun p h ↦ ?_
      rcases h with rfl | rfl
      · exact Or.inr v
      · exact Or.inl w

theorem pt_index {p : Fin 4 → ℤ} {s cx k : ℕ} (hs : s < 175) (hx : cx < 4) (hk : k < 4)
    {p' : Fin 4 → ℤ} (hp : p ∈ tpts s cx k) (hp' : p' ∈ tpts s cx k) :
    index p < 1360 ∧ pt (index p) = p ∧ (p = p' ∨ adjb data 0 (index p) (index p') = true) := by
  have h := tpok s (Nat.zero_le _) hs
  have h1 := List.all_eq_true.1 h cx (List.mem_range.2 hx)
  have h2 := List.all_eq_true.1 h1 k (List.mem_range.2 hk)
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h2 p hp) p' hp'
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq] at h3
  exact ⟨h3.1.1, h3.1.2, h3.2⟩

theorem pt_mem (u : Fin 1360) : pt u.1 ∈ sqVerts centresL ∧ index (pt u.1) = u.1 := by
  have i : index (pt u.1) = u.1 := by
    simpa [ptOk] using ptok u.1 (Nat.zero_le _) u.2
  refine ⟨?_, i⟩
  rw [mem_sqVerts]
  -- a vertex has a neighbour
  have hne : data.nb u.1 ≠ [] := by
    have h : (List.range' 0 1360).all (fun u ↦ !(data.nb u).isEmpty) = true := nonisolated
    simpa using of_all h u.1 (Nat.zero_le _) (by omega)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have h := witok u.1 (Nat.zero_le _) u.2
  obtain ⟨w, -, hw⟩ := List.any_eq_true.1 (List.all_eq_true.1 h e he)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨⟨-, hs⟩, hx⟩, hk⟩, p, hp, rfl⟩, -⟩ := hw
  have := sqSimp_of hs hx hk (S := {pt u.1}) fun p h ↦ (Finset.mem_singleton.1 h) ▸ hp
  rcases this with k | ⟨t, ht, k⟩
  · exact absurd k (Finset.singleton_ne_empty _)
  · exact ⟨t, ht, k (Finset.mem_singleton_self _)⟩

/-- The vertices of the history are the vertices of `L`. -/
def ptv (u : Fin 1360) : VertL := ⟨pt u.1, (pt_mem u).1⟩

theorem ptv_surj (v : VertL) : ∃ u, ptv u = v := by
  obtain ⟨t, ht, hv⟩ := (mem_sqVerts _).1 v.2
  obtain ⟨s, hs, cx, hx, k, hk, h⟩ := exists_tpts t ht
  have hp := h _ hv
  obtain ⟨h1, h2, -⟩ := pt_index hs hx hk hp hp
  exact ⟨⟨_, h1⟩, Subtype.ext h2⟩

theorem ptv_inj : Function.Injective ptv := fun a b h ↦ by
  have e : pt a.1 = pt b.1 := congrArg Subtype.val h
  exact Fin.ext (by rw [← (pt_mem a).2, ← (pt_mem b).2, e])

/-- **The graph of the history at time `0` is the graph of the complex of `L`.** -/
theorem adj_ptv (D : Geometry.PlaneData ((Fin 4 → ℝ) × ℂ) VertL)
    (hD : ∀ S, D.Simp S ↔ SqSimp centresL (S.map (Function.Embedding.subtype _)))
    (a b : Fin 1360) : D.graph.Adj (ptv a) (ptv b) ↔ (graph data 0).Adj a b := by
  have ne : ptv a ≠ ptv b ↔ a ≠ b := ptv_inj.ne_iff
  have img : ({ptv a, ptv b} : Finset VertL).map (Function.Embedding.subtype _) =
      {pt a.1, pt b.1} := by
    rw [Finset.map_insert, Finset.map_singleton]
    rfl
  change (ptv a ≠ ptv b ∧ D.Simp {ptv a, ptv b}) ↔ _
  rw [ne, hD, img, adj_iff good]
  refine and_congr_right fun hab ↦ ?_
  have hpt : pt a.1 ≠ pt b.1 := fun e ↦ hab (ptv_inj (Subtype.ext e))
  constructor
  · rintro (h | ⟨t, ht, h⟩)
    · exact absurd h (Finset.insert_ne_empty _ _)
    obtain ⟨s, hs, cx, hx, k, hk, m⟩ := exists_tpts t ht
    have ha := m _ (h (Finset.mem_insert_self _ _))
    have hb := m _ (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain ⟨-, -, h3⟩ := pt_index hs hx hk ha hb
    rw [(pt_mem a).2, (pt_mem b).2] at h3
    exact h3.resolve_left hpt
  · intro h
    obtain ⟨e, he, ev, -⟩ := exists_of_adjb h
    have k := witok a.1 (Nat.zero_le _) a.2
    obtain ⟨w, -, hw⟩ := List.any_eq_true.1 (List.all_eq_true.1 k e he)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨-, hs⟩, hx⟩, hk⟩, p, hp, ep⟩, p', hp', ep'⟩ := hw
    refine sqSimp_of hs hx hk fun q hq ↦ ?_
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ep ▸ hp
    · rw [Finset.mem_singleton.1 hq, ← ev]
      exact ep' ▸ hp'

/-- **The graph of `L` has a universal voltage** with values in an iterated HNN extension of `ℤ`. -/
theorem exists_voltage (D : Geometry.PlaneData ((Fin 4 → ℝ) × ℂ) VertL)
    (hD : ∀ S, D.Simp S ↔ SqSimp centresL (S.map (Function.Embedding.subtype _))) :
    ∃ γ : Voltage D.graph G3, γ.IsUniversal := by
  obtain ⟨κ, -, uκ⟩ := universal
  -- from the vertices at time `0` to all numbers
  have all : ∀ u : Fin 1360, u ∈ verts data 0 := fun u ↦ (mem_verts data).2 (Nat.zero_le _)
  let r : VertL → verts data 0 := fun v ↦
    ⟨(ptv_surj v).choose, all _⟩
  let i : verts data 0 → VertL := fun x ↦ ptv x.1
  have ir : ∀ v, i (r v) = v := fun v ↦ (ptv_surj v).choose_spec
  have ri : ∀ x, r (i x) = x := fun x ↦ Subtype.ext (ptv_inj (ir (i x)))
  have cl : ∀ x y : verts data 0, Close D.graph (i x) (i y) ↔
      Close ((graph data 0).induce (verts data 0)) x y := fun x y ↦ by
    refine or_congr ⟨fun h ↦ Subtype.ext (ptv_inj h), fun h ↦ congrArg i h⟩ ?_
    exact adj_ptv D hD _ _
  have fold : IsFold D.graph ((graph data 0).induce (verts data 0)) i r := by
    have c1 : ∀ v w, Close D.graph v w → Close ((graph data 0).induce (verts data 0)) (r v) (r w) :=
      fun v w k ↦ (cl _ _).1 (by rwa [ir, ir])
    refine ⟨ri, fun x y k ↦ (cl x y).2 k, c1, fun v w k ↦ ?_⟩
    rw [ir]
    exact k
  refine ⟨κ.pull fold.back, universal_of_fold fold _ ?_⟩
  have e : (κ.pull fold.back).pull fold.incl = κ := by
    refine Voltage.ext_g ?_
    intro x y
    change κ.g (r (i x)) (r (i y)) = κ.g x y
    rw [ri, ri]
  rw [e]
  exact uκ

end SmoothAsphericalDimFour.Aspherical.LData
