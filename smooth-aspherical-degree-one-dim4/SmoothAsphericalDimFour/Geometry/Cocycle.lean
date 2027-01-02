/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Lsharp

/-!
# The cocycle `n` on `L`

An integer `1`-cocycle on the triangulated complex `L` of the squares that is `0` on `L₁` (the class
`l` of `lem:h`).  It is `1` on 30 directed edges.  The points of `ℤ⁴` are coded by integers; the
cocycle condition is a finite computation.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Planes

open SmoothAsphericalDimFour.Squares SmoothAsphericalDimFour.Geometry

/-- The directed edges on which the cocycle is `1`: `10 ^ 10 * code a + code b`. -/
def cutCodes : List ℤ :=
  [80016080008011609, 80016080008001610, 80216080008011609, 80216080008031609,
   80216080008021610, 80416080008031609, 80416080008041610, 80015090008001610,
   80415090008041610, 80014100008001610, 80014100008001511, 80014100008001412,
   80414100008041610, 80414100008041511, 80013110008001412, 80414120008041511,
   80012120006001212, 80012120007011212, 80012120007001312, 80012120008001412,
   80212120007011212, 80212120006021212, 80212120007031212, 80412120007031212,
   80412120006041212, 80412120007041312, 80414120007041312, 80414120006041412,
   80414120007041512, 80414120008041612]

/-- The weight of a coordinate. -/
def wt (l : Fin 4) : ℤ := 100 ^ (l : ℕ)

/-- The code of a point. -/
def code (v : Fin 4 → ℤ) : ℤ := ∑ l, v l * wt l

/-- The cocycle on codes. -/
def nc (a b : ℤ) : ℤ :=
  (if cutCodes.contains (10000000000 * a + b) then 1 else 0)
    - (if cutCodes.contains (10000000000 * b + a) then 1 else 0)

theorem nc_swap (a b : ℤ) : nc b a = -nc a b := by
  unfold nc
  omega

theorem nc_self (a : ℤ) : nc a a = 0 := by
  unfold nc
  omega

/-- The values of a coordinate of the centres in a square. -/
def vals (s : ℤ × Bool) : List ℤ := if s.2 then [4 * s.1 + 1, 4 * s.1 + 3] else [4 * s.1]

/-- The codes of the centres in a square. -/
def centreCodes (σ : Thicken.Cell 4) : List ℤ :=
  (vals (σ 0)).flatMap fun a => (vals (σ 1)).flatMap fun b => (vals (σ 2)).flatMap fun c =>
    (vals (σ 3)).map fun d => a + 100 * b + 10000 * c + 1000000 * d

/-- The directions of a square. -/
def dirs (σ : Thicken.Cell 4) : List (Fin 4) := [0, 1, 2, 3].filter fun l => (σ l).2

/-- A property of all triangles (corner, corner, centre) of the squares of a list, in codes. -/
def allTri (S : List (Thicken.Cell 4)) (P : ℤ → ℤ → ℤ → Bool) : Bool :=
  S.all fun sq => (centreCodes sq).all fun c => (dirs sq).all fun i => (dirs sq).all fun j =>
    i == j || [(1 : ℤ), -1].all fun a => [(1 : ℤ), -1].all fun b =>
      P (c - a * wt i - b * wt j) (c + a * wt i - b * wt j) c

theorem allTri_split (S : List (Thicken.Cell 4)) (n : ℕ) (P : ℤ → ℤ → ℤ → Bool)
    (h1 : allTri (S.take n) P = true) (h2 : allTri (S.drop n) P = true) : allTri S P = true := by
  unfold allTri at h1 h2 ⊢
  conv_lhs => rw [← List.take_append_drop n S]
  rw [List.all_append, h1, h2, Bool.and_self]

private theorem check_cocycle_0 : allTri ((squaresL.drop 0).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_1 : allTri ((squaresL.drop 10).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_2 : allTri ((squaresL.drop 20).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_3 : allTri ((squaresL.drop 30).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_4 : allTri ((squaresL.drop 40).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_5 : allTri ((squaresL.drop 50).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_6 : allTri ((squaresL.drop 60).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_7 : allTri ((squaresL.drop 70).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_8 : allTri ((squaresL.drop 80).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_9 : allTri ((squaresL.drop 90).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_10 : allTri ((squaresL.drop 100).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_11 : allTri ((squaresL.drop 110).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_12 : allTri ((squaresL.drop 120).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_13 : allTri ((squaresL.drop 130).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_14 : allTri ((squaresL.drop 140).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_15 : allTri ((squaresL.drop 150).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_16 : allTri ((squaresL.drop 160).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

private theorem check_cocycle_17 : allTri ((squaresL.drop 170).take 10)
    (fun v u c => nc v c == nc v u + nc u c) = true := by
  decide +kernel

theorem check_cocycle :
    allTri squaresL (fun v u c => nc v c == nc v u + nc u c) = true := by
  refine allTri_split squaresL 10 _ check_cocycle_0 ?_
  refine allTri_split (squaresL.drop 10) 10 _ check_cocycle_1 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 20) 10 _ check_cocycle_2 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 30) 10 _ check_cocycle_3 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 40) 10 _ check_cocycle_4 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 50) 10 _ check_cocycle_5 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 60) 10 _ check_cocycle_6 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 70) 10 _ check_cocycle_7 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 80) 10 _ check_cocycle_8 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 90) 10 _ check_cocycle_9 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 100) 10 _ check_cocycle_10 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 110) 10 _ check_cocycle_11 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 120) 10 _ check_cocycle_12 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 130) 10 _ check_cocycle_13 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 140) 10 _ check_cocycle_14 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 150) 10 _ check_cocycle_15 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 160) 10 _ check_cocycle_16 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL.drop 170) 10 _ check_cocycle_17 ?_
  rw [List.drop_drop]
  decide +kernel

private theorem check_zero_0 : allTri ((squaresL₁.drop 0).take 10)
    (fun v u c => nc v c == 0 && nc v u == 0 && nc u c == 0) = true := by
  decide +kernel

private theorem check_zero_1 : allTri ((squaresL₁.drop 10).take 10)
    (fun v u c => nc v c == 0 && nc v u == 0 && nc u c == 0) = true := by
  decide +kernel

private theorem check_zero_2 : allTri ((squaresL₁.drop 20).take 10)
    (fun v u c => nc v c == 0 && nc v u == 0 && nc u c == 0) = true := by
  decide +kernel

private theorem check_zero_3 : allTri ((squaresL₁.drop 30).take 10)
    (fun v u c => nc v c == 0 && nc v u == 0 && nc u c == 0) = true := by
  decide +kernel

theorem check_zero :
    allTri squaresL₁ (fun v u c => nc v c == 0 && nc v u == 0 && nc u c == 0) = true := by
  refine allTri_split squaresL₁ 10 _ check_zero_0 ?_
  refine allTri_split (squaresL₁.drop 10) 10 _ check_zero_1 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL₁.drop 20) 10 _ check_zero_2 ?_
  rw [List.drop_drop]
  refine allTri_split (squaresL₁.drop 30) 10 _ check_zero_3 ?_
  rw [List.drop_drop]
  decide +kernel

/-- A cheap equality test of squares. -/
def cellEq (s t : Thicken.Cell 4) : Bool :=
  [(0 : Fin 4), 1, 2, 3].all fun i => (s i).1 == (t i).1 && (s i).2 == (t i).2

theorem eq_of_cellEq {s t : Thicken.Cell 4} (h : cellEq s t = true) : s = t := by
  funext i
  have := List.all_eq_true.1 h i (by fin_cases i <;> simp)
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at this
  exact Prod.ext this.1 this.2

theorem check_subB : (squaresL₁.all fun s => squaresL.any (cellEq s)) = true := by
  decide +kernel

theorem check_sub : ∀ s ∈ squaresL₁, s ∈ squaresL := by
  intro s hs
  obtain ⟨t, ht, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 check_subB s hs)
  rw [eq_of_cellEq h]
  exact ht

-- the elaborator must never evaluate the lists
seal SmoothAsphericalDimFour.Squares.squaresL SmoothAsphericalDimFour.Squares.squaresL₁

theorem biUnion_centres_subset {S T : List (Thicken.Cell 4)} (h : ∀ s ∈ S, s ∈ T) :
    S.toFinset.biUnion centres ⊆ T.toFinset.biUnion centres := by
  refine Finset.biUnion_subset_biUnion_of_subset_left _ fun s hs => ?_
  rw [List.mem_toFinset] at hs ⊢
  exact h s hs

/-- The centres of the squares of `L₁`. -/
def centresL₁ : Finset (Fin 4 → ℤ) := squaresL₁.toFinset.biUnion centres

theorem centresL₁_subset : centresL₁ ⊆ centresL := by
  unfold centresL₁ centresL
  exact biUnion_centres_subset check_sub

theorem code_add_unit (v : Fin 4 → ℤ) (i : Fin 4) (a : ℤ) :
    code (v + unit i a) = code v + a * wt i := by
  unfold code unit
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A triangle of a square of the list satisfies every property that all of them satisfy. -/
theorem of_allTri {S : List (Thicken.Cell 4)} {P : ℤ → ℤ → ℤ → Bool} (h : allTri S P = true)
    (t : TriData) (ht : t.centre ∈ S.toFinset.biUnion centres) :
    P (code t.v) (code t.corner) (code t.centre) = true := by
  obtain ⟨sq, hsq, hc⟩ := Finset.mem_biUnion.1 ht
  rw [List.mem_toFinset] at hsq
  have hcl : ∀ l, t.centre l ∈ vals (sq l) := by
    intro l
    have h1 := Fintype.mem_piFinset.1 hc l
    unfold vals
    split_ifs at h1 ⊢ <;> simpa using h1
  have hcode : code t.centre ∈ centreCodes sq := by
    unfold centreCodes
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨_, hcl 0, _, hcl 1, _, hcl 2, _, hcl 3, ?_⟩
    simp [code, wt, Fin.sum_univ_four]
    ring
  have hodd : ∀ l, ¬ Even (t.centre l) → l ∈ dirs sq := by
    intro l hl
    refine List.mem_filter.2 ⟨by fin_cases l <;> simp, ?_⟩
    have h1 := hcl l
    unfold vals at h1
    split_ifs at h1 with h2
    · exact h2
    · rw [List.mem_singleton] at h1
      refine absurd ?_ hl
      rw [h1]
      exact ⟨2 * (sq l).1, by ring⟩
  have e1 : t.centre = t.v + unit t.i t.σ + unit t.j t.ς := by
    rw [add_assoc]
    rfl
  have e2 : t.corner = t.v + unit t.i (2 * t.σ) := rfl
  have hi : t.i ∈ dirs sq := by
    refine hodd _ fun he => ?_
    have h1 : t.centre t.i = t.v t.i + t.σ := by
      rw [e1]
      simp [unit, t.ne]
    rw [h1, Int.even_add] at he
    have h2 := he.1 (t.even _)
    rcases t.hσ with h | h <;> rw [h] at h2 <;> simp [Int.even_iff] at h2
  have hj : t.j ∈ dirs sq := by
    refine hodd _ fun he => ?_
    have h1 : t.centre t.j = t.v t.j + t.ς := by
      rw [e1]
      simp [unit, t.ne.symm]
    rw [h1, Int.even_add] at he
    have h2 := he.1 (t.even _)
    rcases t.hς with h | h <;> rw [h] at h2 <;> simp [Int.even_iff] at h2
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
    (List.all_eq_true.1 h sq hsq) _ hcode) _ hi) _ hj
  rw [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 t.ne
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1 t.σ (by
    rcases t.hσ with h | h <;> simp [h])) t.ς (by rcases t.hς with h | h <;> simp [h])
  have c1 : code t.v = code t.centre - t.σ * wt t.i - t.ς * wt t.j := by
    rw [e1, code_add_unit, code_add_unit]
    ring
  have c2 : code t.corner = code t.centre + t.σ * wt t.i - t.ς * wt t.j := by
    rw [e1, e2, code_add_unit, code_add_unit, code_add_unit]
    ring
  rw [c1, c2]
  exact h2

/-- The cocycle on the vertices of `L`. -/
def nL (a b : VertL) : ℤ := nc (code a.1) (code b.1)

theorem nL_cocycle (a b c : VertL)
    (h : SqSimp centresL (({a, b, c} : Finset VertL).map (Function.Embedding.subtype _))) :
    nL a c = nL a b + nL b c := by
  rcases h with h | ⟨t, ht, hs⟩
  · exact absurd h (Finset.Nonempty.map (Finset.insert_nonempty _ _)).ne_empty
  unfold centresL at ht
  have key := of_allTri check_cocycle t ht
  rw [beq_iff_eq] at key
  have mem : ∀ x : VertL, x ∈ ({a, b, c} : Finset VertL) →
      code x.1 = code t.v ∨ code x.1 = code t.corner ∨ code x.1 = code t.centre := by
    intro x hx
    have := t.mem_verts.1 (hs ((Finset.mem_map' (Function.Embedding.subtype _)).2 hx))
    rcases this with h | h | h
    · exact Or.inl (congrArg code h)
    · exact Or.inr (Or.inl (congrArg code h))
    · exact Or.inr (Or.inr (congrArg code h))
  have s1 := nc_swap (code t.v) (code t.corner)
  have s2 := nc_swap (code t.v) (code t.centre)
  have s3 := nc_swap (code t.corner) (code t.centre)
  have z1 := nc_self (code t.v)
  have z2 := nc_self (code t.corner)
  have z3 := nc_self (code t.centre)
  unfold nL
  rcases mem a (by simp) with ha | ha | ha <;>
    rcases mem b (by simp) with hb | hb | hb <;>
    rcases mem c (by simp) with hc | hc | hc <;>
    rw [ha, hb, hc] <;> omega

theorem nL_zero (U : Finset VertL)
    (h : SqSimp centresL₁ (U.map (Function.Embedding.subtype _))) :
    ∀ a ∈ U, ∀ b ∈ U, nL a b = 0 := by
  intro a ha b hb
  rcases h with h | ⟨t, ht, hs⟩
  · rw [Finset.map_eq_empty] at h
    rw [h] at ha
    exact absurd ha (Finset.notMem_empty a)
  unfold centresL₁ at ht
  have key := of_allTri check_zero t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at key
  obtain ⟨⟨k1, k2⟩, k3⟩ := key
  have mem : ∀ x : VertL, x ∈ U →
      code x.1 = code t.v ∨ code x.1 = code t.corner ∨ code x.1 = code t.centre := by
    intro x hx
    have := t.mem_verts.1 (hs ((Finset.mem_map' (Function.Embedding.subtype _)).2 hx))
    rcases this with h | h | h
    · exact Or.inl (congrArg code h)
    · exact Or.inr (Or.inl (congrArg code h))
    · exact Or.inr (Or.inr (congrArg code h))
  have s1 := nc_swap (code t.v) (code t.corner)
  have s2 := nc_swap (code t.v) (code t.centre)
  have s3 := nc_swap (code t.corner) (code t.centre)
  have z1 := nc_self (code t.v)
  have z2 := nc_self (code t.corner)
  have z3 := nc_self (code t.centre)
  unfold nL
  rcases mem a ha with ha | ha | ha <;> rcases mem b hb with hb | hb | hb <;>
    rw [ha, hb] <;> omega

/-- The simplices of `L₁`, as simplices of `L`. -/
def SimpL₁ (U : Finset VertL) : Prop :=
  SqSimp centresL₁ (U.map (Function.Embedding.subtype _))

theorem simpL₁_L (U : Finset VertL) (h : SimpL₁ U) :
    SqSimp centresL (U.map (Function.Embedding.subtype _)) := by
  rcases h with h | ⟨t, ht, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, centresL₁_subset ht, hs⟩

end SmoothAsphericalDimFour.Planes
