module

public import SmoothAsphericalDimFour.Geometry.LData
public import SmoothAsphericalDimFour.Aspherical.Congr

/-!
# The complex `L` is aspherical

The graph of the history at time `0` is the graph of the triangulated complex `L`.  Its complex of
cliques is aspherical: the history goes down to a circle by three cuts along circles and by removing
dominated vertices and edges.  The fundamental group is an iterated HNN extension of `ℤ`,
`⟨z, b, x, s | b z b⁻¹ = z², x z⁻¹ x⁻¹ = b, s (z x) s⁻¹ = z⟩`.
-/

@[expose] public section

noncomputable section

namespace SmoothAsphericalDimFour.Aspherical.LData

open Timed

set_option maxRecDepth 100000

/-- Away from the cut edges the letter of the cut does not occur. -/
def oldOk (c j u : ℕ) : Bool :=
  (data.nb u).all fun e ↦ decide (e.d ≤ c) || decide (data.vt u ≤ c) ||
    decide (data.vt e.v ≤ c) || e.w.all fun x ↦ x / 2 != j

/-! ## Gluing ranges -/

theorem of_all {f : ℕ → Bool} {a n : ℕ} (h : (List.range' a n).all f = true) :
    ∀ k, a ≤ k → k < a + n → f k = true := fun k h1 h2 ↦
  List.all_eq_true.1 h k (List.mem_range'_1.2 ⟨h1, h2⟩)

theorem glue {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ k, a ≤ k → k < b → P k)
    (h2 : ∀ k, b ≤ k → k < c → P k) : ∀ k, a ≤ k → k < c → P k := fun k ha hc ↦ by
  by_cases h : k < b
  · exact h1 k ha h
  · exact h2 k (by omega) hc

/-! ## The checks -/

theorem vok_0 : (List.range' 0 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_1 : (List.range' 80 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_2 : (List.range' 160 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_3 : (List.range' 240 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_4 : (List.range' 320 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_5 : (List.range' 400 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_6 : (List.range' 480 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_7 : (List.range' 560 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_8 : (List.range' 640 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_9 : (List.range' 720 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_10 : (List.range' 800 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_11 : (List.range' 880 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_12 : (List.range' 960 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_13 : (List.range' 1040 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_14 : (List.range' 1120 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_15 : (List.range' 1200 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok_16 : (List.range' 1280 80).all
    (vertexOk data) = true := by decide +kernel

theorem vok : ∀ k, 0 ≤ k → k < 1360 → vertexOk data k = true :=
  (glue (of_all vok_0)
    (glue (of_all vok_1)
    (glue (of_all vok_2)
    (glue (of_all vok_3)
    (glue (of_all vok_4)
    (glue (of_all vok_5)
    (glue (of_all vok_6)
    (glue (of_all vok_7)
    (glue (of_all vok_8)
    (glue (of_all vok_9)
    (glue (of_all vok_10)
    (glue (of_all vok_11)
    (glue (of_all vok_12)
    (glue (of_all vok_13)
    (glue (of_all vok_14)
    (glue (of_all vok_15)
    (of_all vok_16)))))))))))))))))

theorem tok_0 : (List.range' 0 80).all
    (triOk data) = true := by decide +kernel

theorem tok_1 : (List.range' 80 80).all
    (triOk data) = true := by decide +kernel

theorem tok_2 : (List.range' 160 80).all
    (triOk data) = true := by decide +kernel

theorem tok_3 : (List.range' 240 80).all
    (triOk data) = true := by decide +kernel

theorem tok_4 : (List.range' 320 80).all
    (triOk data) = true := by decide +kernel

theorem tok_5 : (List.range' 400 80).all
    (triOk data) = true := by decide +kernel

theorem tok_6 : (List.range' 480 80).all
    (triOk data) = true := by decide +kernel

theorem tok_7 : (List.range' 560 80).all
    (triOk data) = true := by decide +kernel

theorem tok_8 : (List.range' 640 80).all
    (triOk data) = true := by decide +kernel

theorem tok_9 : (List.range' 720 80).all
    (triOk data) = true := by decide +kernel

theorem tok_10 : (List.range' 800 80).all
    (triOk data) = true := by decide +kernel

theorem tok_11 : (List.range' 880 80).all
    (triOk data) = true := by decide +kernel

theorem tok_12 : (List.range' 960 80).all
    (triOk data) = true := by decide +kernel

theorem tok_13 : (List.range' 1040 80).all
    (triOk data) = true := by decide +kernel

theorem tok_14 : (List.range' 1120 80).all
    (triOk data) = true := by decide +kernel

theorem tok_15 : (List.range' 1200 80).all
    (triOk data) = true := by decide +kernel

theorem tok_16 : (List.range' 1280 80).all
    (triOk data) = true := by decide +kernel

theorem tok : ∀ k, 0 ≤ k → k < 1360 → triOk data k = true :=
  (glue (of_all tok_0)
    (glue (of_all tok_1)
    (glue (of_all tok_2)
    (glue (of_all tok_3)
    (glue (of_all tok_4)
    (glue (of_all tok_5)
    (glue (of_all tok_6)
    (glue (of_all tok_7)
    (glue (of_all tok_8)
    (glue (of_all tok_9)
    (glue (of_all tok_10)
    (glue (of_all tok_11)
    (glue (of_all tok_12)
    (glue (of_all tok_13)
    (glue (of_all tok_14)
    (glue (of_all tok_15)
    (of_all tok_16)))))))))))))))))

theorem mok1_0 : (List.range' 1 100).all
    (moveOk data) = true := by decide +kernel

theorem mok1_1 : (List.range' 101 100).all
    (moveOk data) = true := by decide +kernel

theorem mok1_2 : (List.range' 201 100).all
    (moveOk data) = true := by decide +kernel

theorem mok1_3 : (List.range' 301 100).all
    (moveOk data) = true := by decide +kernel

theorem mok1_4 : (List.range' 401 100).all
    (moveOk data) = true := by decide +kernel

theorem mok1_5 : (List.range' 501 100).all
    (moveOk data) = true := by decide +kernel

theorem mok1_6 : (List.range' 601 100).all
    (moveOk data) = true := by decide +kernel

theorem mok1_7 : (List.range' 701 100).all
    (moveOk data) = true := by decide +kernel

theorem mok1_8 : (List.range' 801 26).all
    (moveOk data) = true := by decide +kernel

theorem mok1 : ∀ k, 1 ≤ k → k < 827 → moveOk data k = true :=
  (glue (of_all mok1_0)
    (glue (of_all mok1_1)
    (glue (of_all mok1_2)
    (glue (of_all mok1_3)
    (glue (of_all mok1_4)
    (glue (of_all mok1_5)
    (glue (of_all mok1_6)
    (glue (of_all mok1_7)
    (of_all mok1_8)))))))))

theorem mok2_0 : (List.range' 828 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_1 : (List.range' 928 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_2 : (List.range' 1028 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_3 : (List.range' 1128 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_4 : (List.range' 1228 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_5 : (List.range' 1328 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_6 : (List.range' 1428 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_7 : (List.range' 1528 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_8 : (List.range' 1628 100).all
    (moveOk data) = true := by decide +kernel

theorem mok2_9 : (List.range' 1728 99).all
    (moveOk data) = true := by decide +kernel

theorem mok2 : ∀ k, 828 ≤ k → k < 1827 → moveOk data k = true :=
  (glue (of_all mok2_0)
    (glue (of_all mok2_1)
    (glue (of_all mok2_2)
    (glue (of_all mok2_3)
    (glue (of_all mok2_4)
    (glue (of_all mok2_5)
    (glue (of_all mok2_6)
    (glue (of_all mok2_7)
    (glue (of_all mok2_8)
    (of_all mok2_9))))))))))

theorem mok3_0 : (List.range' 1828 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_1 : (List.range' 1928 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_2 : (List.range' 2028 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_3 : (List.range' 2128 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_4 : (List.range' 2228 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_5 : (List.range' 2328 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_6 : (List.range' 2428 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_7 : (List.range' 2528 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_8 : (List.range' 2628 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_9 : (List.range' 2728 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_10 : (List.range' 2828 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_11 : (List.range' 2928 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_12 : (List.range' 3028 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_13 : (List.range' 3128 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_14 : (List.range' 3228 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_15 : (List.range' 3328 100).all
    (moveOk data) = true := by decide +kernel

theorem mok3_16 : (List.range' 3428 39).all
    (moveOk data) = true := by decide +kernel

theorem mok3 : ∀ k, 1828 ≤ k → k < 3467 → moveOk data k = true :=
  (glue (of_all mok3_0)
    (glue (of_all mok3_1)
    (glue (of_all mok3_2)
    (glue (of_all mok3_3)
    (glue (of_all mok3_4)
    (glue (of_all mok3_5)
    (glue (of_all mok3_6)
    (glue (of_all mok3_7)
    (glue (of_all mok3_8)
    (glue (of_all mok3_9)
    (glue (of_all mok3_10)
    (glue (of_all mok3_11)
    (glue (of_all mok3_12)
    (glue (of_all mok3_13)
    (glue (of_all mok3_14)
    (glue (of_all mok3_15)
    (of_all mok3_16)))))))))))))))))

theorem same0_0 : (List.range' 0 170).all
    (cutSame data 0 a0 b0) = true := by decide +kernel

theorem same0_1 : (List.range' 170 170).all
    (cutSame data 0 a0 b0) = true := by decide +kernel

theorem same0_2 : (List.range' 340 170).all
    (cutSame data 0 a0 b0) = true := by decide +kernel

theorem same0_3 : (List.range' 510 170).all
    (cutSame data 0 a0 b0) = true := by decide +kernel

theorem same0_4 : (List.range' 680 170).all
    (cutSame data 0 a0 b0) = true := by decide +kernel

theorem same0_5 : (List.range' 850 170).all
    (cutSame data 0 a0 b0) = true := by decide +kernel

theorem same0_6 : (List.range' 1020 170).all
    (cutSame data 0 a0 b0) = true := by decide +kernel

theorem same0_7 : (List.range' 1190 170).all
    (cutSame data 0 a0 b0) = true := by decide +kernel

theorem same0 : ∀ k, 0 ≤ k → k < 1360 → cutSame data 0 a0 b0 k = true :=
  (glue (of_all same0_0)
    (glue (of_all same0_1)
    (glue (of_all same0_2)
    (glue (of_all same0_3)
    (glue (of_all same0_4)
    (glue (of_all same0_5)
    (glue (of_all same0_6)
    (of_all same0_7))))))))

theorem side0_0 : (List.range' 0 56).all
    (cutSide data 0 a0 b0) = true := by decide +kernel

theorem side0_1 : (List.range' 56 4).all
    (cutSide data 0 a0 b0) = true := by decide +kernel

theorem side0 : ∀ k, 0 ≤ k → k < 60 → cutSide data 0 a0 b0 k = true :=
  (glue (of_all side0_0)
    (of_all side0_1))

theorem pairs0_0 : (List.range' 0 28).all
    (cutPairs data 0 a0 b0) = true := by decide +kernel

theorem pairs0_1 : (List.range' 28 28).all
    (cutPairs data 0 a0 b0) = true := by decide +kernel

theorem pairs0_2 : (List.range' 56 4).all
    (cutPairs data 0 a0 b0) = true := by decide +kernel

theorem pairs0 : ∀ k, 0 ≤ k → k < 60 → cutPairs data 0 a0 b0 k = true :=
  (glue (of_all pairs0_0)
    (glue (of_all pairs0_1)
    (of_all pairs0_2)))

theorem old0_0 : (List.range' 0 170).all
    (oldOk 0 1) = true := by decide +kernel

theorem old0_1 : (List.range' 170 170).all
    (oldOk 0 1) = true := by decide +kernel

theorem old0_2 : (List.range' 340 170).all
    (oldOk 0 1) = true := by decide +kernel

theorem old0_3 : (List.range' 510 170).all
    (oldOk 0 1) = true := by decide +kernel

theorem old0_4 : (List.range' 680 170).all
    (oldOk 0 1) = true := by decide +kernel

theorem old0_5 : (List.range' 850 170).all
    (oldOk 0 1) = true := by decide +kernel

theorem old0_6 : (List.range' 1020 170).all
    (oldOk 0 1) = true := by decide +kernel

theorem old0_7 : (List.range' 1190 170).all
    (oldOk 0 1) = true := by decide +kernel

theorem old0 : ∀ k, 0 ≤ k → k < 1360 → oldOk 0 1 k = true :=
  (glue (of_all old0_0)
    (glue (of_all old0_1)
    (glue (of_all old0_2)
    (glue (of_all old0_3)
    (glue (of_all old0_4)
    (glue (of_all old0_5)
    (glue (of_all old0_6)
    (of_all old0_7))))))))

theorem ends0 : cutEnds data 0 a0 b0 = true := by decide +kernel

theorem same1_0 : (List.range' 0 170).all
    (cutSame data 827 a1 b1) = true := by decide +kernel

theorem same1_1 : (List.range' 170 170).all
    (cutSame data 827 a1 b1) = true := by decide +kernel

theorem same1_2 : (List.range' 340 170).all
    (cutSame data 827 a1 b1) = true := by decide +kernel

theorem same1_3 : (List.range' 510 170).all
    (cutSame data 827 a1 b1) = true := by decide +kernel

theorem same1_4 : (List.range' 680 170).all
    (cutSame data 827 a1 b1) = true := by decide +kernel

theorem same1_5 : (List.range' 850 170).all
    (cutSame data 827 a1 b1) = true := by decide +kernel

theorem same1_6 : (List.range' 1020 170).all
    (cutSame data 827 a1 b1) = true := by decide +kernel

theorem same1_7 : (List.range' 1190 170).all
    (cutSame data 827 a1 b1) = true := by decide +kernel

theorem same1 : ∀ k, 0 ≤ k → k < 1360 → cutSame data 827 a1 b1 k = true :=
  (glue (of_all same1_0)
    (glue (of_all same1_1)
    (glue (of_all same1_2)
    (glue (of_all same1_3)
    (glue (of_all same1_4)
    (glue (of_all same1_5)
    (glue (of_all same1_6)
    (of_all same1_7))))))))

theorem side1_0 : (List.range' 0 36).all
    (cutSide data 827 a1 b1) = true := by decide +kernel

theorem side1 : ∀ k, 0 ≤ k → k < 36 → cutSide data 827 a1 b1 k = true :=
  (of_all side1_0)

theorem pairs1_0 : (List.range' 0 28).all
    (cutPairs data 827 a1 b1) = true := by decide +kernel

theorem pairs1_1 : (List.range' 28 8).all
    (cutPairs data 827 a1 b1) = true := by decide +kernel

theorem pairs1 : ∀ k, 0 ≤ k → k < 36 → cutPairs data 827 a1 b1 k = true :=
  (glue (of_all pairs1_0)
    (of_all pairs1_1))

theorem old1_0 : (List.range' 0 170).all
    (oldOk 827 2) = true := by decide +kernel

theorem old1_1 : (List.range' 170 170).all
    (oldOk 827 2) = true := by decide +kernel

theorem old1_2 : (List.range' 340 170).all
    (oldOk 827 2) = true := by decide +kernel

theorem old1_3 : (List.range' 510 170).all
    (oldOk 827 2) = true := by decide +kernel

theorem old1_4 : (List.range' 680 170).all
    (oldOk 827 2) = true := by decide +kernel

theorem old1_5 : (List.range' 850 170).all
    (oldOk 827 2) = true := by decide +kernel

theorem old1_6 : (List.range' 1020 170).all
    (oldOk 827 2) = true := by decide +kernel

theorem old1_7 : (List.range' 1190 170).all
    (oldOk 827 2) = true := by decide +kernel

theorem old1 : ∀ k, 0 ≤ k → k < 1360 → oldOk 827 2 k = true :=
  (glue (of_all old1_0)
    (glue (of_all old1_1)
    (glue (of_all old1_2)
    (glue (of_all old1_3)
    (glue (of_all old1_4)
    (glue (of_all old1_5)
    (glue (of_all old1_6)
    (of_all old1_7))))))))

theorem ends1 : cutEnds data 827 a1 b1 = true := by decide +kernel

theorem same2_0 : (List.range' 0 170).all
    (cutSame data 1827 a2 b2) = true := by decide +kernel

theorem same2_1 : (List.range' 170 170).all
    (cutSame data 1827 a2 b2) = true := by decide +kernel

theorem same2_2 : (List.range' 340 170).all
    (cutSame data 1827 a2 b2) = true := by decide +kernel

theorem same2_3 : (List.range' 510 170).all
    (cutSame data 1827 a2 b2) = true := by decide +kernel

theorem same2_4 : (List.range' 680 170).all
    (cutSame data 1827 a2 b2) = true := by decide +kernel

theorem same2_5 : (List.range' 850 170).all
    (cutSame data 1827 a2 b2) = true := by decide +kernel

theorem same2_6 : (List.range' 1020 170).all
    (cutSame data 1827 a2 b2) = true := by decide +kernel

theorem same2_7 : (List.range' 1190 170).all
    (cutSame data 1827 a2 b2) = true := by decide +kernel

theorem same2 : ∀ k, 0 ≤ k → k < 1360 → cutSame data 1827 a2 b2 k = true :=
  (glue (of_all same2_0)
    (glue (of_all same2_1)
    (glue (of_all same2_2)
    (glue (of_all same2_3)
    (glue (of_all same2_4)
    (glue (of_all same2_5)
    (glue (of_all same2_6)
    (of_all same2_7))))))))

theorem side2_0 : (List.range' 0 56).all
    (cutSide data 1827 a2 b2) = true := by decide +kernel

theorem side2_1 : (List.range' 56 56).all
    (cutSide data 1827 a2 b2) = true := by decide +kernel

theorem side2_2 : (List.range' 112 56).all
    (cutSide data 1827 a2 b2) = true := by decide +kernel

theorem side2 : ∀ k, 0 ≤ k → k < 168 → cutSide data 1827 a2 b2 k = true :=
  (glue (of_all side2_0)
    (glue (of_all side2_1)
    (of_all side2_2)))

theorem pairs2_0 : (List.range' 0 28).all
    (cutPairs data 1827 a2 b2) = true := by decide +kernel

theorem pairs2_1 : (List.range' 28 28).all
    (cutPairs data 1827 a2 b2) = true := by decide +kernel

theorem pairs2_2 : (List.range' 56 28).all
    (cutPairs data 1827 a2 b2) = true := by decide +kernel

theorem pairs2_3 : (List.range' 84 28).all
    (cutPairs data 1827 a2 b2) = true := by decide +kernel

theorem pairs2_4 : (List.range' 112 28).all
    (cutPairs data 1827 a2 b2) = true := by decide +kernel

theorem pairs2_5 : (List.range' 140 28).all
    (cutPairs data 1827 a2 b2) = true := by decide +kernel

theorem pairs2 : ∀ k, 0 ≤ k → k < 168 → cutPairs data 1827 a2 b2 k = true :=
  (glue (of_all pairs2_0)
    (glue (of_all pairs2_1)
    (glue (of_all pairs2_2)
    (glue (of_all pairs2_3)
    (glue (of_all pairs2_4)
    (of_all pairs2_5))))))

theorem old2_0 : (List.range' 0 170).all
    (oldOk 1827 3) = true := by decide +kernel

theorem old2_1 : (List.range' 170 170).all
    (oldOk 1827 3) = true := by decide +kernel

theorem old2_2 : (List.range' 340 170).all
    (oldOk 1827 3) = true := by decide +kernel

theorem old2_3 : (List.range' 510 170).all
    (oldOk 1827 3) = true := by decide +kernel

theorem old2_4 : (List.range' 680 170).all
    (oldOk 1827 3) = true := by decide +kernel

theorem old2_5 : (List.range' 850 170).all
    (oldOk 1827 3) = true := by decide +kernel

theorem old2_6 : (List.range' 1020 170).all
    (oldOk 1827 3) = true := by decide +kernel

theorem old2_7 : (List.range' 1190 170).all
    (oldOk 1827 3) = true := by decide +kernel

theorem old2 : ∀ k, 0 ≤ k → k < 1360 → oldOk 1827 3 k = true :=
  (glue (of_all old2_0)
    (glue (of_all old2_1)
    (glue (of_all old2_2)
    (glue (of_all old2_3)
    (glue (of_all old2_4)
    (glue (of_all old2_5)
    (glue (of_all old2_6)
    (of_all old2_7))))))))

theorem ends2 : cutEnds data 1827 a2 b2 = true := by decide +kernel

theorem good : Good data where
  vertex u h := vok u (Nat.zero_le _) h
  tri u h := tok u (Nat.zero_le _) h
  mpos k h := if_neg (not_lt.2 h)

/-! ## The groups -/

theorem zpowers_int {k : ℤ} (hk : k ≠ 0) :
    Function.Injective (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd k)) := by
  intro x y e
  have h := congrArg Multiplicative.toAdd e
  rw [zpowersHom_apply, zpowersHom_apply, toAdd_zpow, toAdd_zpow, toAdd_ofAdd, smul_eq_mul,
    smul_eq_mul] at h
  exact Multiplicative.toAdd.injective (mul_right_cancel₀ hk h)

theorem zpowers_count {G : Type} [Group G] {a : G} (F : G →* Multiplicative ℤ)
    (h : F a = Multiplicative.ofAdd 1) : Function.Injective (zpowersHom G a) := by
  intro x y e
  have e' := congrArg F e
  rw [zpowersHom_apply, zpowersHom_apply, map_zpow, map_zpow, h] at e'
  exact zpowers_int one_ne_zero e'

/-- The values of the letters before the first extension. -/
def g0 : ℕ → Multiplicative ℤ := fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else 1

theorem inf0A : Function.Injective (zpowersHom (Multiplicative ℤ) (eval g0 [0, 0])) := by
  have e : eval g0 [0, 0] = Multiplicative.ofAdd (2 : ℤ) := by
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g0, ← ofAdd_add]
  rw [e]
  exact zpowers_int two_ne_zero

theorem inf0B : Function.Injective (zpowersHom (Multiplicative ℤ) (eval g0 [0])) := by
  have e : eval g0 [0] = Multiplicative.ofAdd (1 : ℤ) := by simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g0]
  rw [e]
  exact zpowers_int one_ne_zero

abbrev G1 : Type := Letter inf0B inf0A

def g1 : ℕ → G1 := fun i ↦ if i = 3 then HNNExtension.t else HNNExtension.of (g0 i)

theorem inf1A : Function.Injective (zpowersHom G1 (eval g1 [1])) := by
  have e : eval g1 [1] = HNNExtension.of (Multiplicative.ofAdd (-1 : ℤ)) := by
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g1, g0]
    rw [← map_inv]
    rfl
  rw [e]
  exact zpowers_of (HNNExtension.of_injective _) (zpowers_int (by norm_num))

theorem inf1B : Function.Injective (zpowersHom G1 (eval g1 [6])) := by
  have e : eval g1 [6] = (HNNExtension.t : G1) := by simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g1]
  rw [e]
  exact zpowers_t _ _

abbrev G2 : Type := Letter inf1B inf1A

def g2 : ℕ → G2 := fun i ↦ if i = 2 then HNNExtension.t else HNNExtension.of (g1 i)

theorem inf2A : Function.Injective (zpowersHom G2 (eval g2 [0])) := by
  have e : eval g2 [0] = HNNExtension.of (HNNExtension.of (Multiplicative.ofAdd (1 : ℤ)) : G1) := by
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g2, g1, g0]
  rw [e]
  exact zpowers_of (HNNExtension.of_injective _)
    (zpowers_of (HNNExtension.of_injective _) (zpowers_int one_ne_zero))

theorem inf2B : Function.Injective (zpowersHom G2 (eval g2 [0, 4])) := by
  obtain ⟨F, hF, ht⟩ := letter_lift inf1B inf1A (1 : G1 →* Multiplicative ℤ)
    (Multiplicative.ofAdd 1) fun x ↦ by
      rw [MonoidHom.one_apply, MonoidHom.one_apply, one_mul, mul_one]
  refine zpowers_count F ?_
  have e : eval g2 [0, 4] = HNNExtension.of (g1 0) * (HNNExtension.t : G2) := by
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g2]
  have o : F (HNNExtension.of (g1 0)) = 1 := by
    rw [← MonoidHom.comp_apply, hF, MonoidHom.one_apply]
  rw [e, map_mul, o, ht, one_mul]

abbrev G3 : Type := Letter inf2B inf2A

def g3 : ℕ → G3 := fun i ↦ if i = 1 then HNNExtension.t else HNNExtension.of (g2 i)

/-! ## The relators -/

/-- `t B t⁻¹ = A` in the extension. -/
theorem letter_conj {Γ : Type} [Group Γ] {A B : Γ} (ha : Function.Injective (zpowersHom Γ A))
    (hb : Function.Injective (zpowersHom Γ B)) :
    (HNNExtension.t : Letter hb ha) * HNNExtension.of B =
      HNNExtension.of A * HNNExtension.t := by
  have h := letter_rel hb ha (Multiplicative.ofAdd 1)
  rwa [zpowersHom_one, zpowersHom_one] at h

theorem letter_conj' {Γ : Type} [Group Γ] {A B A' B' : Γ}
    (ha : Function.Injective (zpowersHom Γ A)) (hb : Function.Injective (zpowersHom Γ B))
    (eA : A = A') (eB : B = B') :
    (HNNExtension.t : Letter hb ha) * HNNExtension.of B' =
      HNNExtension.of A' * HNNExtension.t := by
  subst eA eB
  exact letter_conj ha hb

theorem old_of {Γ Γ' : Type} [Group Γ] [Group Γ'] (ι : Γ →* Γ') (g : ℕ → Γ) (g' : ℕ → Γ') (j : ℕ)
    (h : ∀ i, i ≠ j → g' i = ι (g i)) (w : List ℕ) (hw : (w.all fun x ↦ x / 2 != j) = true) :
    eval g' w = ι (eval g w) := by
  induction w with
  | nil => simp [eval]
  | cons x w ih =>
    rw [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hw
    have e : val g' x = ι (val g x) := by
      unfold val
      rw [h _ hw.1]
      split_ifs <;> simp
    rw [eval_cons, eval_cons, map_mul, e, ih hw.2]

theorem lift1 (w : List ℕ) (hw : (w.all fun x ↦ x / 2 != 3) = true) :
    eval g1 w = (HNNExtension.of : _ →* G1) (eval g0 w) :=
  old_of _ g0 g1 3 (fun _ h ↦ if_neg h) w hw

theorem lift2 (w : List ℕ) (hw : (w.all fun x ↦ x / 2 != 2) = true) :
    eval g2 w = (HNNExtension.of : _ →* G2) (eval g1 w) :=
  old_of _ g1 g2 2 (fun _ h ↦ if_neg h) w hw

theorem lift3 (w : List ℕ) (hw : (w.all fun x ↦ x / 2 != 1) = true) :
    eval g3 w = (HNNExtension.of : _ →* G3) (eval g2 w) :=
  old_of _ g2 g3 1 (fun _ h ↦ if_neg h) w hw

theorem rel1 : eval g1 [6, 1, 7, 0, 0] = 1 := by
  have h := letter_conj inf0A inf0B
  have a : eval g0 [0, 0] = Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd 1 := by
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g0]
  have b : eval g0 [0] = Multiplicative.ofAdd (1 : ℤ) := by simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g0]
  have e : eval g1 [6, 1, 7, 0, 0] =
      (HNNExtension.t : G1) * (HNNExtension.of (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
        (HNNExtension.t : G1)⁻¹ * (HNNExtension.of (Multiplicative.ofAdd (1 : ℤ)) *
          HNNExtension.of (Multiplicative.ofAdd (1 : ℤ))) := by
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g1, g0, mul_assoc]
  have h' : (HNNExtension.t : G1) * HNNExtension.of (Multiplicative.ofAdd (1 : ℤ)) *
      (HNNExtension.t : G1)⁻¹ = HNNExtension.of (Multiplicative.ofAdd (1 : ℤ)) *
        HNNExtension.of (Multiplicative.ofAdd (1 : ℤ)) := by
    rw [← map_mul, ← a, ← b, h, mul_inv_cancel_right]
  rw [e, ← h']
  group

theorem rel2 : eval g2 [0, 4, 6, 5] = 1 := by
  have a : eval g1 [1] = (g1 0)⁻¹ := by simp [List.prod_cons, List.prod_nil, mul_one, eval, val]
  have b : eval g1 [6] = g1 3 := by simp [List.prod_cons, List.prod_nil, mul_one, eval, val]
  have h := letter_conj' inf1A inf1B a b
  have e : eval g2 [0, 4, 6, 5] = HNNExtension.of (g1 0) *
      ((HNNExtension.t : G2) * HNNExtension.of (g1 3)) * (HNNExtension.t : G2)⁻¹ := by
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g2, mul_assoc]
  rw [e, h, map_inv]
  group

theorem rel3 : eval g3 [2, 5, 1, 3, 0] = 1 := by
  have a : eval g2 [0] = g2 0 := by simp [List.prod_cons, List.prod_nil, mul_one, eval, val]
  have b : eval g2 [0, 4] = g2 0 * g2 2 := by simp [List.prod_cons, List.prod_nil, mul_one, eval, val]
  have h := letter_conj' inf2A inf2B a b
  have e : eval g3 [2, 5, 1, 3, 0] = (HNNExtension.t : G3) * (HNNExtension.of (g2 0 * g2 2))⁻¹ *
      (HNNExtension.t : G3)⁻¹ * HNNExtension.of (g2 0) := by
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g3, mul_assoc]
  have h' : (HNNExtension.t : G3) * HNNExtension.of (g2 0 * g2 2) * (HNNExtension.t : G3)⁻¹ =
      HNNExtension.of (g2 0) := by
    rw [h, mul_inv_cancel_right]
  rw [e, ← h']
  group

theorem hr1 {t : ℕ} (ht : 827 < t) : ∀ r ∈ data.rels, t ≤ r.1 → eval g1 r.2 = 1 := by
  intro r hr h
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact absurd h (by simp only; omega)
  · exact rel1
  · exact absurd h (by simp only; omega)

theorem hr2 {t : ℕ} (ht : 0 < t) : ∀ r ∈ data.rels, t ≤ r.1 → eval g2 r.2 = 1 := by
  intro r hr h
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact rel2
  · exact (lift2 [6, 1, 7, 0, 0] (by decide)).trans (by rw [rel1, map_one])
  · exact absurd h (by simp only; omega)

theorem hr3 : ∀ r ∈ data.rels, 0 ≤ r.1 → eval g3 r.2 = 1 := by
  intro r hr _
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (lift3 [0, 4, 6, 5] (by decide)).trans (by rw [rel2, map_one])
  · have q : eval g2 [6, 1, 7, 0, 0] = 1 :=
      (lift2 [6, 1, 7, 0, 0] (by decide)).trans (by rw [rel1, map_one])
    exact (lift3 [6, 1, 7, 0, 0] (by decide)).trans (by rw [q, map_one])
  · exact rel3

theorem hr0 {t : ℕ} (ht : 1827 < t) : ∀ r ∈ data.rels, t ≤ r.1 → eval g0 r.2 = 1 := by
  intro r hr h
  simp only [data, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact absurd h (by simp only; omega)

/-! ## The circle at the end -/

def ringAt (i : ℕ) : ℕ := ring.getD i 0

theorem ring_cover : (List.range' 0 1360).all
    (fun u ↦ decide (data.vt u < 3467) || (decide (ring.idxOf u < 25) &&
      ringAt (ring.idxOf u) == u)) = true := by decide +kernel

theorem ring_in : (List.range' 0 25).all
    (fun i ↦ decide (ringAt i < 1360) && decide (3467 ≤ data.vt (ringAt i)) &&
      ring.idxOf (ringAt i) == i) = true := by decide +kernel

theorem ring_adj : (List.range' 0 25).all (fun i ↦ (List.range' 0 25).all fun j ↦
    (i == j) || (adjb data 3467 (ringAt i) (ringAt j) == ringb 25 i j &&
      (!(ringb 25 i j) || lab data (ringAt i) (ringAt j) ==
        if i = 24 ∧ j = 0 then [0] else if j = 24 ∧ i = 0 then [1] else []))) = true := by
  decide +kernel

theorem ringAt_spec (i : Fin 25) : ringAt i.1 < 1360 ∧ 3467 ≤ data.vt (ringAt i.1) ∧
    ring.idxOf (ringAt i.1) = i.1 := by
  have h := of_all ring_in i.1 (Nat.zero_le _) (by omega)
  simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using h

theorem end_universal : U data g0 3467 (verts data 3467) := by
  refine ⟨voltage good g0 3467 (hr0 (by norm_num)), fun _ _ ↦ rfl, ?_⟩
  let i : Fin 25 → verts data 3467 := fun k ↦
    ⟨⟨ringAt k.1, (ringAt_spec k).1⟩, (mem_verts data).2 (ringAt_spec k).2.1⟩
  have back : ∀ x : verts data 3467, ring.idxOf x.1.1 < 25 ∧ ringAt (ring.idxOf x.1.1) = x.1.1 := by
    intro x
    have hx := (mem_verts data).1 x.2
    have h := of_all ring_cover x.1.1 (Nat.zero_le _) (by
      have : x.1.1 < 1360 := x.1.2
      omega)
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · omega
    · exact h
  let r : verts data 3467 → Fin 25 := fun x ↦ ⟨ring.idxOf x.1.1, (back x).1⟩
  have ri : ∀ k, r (i k) = k := fun k ↦ Fin.ext (ringAt_spec k).2.2
  have ir : ∀ x, i (r x) = x := fun x ↦ Subtype.ext (Fin.ext (back x).2)
  have adj : ∀ a b : Fin 25, a ≠ b →
      (((graph data 3467).induce (verts data 3467)).Adj (i a) (i b) ↔ (necklace 25).Adj a b) ∧
      ((necklace 25).Adj a b → lab data (ringAt a.1) (ringAt b.1) =
        if a.1 = 24 ∧ b.1 = 0 then [0] else if b.1 = 24 ∧ a.1 = 0 then [1] else []) := by
    intro a b ne
    have ne' : a.1 ≠ b.1 := fun q ↦ ne (Fin.ext q)
    have h := of_all ring_adj a.1 (Nat.zero_le _) (by omega)
    have h' := of_all h b.1 (Nat.zero_le _) (by omega)
    rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with h' | ⟨h1, h2⟩
    · exact absurd h' ne'
    have nk : (necklace 25).Adj a b ↔ ringb 25 a.1 b.1 = true := by
      rw [← close_ring (by norm_num : 4 ≤ 25)]
      exact ⟨Or.inr, fun k ↦ k.resolve_left ne⟩
    constructor
    · rw [nk, ← h1]
      refine ⟨fun k ↦ k.2.1, fun k ↦ (adj_iff good).2 ⟨fun q ↦ ne ?_, k⟩⟩
      have := congrArg (fun v : Fin data.N ↦ ring.idxOf v.1) q
      change ring.idxOf (ringAt a.1) = ring.idxOf (ringAt b.1) at this
      rw [(ringAt_spec a).2.2, (ringAt_spec b).2.2] at this
      exact Fin.ext this
    · intro k
      rw [nk] at k
      rw [k, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
      exact h2
  have close : ∀ a b : Fin 25, Close (necklace 25) a b →
      Close ((graph data 3467).induce (verts data 3467)) (i a) (i b) := by
    intro a b k
    by_cases e : a = b
    · exact Or.inl (congrArg i e)
    · exact Or.inr ((adj a b e).1.2 (k.resolve_left e))
  have fold : IsFold ((graph data 3467).induce (verts data 3467)) (necklace 25) i r := by
    have close' : ∀ x y, Close ((graph data 3467).induce (verts data 3467)) x y →
        Close (necklace 25) (r x) (r y) := by
      intro x y k
      by_cases e : r x = r y
      · exact Or.inl e
      rcases k with k | k
      · exact absurd (congrArg r k) e
      · refine Or.inr ((adj _ _ e).1.1 ?_)
        rwa [ir, ir]
    refine ⟨ri, close, close', fun x y k ↦ ?_⟩
    rw [ir]
    exact k
  refine universal_of_fold fold _ ?_
  obtain ⟨c1, c2, c3⟩ := necklace_spec (N := 25) (by norm_num)
  refine isUniversal_congr (γ := necklaceVoltage (by norm_num : 4 ≤ 25)) ?_ ⟨c1, c2, c3⟩
  intro a b k
  have ne : a ≠ b := k.ne
  change _ = eval g0 (lab data (ringAt a.1) (ringAt b.1))
  rw [(adj a b ne).2 k]
  change (necklaceSeam (by norm_num : 4 ≤ 25)).val a b = _
  have ne' : a.1 ≠ b.1 := fun q ↦ ne (Fin.ext q)
  unfold Seam.val lastStep
  by_cases h1 : a.1 = 24 ∧ b.1 = 0
  · rw [if_pos (show a.1 + 1 = 25 ∧ b.1 = 0 by omega), if_pos h1]
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g0, necklaceSeam]
  rw [if_neg (show ¬ (a.1 + 1 = 25 ∧ b.1 = 0) by omega), if_neg h1]
  by_cases h2 : b.1 = 24 ∧ a.1 = 0
  · rw [if_pos (show b.1 + 1 = 25 ∧ a.1 = 0 by omega), if_pos h2]
    simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g0, necklaceSeam]
  rw [if_neg (show ¬ (b.1 + 1 = 25 ∧ a.1 = 0) by omega), if_neg h2]
  rfl

/-! ## The three cuts -/

theorem along0a : red (Timed.along (X := data) a2) = [0, 0] := by decide +kernel
theorem along0b : red (Timed.along (X := data) b2) = [0] := by decide +kernel
theorem along1a : red (Timed.along (X := data) a1) = [1] := by decide +kernel
theorem along1b : red (Timed.along (X := data) b1) = [6] := by decide +kernel
theorem along2a : red (Timed.along (X := data) a0) = [0] := by decide +kernel
theorem along2b : red (Timed.along (X := data) b0) = [0, 4] := by decide +kernel

theorem new0 : lab data (pick a2 0) (pick b2 0) = [6] := by decide +kernel
theorem new1 : lab data (pick a1 0) (pick b1 0) = [4] := by decide +kernel
theorem new2 : lab data (pick a0 0) (pick b0 0) = [2] := by decide +kernel

theorem evalr {Γ : Type} [Group Γ] (g : ℕ → Γ) {w v : List ℕ} (h : red w = v) :
    eval g w = eval g v := by rw [← h, eval_red]

theorem len : a0.length = 60 ∧ a1.length = 36 ∧ a2.length = 168 := by decide +kernel

/-- **The complex `L` is aspherical**, and the words of its edges give its fundamental group. -/
theorem universal : U data g3 0 (verts data 0) := by
  have u3 : U data g0 1828 (verts data 1828) :=
    U_run good g0 (b := 3467) (by norm_num) le_rfl
      (fun k h1 h2 ↦ mok3 k h1 h2) (hr0 (by norm_num)) end_universal
  have c2 : U data g1 1827 (verts data 1827) :=
    U_cut good g0 1827 (by decide +kernel) (by decide +kernel) a2 b2 (by rw [len.2.2]; norm_num)
      ends2 (fun u h ↦ same2 u (Nat.zero_le _) h)
      (fun i h ↦ side2 i (Nat.zero_le _) (len.2.2 ▸ h))
      (fun i h ↦ pairs2 i (Nat.zero_le _) (len.2.2 ▸ h)) inf0A inf0B
      (evalr g0 along0a) (evalr g0 along0b) g1 (fun r h k ↦ hr1 (by norm_num) r h k)
      (fun u h e he hd vu ve ↦ by
        have k := List.all_eq_true.1 (old2 u (Nat.zero_le _) h) e he
        simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at k
        exact lift1 _ (((k.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)))
      (by rw [new0]; simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g1]) u3
  have u2 : U data g1 828 (verts data 828) :=
    U_run good g1 (b := 1827) (by norm_num) (by decide +kernel)
      (fun k h1 h2 ↦ mok2 k h1 h2) (hr1 (by norm_num)) c2
  have c1 : U data g2 827 (verts data 827) :=
    U_cut good g1 827 (by decide +kernel) (by decide +kernel) a1 b1 (by rw [len.2.1]; norm_num)
      ends1 (fun u h ↦ same1 u (Nat.zero_le _) h)
      (fun i h ↦ side1 i (Nat.zero_le _) (len.2.1 ▸ h))
      (fun i h ↦ pairs1 i (Nat.zero_le _) (len.2.1 ▸ h)) inf1A inf1B
      (evalr g1 along1a) (evalr g1 along1b) g2 (fun r h k ↦ hr2 (by norm_num) r h k)
      (fun u h e he hd vu ve ↦ by
        have k := List.all_eq_true.1 (old1 u (Nat.zero_le _) h) e he
        simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at k
        exact lift2 _ (((k.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)))
      (by rw [new1]; simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g2]) u2
  have u1 : U data g2 1 (verts data 1) :=
    U_run good g2 (b := 827) (by norm_num) (by decide +kernel)
      (fun k h1 h2 ↦ mok1 k h1 h2) (hr2 (by norm_num)) c1
  exact U_cut good g2 0 (by decide +kernel) (by decide +kernel) a0 b0 (by rw [len.1]; norm_num)
    ends0 (fun u h ↦ same0 u (Nat.zero_le _) h)
    (fun i h ↦ side0 i (Nat.zero_le _) (len.1 ▸ h))
    (fun i h ↦ pairs0 i (Nat.zero_le _) (len.1 ▸ h)) inf2A inf2B
    (evalr g2 along2a) (evalr g2 along2b) g3 hr3
    (fun u h e he hd vu ve ↦ by
      have k := List.all_eq_true.1 (old0 u (Nat.zero_le _) h) e he
      simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at k
      exact lift3 _ (((k.resolve_left (by omega)).resolve_left (by omega)).resolve_left (by omega)))
    (by rw [new2]; simp [List.prod_cons, List.prod_nil, mul_one, eval, val, g3]) u1

end SmoothAsphericalDimFour.Aspherical.LData
