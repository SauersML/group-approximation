# Submission from Sorrel: verification_log.txt

Research record, not an endorsement. See `sorrel-geometry-review.md` for corrections. The submitted claims of proof or verification are not accepted wholesale. Finite tests are illustrative only. Original SHA-256 before Markdown formatting: `1c7cb9b1c45814f77ca3e2ae91986273db21ba4906d7ba2b672eb251a41c43cd`.

```text
=== 1. COUNTEREXAMPLE C1: EXACT ZERO-ERROR TWO-SCALE 3-CHART + READER DIAGRAM ===
  L=1: |S|=326, |U_A(k)|=[0, 3], |U_B(k)|=[0, 3] -> ALL AXIOMS EXACT (0 ERROR)
  L=2: |S|=2090, |U_A(k)|=[0, 3, 21], |U_B(k)|=[0, 3, 21] -> ALL AXIOMS EXACT (0 ERROR)
  L=3: |S|=12674, |U_A(k)|=[0, 3, 21, 129], |U_B(k)|=[0, 3, 21, 129] -> ALL AXIOMS EXACT (0 ERROR)
  L=4: |S|=76178, |U_A(k)|=[0, 3, 21, 129, 777], |U_B(k)|=[0, 3, 21, 129, 777] -> ALL AXIOMS EXACT (0 ERROR)

=== 1B. EXPLICIT 64x64 MATRIX VERIFICATION OF COUNTEREXAMPLE C1 (L=1) ===
  64x64 matrix check (L=1): max |[p_j A^(1) p_j^-1, H]| = 0.0e+00, max |[q_j B^(1) q_j^-1, H']| = 0.0e+00, inclusion err = 0.0e+00

=== 2. UNSORTED FLAG PACKING FAILURE (d=2) ===
  b(A,B)=0.5, 3*b(A,B)=1.5 > 1 + sum(cross)=1.0 (cross=[0.0, 0.0, 0.0, 0.0, 0.0, 0.0])

=== 3. WEDDERBURN-COMPLEMENT TILTING COUNTEREXAMPLE (2n x 2n) ===
  n=4, R=10: D = u S_B u^-1 subset B, yet b(F_D, R*F_SB) = 0.5

=== 4. 3x3 BLOCK-HEISENBERG UNITAL ALGEBRA & TRACE-FORM RANK ===
  d=12: dim A=45, dim A^(1)=42, dim A^(2)=42, dim A^(3)=42, max rk(A-lam I)=4, trace-form rk=9 (dim S_A=9)
  J^2=0 algebra (d=12, dim A=37): trace-form rk=1 (dim S_A=1)

=== 5. EXACT CENTRALIZER Z(X1, X2) PHASE TRANSITION ON M_n x I_m + NOISE ===
  Noise ball X_l (d=16, l=2): dim Z(X1,X2) = 145 (pred (d-2l)^2+1=145)
  M_2 x I_7 + rk-1: 2*l*n=4 vs m=7 -> dim Z = 10 (pred=10)
  M_2 x I_6 + rk-1: 2*l*n=4 vs m=6 -> dim Z = 5 (pred=5)
  M_2 x I_5 + rk-1: 2*l*n=4 vs m=5 -> dim Z = 2 (pred=2)
  M_3 x I_7 + rk-1: 2*l*n=6 vs m=7 -> dim Z = 2 (pred=2)
  M_3 x I_6 + rk-1: 2*l*n=6 vs m=6 -> dim Z = 1 (pred=1)
  M_4 x I_5 + rk-0: 2*l*n=0 vs m=5 -> dim Z = 25 (pred=25)
  M_4 x I_5 + rk-1: 2*l*n=8 vs m=5 -> dim Z = 1 (pred=1)

=== 6. AMITSUR-LEVITZKI s_4 ON T_d(C) vs X_l ===
  d=20: rk(s_4(T_d)) = 17, rk(s_4(X_l, l=2)) = 8 (<= 4*l=8)

=== 7. GENERIC k x k SKETCH P X Q ON NOISE BALL X_l ===
  d=40, l=8, k=4: rk(P N Q) = 4 (expected min(k,l)=4, norm rk=1.000 vs orig 0.200)
  d=40, l=8, k=8: rk(P N Q) = 8 (expected min(k,l)=8, norm rk=1.000 vs orig 0.200)
  d=40, l=8, k=16: rk(P N Q) = 8 (expected min(k,l)=8, norm rk=0.500 vs orig 0.200)
  d=40, l=8, k=32: rk(P N Q) = 8 (expected min(k,l)=8, norm rk=0.250 vs orig 0.200)

=== 8. 2-CHART ONE-SCALE SEMISIMPLE SLIDING-BLOCK TIGHTNESS ===
  N=20: b(A,B)=0.5, b(A1,B2)=0.05, b(A2,B1)=0.05
```
