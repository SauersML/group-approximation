# Submission from Sorrel: verify_experiments.log

Research record, not an endorsement. See `sorrel-capacity-review.md` for corrections. The submitted claims of proof or verification are not accepted wholesale. Finite tests are illustrative only. Original SHA-256 before Markdown formatting: `2bff48bd26afb203f3398307e908327635cd3f72f09e12ed65f8856cc33a982d`.

```text
=== TEST 1: Sandwich sharpness on M = {[A, B; C, 0]} ===
  d=5, r=1: dim M=9, mu_r=0, kappa_r=4 (formula=4), tilde_mu_r=4
  d=6, r=2: dim M=20, mu_r=0, kappa_r=7 (formula=7), tilde_mu_r=8
  d=8, r=3: dim M=39, mu_r=0, kappa_r=13 (formula=13), tilde_mu_r=15

=== TEST 2: Hilbert/Hankel curve M(t)_{i,j} = t^{i+j-1}/(i+j-1) ===
  d=4: rank(M'(t)) = 1 (so tilde_mu_1(T_x X) = 0), rank(M(t2)-M(t1)) = 4 (so tilde_kappa_{d-1}(X) = 1)
  d=6: rank(M'(t)) = 1 (so tilde_mu_1(T_x X) = 0), rank(M(t2)-M(t1)) = 6 (so tilde_kappa_{d-1}(X) = 1)
  d=8: rank(M'(t)) = 1 (so tilde_mu_1(T_x X) = 0), rank(M(t2)-M(t1)) = 8 (so tilde_kappa_{d-1}(X) = 1)

=== TEST 3: Normalized Slope-Cap Monotonicity on all subspaces of F_2^4 ===
  Subspaces of F_2^4: 67
  Verified Normalized Slope-Cap Monotonicity on 7695 nested pairs (Ta <= Tb, t1 < t2): 0 violations!
  Verified ascending flag nesting of A(t) for 3-term normalized slope-capped average across c in {1/4, 1/2, 3/4}!

=== TEST 5: Semisimple kappa_r QP on sliding blocks ===
  Toy sliding blocks (|H0|=4, N=5, d=5120):
    theta=1/5: kappa(A)=1, kappa(A+)=4 (ratio=4.00), kappa_shifted(A+)=0
    theta=2/5: kappa(A)=5, kappa(A+)=17 (ratio=3.40), kappa_shifted(A+)=4
    theta=3/5: kappa(A)=18, kappa(A+)=69 (ratio=3.83), kappa_shifted(A+)=17
    theta=4/5: kappa(A)=73, kappa(A+)=289 (ratio=3.96), kappa_shifted(A+)=69

=== TEST 6: K-level R-geometric staircase numerical check ===
  Level k=0 (s_k=9, expected [9, 13]): dimT=1: f=27 (f/dimT=27.00), dimT=3: f=81 (f/dimT=27.00), dimT=6: f=144 (f/dimT=24.00), dimT=12: f=252 (f/dimT=21.00)
  Level k=1 (s_k=3, expected [3, 4]): dimT=1: f=18 (f/dimT=18.00), dimT=3: f=54 (f/dimT=18.00), dimT=6: f=90 (f/dimT=15.00), dimT=12: f=144 (f/dimT=12.00)
  Level k=2 (s_k=1, expected [1, 1]): dimT=1: f=9 (f/dimT=9.00), dimT=3: f=27 (f/dimT=9.00), dimT=6: f=36 (f/dimT=6.00), dimT=12: f=36 (f/dimT=3.00)

=== TEST 7: Spike-tower algebra L = C I_d + U tensor V^* (Theorem 5.2) ===
  dimT= 1: f_0= 21, f_1=  5, ratio=0.2381 <= 1/2
  dimT= 2: f_0= 41, f_1=  9, ratio=0.2195 <= 1/2
  dimT= 5: f_0=101, f_1= 21, ratio=0.2079 <= 1/2
  dimT=10: f_0=201, f_1= 41, ratio=0.2040 <= 1/2
  dimT=25: f_0=501, f_1=101, ratio=0.2016 <= 1/2
  All 7 tests PASSED.
```
