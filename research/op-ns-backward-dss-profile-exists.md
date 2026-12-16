---
rg: 2
id: op-ns-backward-dss-profile-exists
kind: claim
title: "The unforced Navier-Stokes equations on R^3 have a nonzero smooth backward discretely self-similar solution, up to an isometry, that decays like 1/|y|"
---
**Statement.** There are S > 0, an isometry R ∈ O(3), a constant C, and smooth W: R×R³ → R³, not identically zero, and q: R×R³ → R with
 W_s + ½W + ½(y·∇)W − ΔW + (W·∇)W + ∇q = 0, div W = 0, W(s+S,y) = R W(s,R^{−1}y),
 |W(s,y)| ≤ C(1+|y|)^{−1}, |∇W(s,y)| ≤ C(1+|y|)^{−2}.
Then u(t,x) = (T−t)^{−1/2}W(log(1/(T−t)), x/(T−t)^{1/2}) solves the unforced equations with viscosity 1 for t < T and is singular at (T,0). (The source uses log(T/(T−t)); this is a shift of s.)

**Status on 2026-12-15: OPEN here, announced.** Alpöge and Buckmaster, "Finite-time blow-up for the Navier-Stokes equations", manuscript of 20 November 2026, not refereed, https://raw.githubusercontent.com/tristanbuckmaster/navier-stokes/main/paper/finite-time-blow-up-navier-stokes.pdf, Theorem 7.1, derives such a profile from a "certificate", a finite set of approximate data satisfying listed inequalities. The paper gives only a hash of the certificate, says that it will be released, and says that its verification by interval arithmetic is not part of the formalization. We found no public certificate and no independent verification.

**What is excluded.** A profile independent of s: [[op-ns-no-self-similar-blowup]].
