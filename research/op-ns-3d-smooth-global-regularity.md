---
rg: 2
id: op-ns-3d-smooth-global-regularity
kind: claim
title: "Every smooth, rapidly decaying, divergence-free velocity field on R^3 is the start of a smooth, bounded-energy solution of the unforced Navier-Stokes equations for all time"
root: true
refuted_by: [op-ns-3d-smooth-unforced-blowup]
---
Setting: ν > 0, force zero, u_t + (u·∇)u = νΔu − ∇p, div u = 0 on R³×[0,∞), u(·,0) = u°.

**Statement** (statement (A) of the Clay problem description, https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf, p. 2). For every ν > 0 and every smooth divergence-free u° on R³ with |∂^a u°(x)| ≤ C_{aK}(1+|x|)^{−K} for all a, K, there are smooth p, u on R³×[0,∞) solving the equations with u(·,0) = u° and sup_t ∫|u(x,t)|²dx < ∞.

**Status on 2026-12-15: OPEN here.** A counterexample is announced but not verified, see [[op-ns-3d-smooth-unforced-blowup]]. The version with a smooth force is a different statement, see [[op-ns-3d-forced-blowup]].

**What is proved in the literature.** Criteria: [[op-ns-ess-l3-criterion]], [[op-ns-prodi-serrin-criterion]]. Small data: [[op-ns-small-bmo-inverse-data]]. Size of the singular set: [[op-ns-partial-regularity-ckn]]. Excluded blow-up shapes: [[op-ns-no-self-similar-blowup]]. Barrier: [[op-ns-averaged-equation-blowup]].

**Model result of this lane.** [[op-dyadic-ns-threshold-tends-to-one-third]]. It implies nothing for this statement.
