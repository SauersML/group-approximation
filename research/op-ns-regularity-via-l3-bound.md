---
rg: 2
id: op-ns-regularity-via-l3-bound
kind: route
title: "An L^3 bound at every finite blow-up time excludes blow-up by the endpoint criterion"
target: op-ns-3d-smooth-global-regularity
requires: [op-ns-local-theory-clay-text, op-ns-ess-l3-criterion, op-ns-l3-bound-at-blowup-time]
---
Suppose the target fails. By [[op-ns-local-theory-clay-text]] some datum u° of the required kind has a smooth solution with a finite blow-up time T*, the end of its maximal interval of smooth existence. Replacing u(x,t) by ν^{−1}u(x,ν^{−1}t) we may take ν = 1. By the consequence stated in [[op-ns-ess-l3-criterion]], limsup_{t→T*}‖u(t)‖_{L³} = ∞. This contradicts [[op-ns-l3-bound-at-blowup-time]]. ∎

The route adds no information about the open input; it records which bound is missing.
