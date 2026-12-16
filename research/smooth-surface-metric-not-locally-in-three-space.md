---
rg: 2
id: smooth-surface-metric-not-locally-in-three-space
kind: claim
title: "There is a smooth Riemannian metric on a square for which no neighbourhood of the centre can be put isometrically and smoothly into three-space (OpenAI)"
---
**ESTABLISHED (literature import)** by `surface-metric-not-locally-in-three-space-via-openai`. The theorem is due to
OpenAI, [*A Smooth Metric with No Local Isometric Immersion into Three-Space*](https://github.com/openai/math/tree/main/preprints/A-Smooth-Metric-with-No-Local-Isometric-Immersion-into-Three-Space-September-24-2026), 24 September 2026.

**In plain words.** A rule for measuring lengths on a small patch describes a curved surface from inside. Can one always build such a surface, at least a tiny piece of it, in ordinary space? If one asks for a perfectly smooth surface, the answer is no: for some smooth rule no piece around a certain point can be built, however small.

**Statement.** There is a smooth positive definite Riemannian metric `g` on the square `(-1, 1)^2` such that for no open neighbourhood `U` of the origin there is a smooth map `F: U -> R^3` with `<d_i F, d_j F> = g_ij`. One can choose `g` such that all its derivatives at the origin are those of the flat metric.

**History, as told in the paper.** For real analytic metrics the answer is yes, by Janet and Cartan. For smooth metrics it is yes where the curvature is not zero, and also where it changes sign cleanly (Nakamura and Maeda). C.-S. Lin had this before with a finite number of derivatives, and also for curvature `>= 0`. More complicated zero sets of the curvature were treated under further hypotheses (Han and Khuri; T.-Y. Lin). If the map has only to be once continuously differentiable, every metric can be realized locally (Nash, Kuiper). Pogorelov had a metric of class `C^(2,1)` without
a local realization of class `C^2`, and Nadirashvili and Yuan one of the same kind with curvature `>= 0`. The question for smooth metrics is part of Yau's discussion of isometric embedding in a review of 2000, and is stated as a problem in a survey of Ghomi. An earlier preprint of Nadirashvili and Yuan (2002) states a stronger example: a smooth metric with curvature `<= 0` and no isometric embedding of class `C^3` on any neighbourhood of a certain point. Their later published paper (2008) leaves the question for arbitrary smooth metrics open, and so does a paper of Han and Khuri (2010). OpenAI's paper reports this difference, leaves it unresolved and does not use the statement of the preprint. It does use one geometric argument
from that preprint, and ideas of Khuri.

**What it gives us.** No page here depends on it yet.

**Not said.** The curvature of the example takes both signs. The question for smooth metrics whose curvature has one sign is not settled here.
