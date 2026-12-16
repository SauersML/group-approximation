---
rg: 2
id: five-bodies-have-finitely-many-central-configurations
kind: claim
title: "For any five positive masses the planar Newtonian five-body problem has only finitely many central configurations up to similarity (Tomar; Chen and Tong; Liu and Liu)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Tejasvi Singh Tomar, [*Smale's sixth problem for five bodies in the plane, with a proof formalized in Lean*](https://arxiv.org/abs/2610.13100), arXiv 2610.13100v2, 15 October 2026, Theorem 1.1; Zhe Chen and Zhicheng Tong, [*Finiteness of planar central configurations of five bodies for all positive masses: On Smale's sixth problem*](https://arxiv.org/abs/2610.16107), arXiv 2610.16107v4, 29 October 2026, Theorem 1.1; Kefeng Liu and Yangshanshan Liu, [*Finiteness of planar central configurations of five bodies with positive masses*](https://arxiv.org/abs/2610.28168), arXiv 2610.28168v1, 20 October 2026, Theorem 1.2.

**Statement.** A configuration of distinct points `q_1, …, q_5` in the plane with positive masses `m_1, …, m_5` is central if there are a number `λ` and a point `c` with `λ m_i (q_i - c) = sum over j ≠ i of m_i m_j (q_i - q_j) / |q_i - q_j|^3` for all `i`. For every choice of the five masses there are only finitely many central configurations up to similarity.

**The question it answers.** Smale's sixth problem, in the case of five bodies in the plane. Four bodies were done before, by Hampton and Moeckel, and five bodies by Albouy and Kaloshin for all masses outside an exceptional set of codimension two. The three papers treat five bodies only.

**What it gives us.** All three proofs go on from the method of Albouy and Kaloshin. Finiteness uses that the distances are positive: for the masses `(1, 4, 4, 4, 4)` the polynomial equations, which allow either sign for a distance, have infinitely many solutions, as Albouy and Kaloshin observed. No page here depends on it yet.
