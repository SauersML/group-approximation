---
rg: 2
id: planar-mumford-shah-interior-regularity
kind: claim
title: "Inside the domain, the jump set of a reduced planar Mumford-Shah minimizer with bounded data is near each of its points an arc, the end of an arc, or three arcs that meet at 120 degrees (Deangelis; OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Interior regularity of planar Mumford–Shah minimizers*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Interior-regularity-of-planar-Mumford-Shah-minimizers-September-24-2026/Interior-regularity-of-planar-Mumford-Shah-minimizers-September-24-2026.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `Ω` be a bounded Lipschitz domain in the plane and `g` a bounded real function on it. For a relatively closed set `K` in `Ω` of finite length and a function `u` that is smooth in the Sobolev sense (`W^{1,2}`) outside `K`, let the energy be the integral of `|∇u|^2` outside `K`, plus the length of `K`, plus the integral of `|u - g|^2`. Let `(u, K)` be a minimizer against all changes inside compact parts of `Ω`, where every disc around a point of `K` contains a positive length of `K` (such a pair is called reduced).
Then every point `x` of `K` has a neighbourhood in which `K` is one of the following, with arcs of class `C^{1,α}`, `α > 0`:

1. one arc through `x`;
2. one arc that ends at `x`;
3. three arcs that meet only at `x`, at angles of 120 degrees.

Every open set whose closure is a compact part of `Ω` meets only finitely many connected components of `K`.

**The question it answers.** The interior part of the regularity conjecture of Mumford and Shah in the plane. Known earlier were the global minimizers with connected jump set (Bonnet) and those whose jump set disconnects the plane (David and Léger). Bonnet and David proved that the crack tip is a global minimizer. According to the paper, a preprint of F. Deangelis, *Solution of the Mumford–Shah conjecture* ([arXiv:2609.26732](https://arxiv.org/abs/2609.26732), 22 September 2026), also gives a proof of the classification of the global minimizers and of the same three local forms. Its date is two days earlier. We have not read it.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The boundary: the paper says that it makes no assertion on finiteness up to the boundary of `Ω`.
