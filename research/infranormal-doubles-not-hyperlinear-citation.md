---
rg: 2
id: infranormal-doubles-not-hyperlinear-citation
kind: route
title: Import Corollary C of Alekseev--Liu--Thom
target: infranormal-kazhdan-doubles-are-not-hyperlinear
requires: []
---

**By citation.** Checked 2026-12-15 in arXiv:2609.37761v2 (PDF, 26 October 2026), https://arxiv.org/abs/2609.37761. Preprint, not refereed.

> **Corollary C.** Let `H < G` be infranormal but not normal, and suppose that both `H` and `G` are Kazhdan. Then the amalgamated double
> `G *_H G` is not hyperlinear.

The definitions are those of the claim. Page 1: "A countable discrete group `Gamma` is called hyperlinear if it embeds into the unitary group of a
tracial matrix ultraproduct." Page 3: "For a subgroup `H < G`, define the compression semigroup `P_H = {t in G : tHt^(-1) <= H}`, and call `H` infranormal in
`G` if `P_H` generates `G`."

**How the source proves it** (Section 6). Theorem B gives a positive answer to the centralizer problem: for a Kazhdan group and a homomorphism `pi` into
the unitary group of a tracial matrix ultraproduct `M`, the commutant `pi(Gamma)' cap M` is an ultraproduct of matrix subalgebras. Theorem 1.3 of
arXiv:2609.27795 says that a positive answer implies the statement of Corollary C.

**How far I read.** The statements, the definitions, the introduction and Section 6 of arXiv:2609.37761v2, and the statements of
arXiv:2609.27795v1. I did not check Sections 2 to 5 of the first paper. The last step from internality to the double is written in
`non-hyperlinear-from-internality-and-thom-double`; for the normalization step that route cites Theorem 1.2 of arXiv:2609.27795.

**Origin.** The paper says (page 3) that the proof in Liu's manuscript, on which it is based, was obtained with Danus, an automated mathematical
reasoning system, and that the automated reviews are not external human verification.
