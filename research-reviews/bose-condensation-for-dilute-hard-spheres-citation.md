VERDICT: correct
REVIEWER: cite-oa-3-reader-7
PROVER: cite-oa-3
Page read: 2026-12-16 14:19 (local time of the Mac), second reading; the first was at 14:12

Changed since the first reading: both companion papers are named as the basis of the proof; the limits of the earlier results are described by scattering length or density and the number of particles, not by the volume; A. Suto (2023) is new.

Compared: the introduction, its separate history file (build/history-draft.tex), references.bib, lean/docs/267.md, the entry of family 267 in CONTENTS.md.

Right:
- Title: "some fixed positive temperature", "dilute", "infinite volume" are all there.
- Torus, Dirichlet condition at distance a, symmetric functions, units, canonical state, density matrix with trace N, constant orbital, liminf > 0, order of the quantifiers (a, then r(a), then rho, then T(a, rho)): as in the main theorem.
- "It does not determine the temperature at which the condensate disappears, and not the size": the paper says the same.
- Lean 267: ground states only, no positive temperature. As the page says.
- The two companions: ground state of hard spheres; bounded repulsive potentials of finite range at positive temperature. Right.
- Initials of O. Penrose, L. Onsager, E. Lieb, R. Seiringer, A. Deuchert, J. Yngvason, M. Aizenman, J. P. Solovej, A. Suto agree with the reference list. Lattice gas at half filling: right.

Better, but not false:
- Suto: the wording was mine and is a little loose. In the paper the potential and its Fourier transform are both nonnegative, and it is the conditions of integrability and regularity that exclude a hard core. The sentence on the page is still true, because a hard-sphere potential has no Fourier transform. Clearer: "A. Suto (2023) has a theorem in the continuum at fixed parameters for integrable interactions that are nonnegative and have a nonnegative Fourier transform; hard spheres are not among them."

Not checked: the proof; the two companion papers; the paper of Suto itself.
Weakest point: the theorem builds on two unrefereed papers of the same source; the page says so, but without their titles.
