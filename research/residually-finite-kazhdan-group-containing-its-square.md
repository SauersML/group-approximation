---
rg: 2
id: residually-finite-kazhdan-group-containing-its-square
kind: claim
title: "There is an infinite residually finite group with property (T) that contains its own direct square"
distinct_from:
  leavitt-pair-unit-hosts-contain-their-own-squares: "Those hosts contain a Leavitt pair and are not residually finite; this group is residually finite and Kazhdan."
---

Let `F` be a finite field and `d ≥ 3`. There is a finitely generated unital `F`-algebra `R` with these properties.

1. `R` embeds in `prod_(n ≥ 0) M_(d^n)(F)`, with components of `1` equal to `1`.
2. `R ≅ F × M_d(R)` as unital `F`-algebras.

So `Γ = EL_3(R)` is finitely generated, residually finite and Kazhdan, and `Γ ≅ EL_3(F) × EL_(3d)(R)` contains
`Γ × ⋯ × Γ` (`d` factors). It is infinite and not abelian.

No finite presentation is claimed. Whether a finitely presented residually finite Kazhdan group can contain its square is
not decided here.
