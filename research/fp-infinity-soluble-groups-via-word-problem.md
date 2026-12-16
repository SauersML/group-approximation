---
rg: 2
id: fp-infinity-soluble-groups-via-word-problem
kind: route
title: Soluble groups of type FP_infinity have solvable word problem
target: fp-infinity-soluble-groups-satisfy-permutational-bh
requires:
  - countable-decidable-groups-lie-in-b-a
  - elementary-amenable-fp-infinity-groups-virtually-soluble
---

A virtually soluble group of type `FP_∞` has a soluble subgroup of finite index, which is again of type `FP_∞`. So, as recorded on
the page of the claim, a virtually soluble group of type `FP_∞` is virtually torsion-free of finite Hirsch
length (Kropholler; Martínez-Pérez--Nucinkis, Theorem 1.1), and it is minimax (the same paper, p. 136) and finitely generated. An
elementary amenable group of type `FP_∞` is virtually soluble (`elementary-amenable-fp-infinity-groups-virtually-soluble`). The word problem of a finitely generated, virtually soluble,
virtually torsion-free minimax group is solvable, by a theorem of Cannonito and Robinson (Bull. London Math. Soc. 16
(1984)), quoted in `fg-soluble-minimax-groups-can-have-unsolvable-word-problem`. By OpenAI's proof of the Boone--Higman conjecture, in the form
`countable-decidable-groups-lie-in-b-a`, it lies in `B_A`, and so it embeds in a finitely presented simple group. ∎

This is a second proof, from the word problem alone. It gives no explicit host. The direct proof of this repository, with its host, stays on the page of the claim.
