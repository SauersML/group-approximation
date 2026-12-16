---
rg: 2
id: transcendental-slope-thompson-groups-satisfy-boone-via-bh
kind: route
title: The group is finitely generated with solvable word problem
target: transcendental-slope-thompson-groups-satisfy-boone-higman
requires:
  - countable-decidable-groups-lie-in-b-a
---

`D(V_λ)` is 2-generated (Tanner, arXiv:2312.07375). Its elements are piecewise linear maps with data that are Laurent
polynomials in `λ`. As `λ` is transcendental, two such numbers are equal iff the polynomials are, and otherwise their
order can be found by computing digits of `λ`, which is a computable number by hypothesis. So words can be evaluated
and compared, and the word problem is solvable. By `countable-decidable-groups-lie-in-b-a` it embeds in a finitely
presented simple group. ∎
