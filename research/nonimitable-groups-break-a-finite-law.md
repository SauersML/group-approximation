---
rg: 2
id: nonimitable-groups-break-a-finite-law
kind: claim
title: A countable group that cannot be imitated by finite systems breaks a law of finiteness, that is, one finite implication between equations that all imitable groups obey
distinct_from:
  mf-universal-horn-obstruction: that exhibits one such implication for MF groups, from an explicit presentation; this says that every non-imitable group breaks one, for each kind of finite system, and compares laws with each other.
artifacts:
  - notes/new-branches/laws-of-finiteness.md
---

**Kinds of imitation.** Let `𝒞` be one of these classes of countable groups: locally embeddable into finite groups (LEF), sofic, hyperlinear, MF. They stand for imitation by finite groups exactly, by permutations and by matrices in the average norm, and by matrices in the operator norm.

**Definition.** A *law of finiteness* of kind `𝒞` is a pair `(R, w)`, where `R` is a finite set of group words in finitely many letters and `w` is a word, such that in every group of `𝒞` all solutions of the equations `R = 1` satisfy `w = 1`. A group *breaks* the law if it has a solution of `R = 1` with `w ≠ 1`; otherwise it *obeys* the law.
A law `L'` *follows* from `L` if every countable group that obeys `L` obeys `L'`. Two laws are *different* if they do not follow from each other in both directions. (A law that every group obeys is allowed, but useless.)

**Theorem.**

1. A countable group belongs to `𝒞` if and only if it breaks no law of kind `𝒞`.
2. If `𝒞` is the class of sofic, hyperlinear or MF groups, no algorithm decides whether a given pair `(R, w)` is a law. If `𝒞` is the class of LEF groups, no algorithm even lists all laws.
3. *The kinds differ.* Some law of kind LEF is broken by a group that is sofic and MF. Some law of kind MF is broken by a sofic group. (By part 1 every separation of two classes is such a statement; see `approximation-classes-have-only-known-inclusions` for the others.)
4. *One kind has several laws.* There are two laws of kind hyperlinear such that some group breaks the second and obeys the first: the first is broken by the group of `lamp-rooms-group-has-no-matrix-imitation` and has the form "`R = 1` implies `c = 1`" with `c^2` in `R`, and every torsion-free group obeys it.

Part 1 is the standard fact that these classes are quasivarieties (Mal'cev's theorem and the known closure properties); a direct proof is given. Osin (arXiv:0903.3978) compares the universal theory of torsion groups with that of finite groups, and Glebsky (arXiv:1506.06940) characterizes sofic groups by equations over groups. Part 4 only separates the laws by torsion.

**Not known here.** Whether the laws of kind sofic, hyperlinear or MF can be listed by an algorithm. For tracial von Neumann algebras they cannot: every consistent, recursively axiomatizable extension of the theory of II_1 factors has a model that does not embed into an ultrapower of the hyperfinite II_1 factor (Goldbring--Hart, arXiv:2006.05629). For invariant random subgroups, not for groups, the sofic value of subgroup tests is as hard to approximate as the halting problem (Bowen--Chapman--Lubotzky--Vidick, arXiv:2408.00110, and Bowen--Chapman--Vidick, arXiv:2501.00173; abstracts read).
