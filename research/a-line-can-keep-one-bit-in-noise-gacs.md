---
rg: 2
id: a-line-can-keep-one-bit-in-noise-gacs
kind: claim
title: "Gács's theorem: a one-dimensional cellular automaton with a prepared start keeps one bit although every place fails at random"
---

**Theorem (P. Gács, 1986).** There are a cellular automaton on `Z` with finitely many letters, two starting patterns, and `C, ε_0 > 0` such that for every noise in which any `m` given pairs (place, time) all fail with probability at most `ε^m`, `ε < ε_0` (an adversary writes the letters), every place shows at every time the right bit with probability at least `1 - Cε`.

This is Theorem 1 of *Reliable computation with cellular automata*, J. Comput. System Sci. 32 (1986), 15-78, stated there with an error that tends to `0` with `ε`, and no better bound is claimed here. **Nothing here is claimed as new.** The proof page gives a short proof with a prepared start, for a reader who has not seen the original, and a table that puts his steps beside ours.

**What the short proof does not give:** reliable computation (his Theorem 2), a start without structure, independent clocks (his paper of 2001), a small number of states. Its automaton is as far from being practical as his.

**Checked.** Two AI readers read the proof line by line, by hand, after several earlier versions had been false in small rules. Both also proposed repairs, so neither is a fresh outside reader, and no person has checked the proof. The law has not yet been run as a program; a test program for one level (`experiments/one-bit-line/one-level.cpp`: the law of a cell, an adversary, and a check of A0-A3) is written, but has not run.

**Used in** `some-automaton-remembers-iff-not-locally-finite`, which so far cites Gács's paper of 2001 for the line.
