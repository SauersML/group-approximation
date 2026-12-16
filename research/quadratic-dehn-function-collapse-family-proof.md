---
rg: 2
id: quadratic-dehn-function-collapse-family-proof
kind: route
title: "A machine with two doors: one accepts a fixed long word, the other accepts a generator, but only if a Turing machine halts"
target: quadratic-dehn-function-collapse-family
requires: []
---

Numbers of sections and lemmas refer to F. Wagner, [arXiv:2509.17841v1](https://arxiv.org/abs/2509.17841). The proof uses
hypothesis W, which is stated in the target. The choice of a finite set of accepted words was found by a second AI agent
(`ga-ubh-referee-3`). Our first version used the machine for free Burnside groups instead.

## The machine

Let `X = {a, b}`. Let `r_0` be a cyclically reduced word in `a, b` that satisfies the small cancellation condition `C'(1/6)`,
is not a proper power, and has length at least `2M` and at least `6`. Here `M` is the constant in hypothesis (1) of Theorem
1.2. It is chosen before all other sizes (Section 4), so it is one fixed number, and `r_0` is one fixed word.

Let `T_e` be an S-machine with input alphabet `{α}` that accepts the word `α`, accepts `α^2` if and only if `φ_e(0)` halts,
and accepts nothing else. It is computed from `e`: every nonempty recursively enumerable set of words `α^k` is the set of
accepted words of an S-machine whose input configurations are empty outside the input sector (Olshanskii and Sapir,
*Algorithmic problems in groups with quadratic Dehn function*, Groups Geom. Dyn. 16 (2022),
[arXiv:2012.10417](https://arxiv.org/abs/2012.10417), Lemma 2.2). The proofs behind it write the machine down.

The machine `S_e` has an input sector with alphabet `X`, then one sector that is always empty, then the sectors of `T_e`. Its
rules are the following and their inverses. "Through new state letters" means that each step has its own state letters, used
nowhere else.

- *First door.* From the start letters, multiply the input sector on the right by the letters of `r_0^{-1}`, one after the
  other, through new state letters, with all other sectors locked. Then a rule that locks all sectors leads to the end
  letters.
- *Second door.* From the start letters, multiply the input sector on the right by `a^{-1}`, with all other sectors locked.
  Then a rule locks all sectors. Then two rules write `α` twice into the input sector of `T_e`, through new state letters,
  with all other sectors locked, and lead to the start letters of `T_e`. Then the rules of `T_e` run, with the input sector
  of `S_e` locked. A last rule locks all sectors and leads from the end letters of `T_e` to the end letters of `S_e`.

A rule that *locks* a sector applies only if the sector is empty. This is the only test that is used.

**`S_e` accepts `r_0`, and it accepts `a` if `φ_e(0)` halts.** Go through the first or the second door.

**If `φ_e(0)` does not halt, `S_e` accepts only `r_0`.** Take a shortest accepting computation, for an input word `w`. No
configuration occurs in it twice. From the start configuration of `w` it enters one of the doors.

- *First door, input `v`.* Inside the door there is only one way, forward or back. Going back leads to the same configuration
  as before. Going forward passes the locking rule only if `v = r_0`, and then the word is accepted.
- *Second door, input `v`.* It passes the first locking rule only if `v = a`. After that the input sector of `S_e` stays
  empty, and `T_e` works from the input `α^2`. One exit is the last rule. It would show that `T_e` accepts `α^2`, which is
  false. The other exit goes back through the writing rules and the first locking rule. Together their inverses apply only if
  the input of `T_e` is again `α^2`. So this exit leads back to the start configuration of `v = a`, which then occurs twice.

So the computation starts with input `w`, stays in the first door, and `w = r_0`. (The end letters are reached only in the
accept configuration, because the rules that lead there lock all sectors. So the computation does not enter a door from
behind.)

## The hypotheses of Theorem 1.2, if `φ_e(0)` does not halt

Let `R_1 = R_2 = {r_0}`, `G = ⟨a, b | r_0⟩`, `f_1(n) = n` and `f_2(n) = 1`. The empty word is not in `R_1`.

- **(1)** *Nontrivial words that are `1` in `G` have length at least `M`.* By Dehn's algorithm such a word contains more than
  half of a cyclic conjugate of `r_0^{±1}`, and `|r_0| ≥ 2M`.
- **(2)** *There is an `(R_1, f_1, C)`-Move machine with the `(n^2, G)`-move condition.* By Lemma 3.16, `Move_{1,X}` is an
  `(F(X), n^2, 0)`-Move machine with the computational `2`-move condition. The set `R` and the function `f` occur in the
  definition only in the condition (Mv4): each `w` in `R` is moved in time at most `g(|w|)`, for some non-decreasing `g ~ f`.
  For the finite set `R_1` a function `g(n) = n + constant` is enough. So it is an `(R_1, n, 0)`-Move machine. By Lemma 9.17
  the computational condition gives the move condition.
- **(3)** *`S_e` recognizes `R_1` with time function `≼ n`.* Its only accepted word is `r_0`, so the time function is
  bounded.
- **(4)** *The mass condition.* For every `C_1` there has to be a `C_2` such that every word `w` that is `1` in `G` has a van
  Kampen diagram in which the sum of `(C_1 |∂π|)^2` over all cells `π` is at most `C_2 (C_2 |w|)^2`. All cells have perimeter
  `|r_0|`. By Dehn's algorithm there is a diagram with at most `|w|` cells. So the sum is at most `C_1^2 |r_0|^2 |w|`.

By W2 the group `G` embeds in `W(S_e, p)` for some `p`, with `a` going to the copy of `a`, and `W(S_e, p)` has Dehn function
`≼ n^2`. In `G` we have `a ≠ 1`, by (1), if `M > 1`.

## The end of the proof

Let `P(e, p)` be the presentation of `W(S_e, p)`. We have just proved 2. If `φ_e(0)` halts, then `S_e` accepts `a`, and W1
gives `a = 1` for every `p`. This is 1.

## Where W1 comes from

W1 is Lemma 12.1. We went through its proof, because we use it for a machine that does not satisfy the other hypotheses. Let
`S` accept `w`. The Move machine moves `w`, since it moves every word of `F(X)` (Lemma 3.14). Then the cleaning machine and
`S` accept the moved word (Lemma 5.9(1)). The later machines record the history of this computation, repeat it, and run
several copies in parallel. So there is a word `H_w` such that two configurations `I(w, H_w)` and `J(w, H_w)` of the main
machine are accepted (Lemmas 5.12(1), 5.24(1), 5.40(1), 5.41(1), 6.5(1)). Each of these statements exhibits a computation,
and its existence does not depend on the sizes. The second configuration arises from the first by deleting `w` in the
"special" input sector. The second half of the main machine locks that sector. An accepted configuration is trivial in the
group (Lemma 8.2). Comparing the two gives `w = 1`.
