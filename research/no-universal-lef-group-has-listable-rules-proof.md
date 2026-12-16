---
rg: 2
id: no-universal-lef-group-has-listable-rules-proof
kind: route
title: "A machine group watches the host and hides an element from finite quotients until the host has killed it"
target: no-universal-lef-group-has-listable-rules
requires:
  - pumped-halting-clocked-minsky-group-is-residually-finite
  - kms-minsky-machine-groups-simulate-their-machines
  - kms-group-with-stop-relations-simulates-all-words
  - clocked-search-machine-halts-universally-exactly-on-inf
artifacts:
  - research/artifacts/rf-fp-pumped-minsky-part1-2026-09-12.md
  - research/artifacts/rf-fp-pumped-minsky-part2-2026-09-12.md
  - research/artifacts/rf-fp-pumped-minsky-part3-2026-09-12.md
---

`W_e` is the `e`-th recursively enumerable set of numbers. "Program" means Turing machine.

## 1. The switch

**Proposition.** There is a program that computes from `e` a finite presentation `P_e` of a group `G_e`, and from `e` and `n >= 0` a word `x_(e,n)` in its generators, such that

(a) `x_(e,n) != 1` in `G_e` for all `e` and `n`;

(b) if `W_e` has at most `n` elements, then `x_(e,n)` is trivial in every finite quotient of `G_e`;

(c) if `W_e` is infinite, then `G_e` is residually finite; and `G_e` is always solvable of derived length at most three.

### 1.1 Machines

We use the notation of parts 1 to 3 of the artifacts. A *simple* deterministic Minsky machine has in each command number different from 0 either one Add command, or a pair on one glass `r`: `e_r > 0 -> Sub(r)` and a zero test `e_r = 0 -> ...`. Command number 0 is the stop. The machine is *clocked* by a glass `tau` if `tau` is never tested or subtracted from, every Add also adds a coin to `tau`, and every Sub and every zero test leads to a command number that carries only `Add(tau)`.

`clocked-search-machine-halts-universally-exactly-on-inf` gives a simple, deterministic, clocked machine `M_e`, computed from `e`. From its starting command `L0`, with `n` in the glass `N` and nothing in the other glasses, it tests for `s = 0, 1, 2, ...` whether more than `n` elements of `W_e` appear within `s` steps, and stops when the answer is yes. We use:

* if `W_e` is infinite, every forward computation of `M_e`, from every configuration, is finite;
* if `W_e` has at most `n` elements, the forward computation from `(L0; N = n)` is infinite, since every test gives "no" (this is the last part of the proof of Lemma C in part 3, where `n = |W_e|`; only `n >= |W_e|` is used there).

**The lock.** Let `M` be the following machine. It has all glasses of `M_e` and one new glass `g`. Each command of `M_e` that leads to 0 now leads to a new command number `h`. The new commands are

    h:    e_g > 0 -> Sub(g); h'          h':   Add(tau); h
    h:    e_g = 0 -> h''                 h'':  Add(tau); 0

`M` is again simple, deterministic and clocked. If every forward computation of `M_e` is finite, the same holds for `M`: a computation is one of `M_e` until it reaches `h`, and then it empties `g` and stops.

### 1.2 The group

Let `P(M)` be the pumped machine. It has two more glasses `pi` and `rho`. Every Add of `M` also adds a coin to `pi`; at every command number `i != 0` there is a *pump* `i -> Add(pi, rho); i` and a *drain* `i; e_pi = 0, e_rho = 0 -> 0`. Let `G_e = G_0(P(M))` be the group of Kharlampovich, Myasnikov and Sapir with the stop relations. Its finite presentation is computed from `M`, hence from `e`.

`S = S(P(M))` is the machine semigroup. We need *partial words* `q_i a^m A^al`, where `a^m` stands for the coins in the glasses and `A^al` is a product of some of the markers `A_r`, one for each glass `r` in a set of glasses. Minsky relations act on a partial word as the commands act on a configuration, with one change: a zero test on the glass `r` applies only if the marker `A_r` is present (and `e_r = 0`). A partial word is zero in `S` if and only if some chain of such steps and their inverses leads from it to a word with `q_0`. The set of markers does not change along a chain. (Part 2, B1.)

`kms-group-with-stop-relations-simulates-all-words` assigns to each partial word `V` a word `[V]` in the generators of `G_e`,

    [q_i a^m A^al] = x_(q_i A_0) * a_1^(m_1) * a_2^(m_2) * ... * A_1^(al_1) * A_2^(al_2) * ... ,

and says: `[V] = [V']` in `G_e` if and only if `V = V'` in `S`, and `[V] = 1` if and only if `V = 0` in `S`. (The second part is the first one with `V' = q_0`, whose word is 1.) Here each operation `f -> f * a_r` and `f -> f * A_r` is, on the abelian normal subgroup `T` that contains all these elements, a product of conjugates of `f` and `f^(-1)` by fixed elements of the group.

**The element.** Let `V_n` be the partial word of `P(M)` at command `L0` with `e_N = n`, `e_pi = 1`, all other glasses empty, and with all markers except `A_g`. Put `x_(e,n) = [V_n]`.

### 1.3 Proof of (a)

Every command keeps the number `iota = e_pi - e_rho - e_tau`, and `iota(V_n) = 1`. Suppose `V_n = 0` in `S`. Take a chain from `V_n` and stop at the first word with `q_0`. Let `Y` be the word before it.

* The last step is not a drain. A drain needs `e_pi = e_rho = 0` at `Y`, so `iota(Y) = -e_tau <= 0`, but `iota(Y) = 1`.
* So the last step is a command of `M` that leads to 0. The only one is `h'' -> Add(tau); 0`, so `Y` is at the command `h''`. Forget `pi` and `rho`, their markers, and all pumps. This gives a chain of steps of `M` and their inverses from `V'_n = (L0; N = n)` to `Y'`, both without the marker `A_g`. Commands of `M` with different conditions have disjoint domains, also on partial words. So by Lemma 2.1 of part 1 the forward computations of `M` from `V'_n` and from `Y'` have a common member. The forward computation from `Y'` consists of `Y'` at `h''` and a word at 0. But the forward computation from `V'_n` never comes to `h''`, because the only command leading to `h''` is the zero test on `g`, which needs the marker `A_g`; and so it never comes to 0 either. Contradiction.

So `V_n != 0` in `S`, and `x_(e,n) != 1` in `G_e`.

### 1.4 Proof of (b)

Let `W_e` have at most `n` elements, and let `phi` be a homomorphism from `G_e` to a finite group. The forward computation of `M_e` from `(L0; N = n)` is infinite. It never stops, so it is also a forward computation of `M`, and it never uses the glass `g`. So the missing marker `A_g` does not matter. In `P(M)` it lifts to a computation from `V_n` with `e_rho = 0` and `e_pi = 1 + e_tau`. It contains infinitely many Add commands, because each Sub and each zero test is followed by one. Each of them adds one coin to `tau` and to `pi`. So `e_pi` takes every value `>= 1`.

The map `f -> f * a_pi` is an endomorphism of the abelian group `T`, and it induces an endomorphism `E` of the finite group `phi(T)`. Choose `D >= 1` such that `E^D` is idempotent. Then `E^(tD + D) = E^D` for every `t >= 0`. Choose a member `(i; m, e_pi = tD, e_rho = 0)` of the lifted computation with `t >= 1`; here `i != 0`, and `m` stands for the other glasses. Now, as partial words with the markers of `V_n`:

1. `V_n = (i; m, tD, 0)` in `S`, by the computation.
2. `(i; m, tD, 0) = (i; m, tD + D, D)` in `S`, by `D` pumps.
3. `phi[(i; m, tD + D, D)] = phi[(i; m, D, D)]`, since the block `* a_pi^(tD + D)` acts on `phi(T)` as `E^(tD + D) = E^D`.
4. `(i; m, D, D) = (i; m, 0, 0)` in `S`, by undoing `D` pumps.
5. `(i; m, 0, 0) = 0` in `S`, by the drain at `i`. The markers `A_pi` and `A_rho` are present.

Equal words in `S` give equal elements of `G_e`, and zero gives 1. So `phi(x_(e,n)) = 1`.

### 1.5 Proof of (c)

If `W_e` is infinite, every forward computation of `M` is finite, and `pumped-halting-clocked-minsky-group-is-residually-finite` says that `G_e = G_0(P(M))` is residually finite. By the first clause of `kms-group-with-stop-relations-simulates-all-words`, `G_e` lies in the variety `A_p^2 A`, so it is solvable of derived length at most three. This proves the Proposition.

## 2. The host cannot see what finite groups cannot see

**Lemma.** Let `G` be finitely presented, `U` LEF and `psi : G -> U` a homomorphism. If `x` in `G` is trivial in every finite quotient of `G`, then `psi(x) = 1`.

*Proof.* Suppose `psi(x) != 1`. Let `B` be the finite set of values in `U` of 1, of the generators, and of all subwords of the relators and of a word for `x`. As `U` is LEF, there are a finite group `Q` and an injective map `B -> Q` that respects all products `bc = d` with `b, c, d` in `B`, and hence inverses in `B` (enlarge `B` to be closed under inverses). The images of the generators satisfy the relators, so they define a homomorphism `G -> Q`, and it sends `x` to the image of `psi(x) != 1`. This is a finite quotient in which `x` is not trivial. ∎

## 3. The machine watches the host

Let a program list the relations of `U`. Then the words in the generators of `U` that are trivial in `U` can be listed.

Let `e` be given. Let `k` be the number of generators of `P_e`, and let `psi_1, psi_2, ...` be a computable list of all `k`-tuples of words in the generators of `U`. Each homomorphism `G_e -> U` is given by some `psi_j`. Call `j` *ready* when it has been seen that all relators of `P_e` become trivial in `U` under `psi_j`. There are finitely many relators, so each `j` that defines a homomorphism becomes ready after finitely many steps, and no other `j` does.

Consider the following program. It lists a set `W`, starting with the empty set, and works in rounds `r = 1, 2, 3, ...`.

* Make the first `r` steps in the search for ready indices `j <= r`. If some ready `j <= r` has not been treated, take the least one. Let `n` be the number of elements that `W` has at this moment. Wait, without putting anything into `W`, until `psi_j(x_(e,n)) = 1` has been seen in `U`. Then call `j` treated.
* Put one new number into `W`.

The program can be computed from `e`. By the recursion theorem there is an `e` for which the set listed by this program is `W_e` itself, and such an `e` can be computed. Fix it.

**Every wait ends.** Suppose the program waits forever, for `j` and `n`. Then `W_e` has exactly `n` elements. By (b), `x_(e,n)` is trivial in every finite quotient of `G_e`. As `j` is ready, `psi_j` defines a homomorphism `G_e -> U`. By the Lemma `psi_j(x_(e,n)) = 1`. This would be seen after finitely many steps. Contradiction.

**Conclusion.** So all rounds are finite, and `W_e` is infinite. By (c), `G_e` is residually finite; it is finitely presented and solvable of derived length at most three. Let `psi : G_e -> U` be a homomorphism. It is given by some `psi_j`. This `j` becomes ready, and since in each round the least untreated ready index is taken, it is treated at some time. Then `psi(x_(e,n)) = 1` for some `n`, while `x_(e,n) != 1` in `G_e` by (a). So `psi` is not injective. Hence `G_e` does not embed in `U`. ∎

**The first half of the title.** There are only countably many finite presentations. The direct sum of all finitely presented residually finite groups, one for each presentation, is a countable residually finite group, hence LEF, and it contains all of them.

**The corollary.** Suppose a program lists programs that list the relations of LEF groups `H_1, H_2, ...`. The relations of `H_1 + H_2 + ...` (direct sum) can be listed: take disjoint sets of generators, all relations, and let generators of different summands commute. A finite piece of the direct sum lies in a finite sum of the `H_i`, and a finite direct product of LEF groups is LEF, so the direct sum is LEF. By the theorem some finitely presented residually finite group does not embed in it, so it embeds in none of the `H_i`. ∎
