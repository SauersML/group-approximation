---
rg: 2
id: finite-robot-teams-on-infinite-groups-proof
kind: route
title: "Three robots carry a number, stored as a distance, along all words; with coins a team in a torsion group falls apart into clusters that move like single random walkers, and superpolynomial growth makes such walkers miss almost all places"
target: finite-robot-teams-on-infinite-groups
requires: []
---

`|x|` is the word length of `x ∈ G`, the distance of `x, y` is `|x^{-1}y|`. All rules are invariant under left multiplication by elements of `G`; we say "up to translation" for this. `N = {0,1,2,...}`.

## 1. Teams without coins

**One robot.** Its states are eventually periodic, so the set of visited places is `V = E ∪ y h^N W` with `E, W ⊂ G` finite and `y, h ∈ G`. Suppose that `V = G` is infinite. Then `h` has infinite order. Let `w ∈ W`. For all large `n` the place `y h^{-n} w` is not in `E`, so `h^{-n}w = h^j w'` with `j ≥ 0`, `w' ∈ W`, and `h^{-(n+j)} = w'w^{-1}` lies in a finite set. As `n + j ≥ n` is unbounded, this is a contradiction. So `N(G) = 1` only for finite `G`; and in a finite group one robot can remember a walk through all places.

**Two robots.** When the two robots stand together, their two states determine everything up to translation until they stand together again. If they are together infinitely often, then the pairs of states at these times are eventually periodic, and the times between them are bounded, so again `V = E ∪ y h^N W`. If they are together only finitely often, then after the last time each of them moves as a single robot, and `V = E ∪ y_1 h_1^N W_1 ∪ y_2 h_2^N W_2`. If `V = G` is infinite, then `G` is a finite union of cosets of the trivial group and of conjugates of `⟨h_1⟩, ⟨h_2⟩` (or `⟨h⟩`). By a lemma of B. H. Neumann one of these subgroups has finite index, so `G` is virtually cyclic.

Conversely let `⟨h⟩` be infinite of finite index, `G = ⟨h⟩T`, `T` finite. One robot goes from `h^i` to all `h^i t`, `t ∈ T`, and back, then to `h^{i+1}`, and so on for `i = 0, 1, 2, ...`; the other one does the same with `h^{-1}`. So `N(G) = 2`.

**Three robots.** Let `g ∈ G` have infinite order. Let `u = u_1u_2u_3...`, `u_i ∈ S`, be the sequence `w_1 w_1^{-1} w_2 w_2^{-1} ...`, where `w_1, w_2, ...` are all words in `S`, in a computable order. Its partial products visit all of `G`. By Minsky there is a finite program that prints `u` and uses one number `n ≥ 1`, with `n = 1` in the beginning, and the following instructions, for finitely many primes `p`: replace `n` by `pn`; if `p` divides `n`, replace `n` by `n/p` and go to a given line, otherwise go to another given line; print a letter. (Several registers `r_1, r_2, ...` are stored as `n = 2^{r_1}3^{r_2}...`.) We show that three robots `A, B, C` can execute it such that they are at `y = u_1...u_i` when `i` letters have been printed.

A *beat* is a fixed number of steps in which a robot can go from any `z` to `zg`, to `zg^{-1}` or to `zs`, `s ∈ S`, or wait. Robots take notice of each other only at the end of a beat. The state of a robot shows in which phase of its task it is, and meetings that are not mentioned below are ignored. *Home(y,n)* means: `A` and `C` are at `y`, `B` is at `yg^n` and waits, and `A` knows the current line of the program. The instructions are special cases of the following. Let `s ∈ S ∪ {1}` and `d, e ≥ 1`.

*Move(s,d,e)* leads from Home(`y,n`) to Home(`ys, dn/e`) if `e` divides `n`:

- Beat 0: `A` starts from `y` with one step `g` per beat, and counts the beats modulo the primes that occur. At beat `n` it meets `B` and knows whether `e` divides `n`. If not, `A` returns to `C`, and we are in Home(`y,n`) again. If yes, `A` tells `B` what to do.
- `B` goes back with one step `g^{-1}` per beat. At beat `2n` it meets `C` and so knows that it is at `y`. `A` goes back with one step `g^{-1}` in every `d+1` beats, and meets `C` at `y` at beat `(2+d)n`.
- `B` goes on to `ys`, where it arrives at beat `2n+1`, and then along `ys, ysg, ysg^2, ...`, with one step in every `e+1` beats: it arrives at `ysg^i` at beat `2n+1+(e+1)i`.
- When `A` has come to `C`, both go to `ys`, where they arrive at beat `(2+d)n+1`. `C` stays there. `A` goes on with one step `g` per beat, and is at `ysg^i` at beat `(2+d)n+1+i`.
- `A` and `B` stop when `A`, after it has left `C` at `ys`, is at the same place as `B` and `B` has just arrived there. Since the powers of `g` are different, this happens at `ysg^i` with `2n+1+(e+1)i = (2+d)n+1+i`, that is `i = dn/e`. `B` waits there, and `A` goes back until it meets `C`, at `ys`.

Multiplication by `p` is Move(`1,p,1`), division is Move(`1,1,p`), printing `s` is Move(`s,1,1`). At the start all robots are at 1, and `B` goes to `g`; this is Home(`1,1`). So three robots visit every place, and with the case of two robots `N(G) = 3` if `G` has an element of infinite order and is not virtually cyclic. For infinite torsion groups see the theorem of Gusev, Ivanov-Pogodaev and Kanel-Belov, or Theorem 2. This proves Theorem 1.

## 2. One walker with coins in a torsion group

From now on `G` is an infinite finitely generated torsion group. A *walker* is a Markov chain `(q_t, g_t)` on `Q × G`, `Q` finite, where the probability to go from `(q,g)` to `(q',gs)`, `s ∈ S ∪ {1}`, depends only on `q, q', s`. Let `R ⊂ Q` be a recurrent class of the chain `q_t` and `q ∈ R`. Let `L` be the set of all `x` such that `(q,x)` can be reached from `(q,1)`. It is closed under multiplication, so it is a subgroup, because `G` is a torsion group. We call `R` *small* if `L` is finite and *large* if `L` is infinite; this does not depend on `q`, because `aL_{q'}b ⊆ L_q` for suitable `a, b`. If `R` is small and `q_0 ∈ R`, then `g_t` stays in a finite set.

**Lemma 1.** Let `R` be large. There is `C` such that `P(g_t = x) ≤ C t^{-2}` for all `t ≥ 1`, all `x ∈ G`, and all starting points `(q,1)`, `q ∈ R`.

*Proof.* *(a) `L` is finitely generated.* For `r ∈ R` choose a path from `q` to `r` and one from `r` to `q`, with products `a_r, b_r`, and `a_q = b_q = 1`. For a possible transition from `r` to `r'` with the letter `s` we have `a_r s b_{r'} ∈ L` and `a_{r'}b_{r'} ∈ L`, so `a_r s a_{r'}^{-1} ∈ L`. These finitely many elements generate `L`, because every loop at `q` is a product of them.

*(b) Returns to `q`.* Let `μ` be the distribution of `g_t` at the first return to `q`, for the start `(q,1)`, and `A` its support. Then `L = ∪_n A^n`. Let `a ∈ A` and let `r` be its order, so `1 ∈ A^r`. The sets `A^r ⊆ A^{2r} ⊆ ...` have a union `P` that is closed under multiplication, hence a subgroup. If `x ∈ A^n`, choose `0 ≤ j < r` with `n + j ∈ rN`; then `xa^j ∈ P`. So `P` has index at most `r` in `L`, and `P` is infinite and finitely generated. Let `T ∋ 1` be a finite symmetric generating set of `P`. There is `m` with `T ⊆ A^{rm}`. So `ν = μ^{*rm}` is a probability measure on `P` with `ν(z) ≥ c > 0` for `z ∈ T`.

*(c) Growth.* A finitely generated virtually nilpotent torsion group is finite. So by Gromov's theorem, in the form of van den Dries and Wilkie (J. Algebra 89 (1984)), for every `D` there is `c_D ∈ (0,1]` such that the balls `B_n` of `P` with respect to `T` have at least `c_D n^D` elements for all `n ≥ 1`.

*(d) Decay.* For `f ∈ ℓ^1(P)`, `f ≥ 0`, let `E(f) = Σ_{z∈T} ‖f - f(·z)‖²`, with `ℓ^2`-norms. For `z ∈ B_n` we have `‖f - f(·z)‖ ≤ n E(f)^{1/2}`. Let `f_n(x)` be the mean value of `f(xz)`, `z ∈ B_n`. Then `‖f_n‖_∞ ≤ ‖f‖_1/|B_n|`, so

`‖f‖² = ⟨f - f_n, f⟩ + ⟨f_n, f⟩ ≤ n E(f)^{1/2}‖f‖ + ‖f‖_1²/(c_D n^D)`.

Let `‖f‖_1 = 1`, so `‖f‖ ≤ 1`, and let `n` be the smallest integer with `c_D n^D ≥ 2/‖f‖²`. Then `n ≤ 2(2/(c_D‖f‖²))^{1/D}` and `‖f‖ ≤ 2nE(f)^{1/2}`, hence `E(f) ≥ c'‖f‖^{2+4/D}` with `c' > 0` that depends only on `D` and `c_D`. On the other hand

`‖f*ν‖² = ‖f‖² - ½ Σ_{z,z'} ν(z)ν(z') ‖f(·z^{-1}) - f(·z'^{-1})‖² ≤ ‖f‖² - c²E(f)`,

where we kept only the terms with `z = 1` or `z' = 1` and the other one in `T`. So `v_n = ‖ν^{*n}‖²` satisfies `v_{n+1} ≤ v_n - c''v_n^{1+2/D}`. Then `v_{n+1}^{-2/D} ≥ v_n^{-2/D} + 2c''/D`, and `v_n ≤ C n^{-D/2}`. With `D = 20` we get `sup ν^{*n} ≤ v_n^{1/2} ≤ C n^{-5}`. Since `μ^{*(j+rmn)} = μ^{*j} * ν^{*n}`, also `sup_x μ^{*n}(x) ≤ C n^{-5}`, with another `C`.

*(e) All times.* The chain `q_t` on `R` is finite and irreducible. So there are `κ > 0`, `ρ < 1` and `C` such that the probability of fewer than `κt` returns to `q` up to time `t` is at most `Cρ^t`, and the probability of no return in the first `j` steps is at most `Cρ^j`. Suppose that there are exactly `n ≥ κt` returns up to time `t`, the last one at time `t - j`. The position at the `n`-th return has distribution `μ^{*n}`, and what comes after it is independent of what came before. So the probability of this and of `g_t = x` is at most `sup μ^{*n} · Cρ^j`. We sum over `j ≥ 0` and `κt ≤ n ≤ t` and obtain `P(g_t = x) ≤ Cρ^t + C't·t^{-5}`. ∎

## 3. A team falls apart into clusters

We fix a team with coins. A *configuration* of a set `I` of robots consists of their states and places. We say that `I` *runs alone* if the other robots are removed. If `I` and `J` are disjoint sets of robots with given configurations, let `P*(I meets J)` be the probability that a robot of `I` and a robot of `J` are ever at the same place when `I` and `J` run alone and independently. The real run of `I ∪ J` has the same distribution as the independent run up to and including the first time when `I` meets `J`. So `P*(I meets J)` is also the probability of a meeting in the real run, and as long as there is no meeting the two runs have the same distribution.

A configuration of `I` is *tied* if there is a `D` such that the diameter never exceeds `D` when `I` runs alone, whatever the coins do. One robot is always tied. If a configuration is tied, then only finitely many configurations can follow, up to translation. So a tied set moves like a walker: `g_t` is the place of its first robot, and `q_t` consists of all states and of the relative positions. What follows a tied configuration is tied.

**Lemma 2.** Let `a` and `b` be tied configurations of two disjoint sets of robots. If the distance of `y, y' ∈ G` goes to infinity, then `P*(ya meets y'b) → 0`. If the distance of `y` and `x` goes to infinity, then the probability that `ya`, running alone, visits `x` goes to 0.

*Proof.* Let `η > 0`. There is a time `t_1` such that with probability at least `1 - η` both walkers are in recurrent classes at time `t_1`. If the class of a walker is small, then its robots stay within a fixed distance of `y` or `y'` for ever. So if both are small, they do not meet if `y, y'` are far apart. Suppose that the first class is large. The position of each robot is `g_t` times one of finitely many elements. By Lemma 1 the probability that the class is large and that a given robot of the first set is at a given place at time `t > t_1` is at most `C(t - t_1)^{-2}`. The second set is independent, so we may fix its route first. There is no meeting before the time `m = ½|y^{-1}y'| - const`. So the probability of a meeting is at most `C' Σ_{t≥m} (t - t_1)^{-2}`, which tends to 0. The same argument applies if the second class is large. Together, the limes superior is at most `η`. The proof of the second statement is the same, with the fixed place `x` instead of the second set. ∎

**Proposition.** For all `k ≥ 1`:

- `(S_k)` Let a set `I` of `k` robots run alone, from any configuration. With probability 1 there are a time `T` and a partition of `I` such that after `T` robots of different parts never meet, and such that every part is tied at time `T`. (Then we call `I` *settled* at time `T`. It is settled at all later times, with the same partition.)
- `(M_k)` Let `I` and `J` be disjoint nonempty sets of robots, together `k` robots. For every `ε > 0` there is `r` such that `P*(I meets J) ≤ ε` for all configurations in which all robots of `I` have distance at least `r` from all robots of `J`.

*Proof.* `(S_1)` is clear, and `(M_1)` is empty. Let `k ≥ 2`, and assume `(S_j)` and `(M_j)` for all `j < k`.

*Proof of `(M_k)`.* Otherwise there are `ε > 0` and configurations of `I ∪ J`, for `n = 1, 2, ...`, with distance at least `n` between `I` and `J` and with `P*(I meets J) > ε`. We pass to a subsequence such that all states are constant and such that for any two robots the relative position is either constant or goes to infinity. "Constant" is an equivalence relation. Let `P_1,...,P_l` be its classes. Each of them is contained in `I` or in `J`.

*Case `l ≥ 3`.* Any two classes have together fewer than `k` robots. Let all classes run alone and independently. By `(M_j)`, `j < k`, the probability that any two classes ever meet goes to 0. As long as they do not, this run has the same distribution as the one in which `I` and `J` run alone and independently. So `P*(I meets J) → 0`, a contradiction.

*Case `l = 2`.* Then the configurations are `y_n a` of `I` and `y_n' b` of `J` with fixed `a, b`, and the distance of `y_n, y_n'` goes to infinity. Let `η > 0`. By `(S_i)`, `i < k`, there is a time `t_0`, independent of `n`, such that with probability at least `1 - η` both sets are settled at time `t_0`. Up to this time there is no meeting if `n` is large. There are only finitely many possible configurations at time `t_0`, up to translation of `I` and of `J`. Whether `I` and `J` are settled at time `t_0` depends on the future; so fix one of these configurations and partitions of `I` and of `J` into tied parts. The run after `t_0` is a run from this configuration. As long as no two parts of `I ∪ J` meet, it has the same distribution as the run in which all parts run alone and independently. If parts of `I` never meet each other and parts of `J` never meet each other, but `I` meets `J`, then the first meeting of two parts is one of a part of `I` with a part of `J`. So the probability of this is at most a sum of finitely many terms `P*(part of I meets part of J)`, and each of them goes to 0 by Lemma 2. Finally we sum over the finitely many configurations and partitions. Hence the limes superior of `P*(I meets J)` is at most `η`, for every `η`, a contradiction.

*Proof of `(S_k)`.* Let `U` be the event that there are a time `T` and a partition `I = J ∪ J'` into two nonempty sets such that `J` and `J'` never meet after `T`. By `(M_k)` there is `r ≥ 1` such that `P*(J meets J') ≤ ½` for all partitions and all configurations with distance at least `r` between `J` and `J'`. If a configuration of `I` has diameter at least `kr`, then there is such a partition, so the probability of `U` is at least `½`. If its diameter is less than `kr` and it is not tied, then with positive probability a configuration of diameter at least `kr` follows, so `U` has positive probability. Up to translation there are only finitely many configurations of diameter less than `kr`. So there is `δ > 0` such that `P_c(U) ≥ δ` for every configuration `c` that is not tied.

Let `c_t` be the configuration at time `t`. Whether `U` happens does not depend on the first steps. So the conditional probability of `U`, given the first `t` steps, is `P_{c_t}(U)`, and by Lévy's 0-1 law it converges to the indicator function of `U`, with probability 1. So if `U` does not happen, then `c_t` is tied for some `t`, with probability 1, and `I` is settled with only one part. If `U` happens with given `T, J, J'` and a given `c_T`, then from `T` on the run has the same distribution as the independent run of `J` and `J'`, restricted to the event that they do not meet. By `(S_j)`, `j < k`, `J` and `J'` settle in the independent run with probability 1, and then `I` is settled at the maximum of the two times. There are only countably many `T, J, J', c_T`. ∎

## 4. Proof of Theorem 2

Let `η > 0`. By `(S_k)` for the whole team there is `t_0` such that the team is settled at time `t_0` with probability at least `1 - η`. The places visited up to time `t_0` are in a finite set. There are finitely many possible configurations at time `t_0`; fix one of them and a partition of the team into tied parts. The probability that from then on the parts never meet and that one of them visits `x` is at most the sum over the parts of the probability that the part, running alone, visits `x`. By Lemma 2 this goes to 0 as `x` goes to infinity. We sum over the configurations and partitions: the probability that the team is settled at time `t_0` and visits `x` later goes to 0. So the limes superior of `P(x is visited)` is at most `η`, for every `η > 0`.

If `E` is a finite set, then the probability that all places outside `E` are visited is at most the infimum of `P(x is visited)`, `x ∉ E`, which is 0. There are countably many finite sets `E`, so with probability 1 infinitely many places are not visited. The statement on balls follows, because the mean value over balls of a function that tends to 0 tends to 0. ∎

**Remarks.** In Theorem 2 the robots may also start at different places, and they may notice each other at a bounded distance instead of at the same place; the proof is the same. That `G` is a torsion group was used only in section 2: loops form a group, and infinite groups of loops have large growth.

## 5. Signposts

Let `G` be an infinite finitely generated torsion group. By Stallings' theorem a finitely generated group with more than one end has an element of infinite order, so `G` has one end. A connected locally finite graph has a spanning tree with the same ends (Halin; Jung), so the Cayley graph of `G` has a spanning tree `Y` with only one end. Let `v_0 = 1, v_1, v_2, ...` be the ray in `Y` that starts at 1. If we remove its edges, `Y` falls into trees `Y_i ∋ v_i`, and they are finite, because an infinite one would contain a second end of `Y`. By Sekanina's theorem the cube of a finite connected graph has a Hamiltonian path between any two of its vertices. So if `Y_i` has more than one vertex, there is a route through all vertices of `Y_i`, each once, from `v_i` to a neighbour of `v_i`, with steps of length at most 3. The next step, to `v_{i+1}`, has length at most 2. If `Y_i` is only `v_i`, we go directly to `v_{i+1}`. Together we get a route `z_0 = 1, z_1, z_2, ...` through all elements of `G`, each once, with `|z_i^{-1}z_{i+1}| ≤ 3`. Paint `z_i` with a word of length at most 3 in `S` for `z_i^{-1}z_{i+1}`. One robot that starts at 1 and follows the words visits everything.

## 6. A common coin

Let `Γ` be Grigorchuk's group, acting from the right on the orbit `X` of the ray `o = 111...`, and let `G = Z/2 ≀_X Γ = (⊕_X Z/2) ⋊ Γ`, where the generator `a_x` of the copy of `Z/2` with index `x` satisfies `γ^{-1}a_xγ = a_{xγ}`. `G` is generated by `Γ` and `a_o`, and it is an infinite torsion group: a suitable positive power of an element is in `⊕_X Z/2`. Two robots `A` and `B` start at 1, and `B` goes to `a_o`. From then on both hear the same random letters of `Γ` and follow them. So `A` is at `w` and `B` at `a_ow = wa_{ow}`, where `w` is a random walk on `Γ`. After each letter `B` makes the step `a_o`, and undoes it if `A` is not there. It meets `A` if and only if `ow = o`. The Schreier graph of `X` is a half-line with some loops and double edges, so `ow` returns to `o` infinitely often with probability 1, and it also gets arbitrarily far away. Therefore the two robots meet infinitely often, and their distance `|a_{ow}|` is unbounded. So `(S_2)` is false for robots with a common coin. (`A` visits only places in `Γ` and `B` only places in `Γ ∪ a_oΓ ∪ a_oΓa_o`, so they do not visit everything.)
