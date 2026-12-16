---
rg: 2
id: four-robots-see-the-jump-of-the-word-problem-proof
kind: route
title: "The fourth robot marks the start, so a team can ask whether a calculated word is trivial; on H x K with K a torsion group three robots stay at bounded distance in the direction of K, so finitely many questions suffice; Hall's central elements over Grigorchuk's group give every degree"
target: four-robots-see-the-jump-of-the-word-problem
requires: [fate-of-robot-teams-on-groups, finite-robot-teams-on-infinite-groups]
---

Conventions as in the [proof](fate-of-robot-teams-on-groups-proof.md) for `fate-of-robot-teams-on-groups`; "Lemma 1" and "Lemma 2" are the lemmas there. `S` is the finite symmetric generating set, `S_1 = S ∪ {1}`.

## 1. Bounds for all groups

*From above.* If a program may ask which words are trivial in `G`, it can simulate a team tick by tick: it keeps the places as words and asks which of them are equal. So "the team stops" is the statement that a certain program with questions about `WP(G)` stops, and that program is computable from the team. Hence `Stop_k(G) ≤_T WP(G)'` for all `k`.

*From below.* `WP(G) ≤_T Stop_2(G)`: for a word `w`, one robot waits at `1` and the other one walks along `w` and then looks whether it is at the same place. If so, it stops, and otherwise it stays there for ever in another state. Adding robots that do nothing gives `Stop_k(G) ≤_T Stop_{k+1}(G)`.

If `G` has an element of infinite order, then `0' ≤_T Stop_3(G)`: by section 2 of the proof for the first page, a Minsky program can be turned into a team of three robots that stops if and only if the program stops, and "the Minsky program stops" is as hard as `0'`. With `WP(G) ≤_T Stop_3(G)` this gives the first sentence of part 3.

## 2. Part 1

Let `G` be a torsion group. With questions about `WP(G)` we simulate a given team until it stops or a configuration occurs for the second time. By Lemma 2 one of the two happens. So `Stop_k(G) ≤_T WP(G)`, and for `k ≥ 2` the other direction is in section 1. ∎

## 3. Part 2

Let `g ∈ G` have infinite order and `k ≥ 4`. By section 1 it is enough to show `WP(G)' ≤_T Stop_4(G)`. Let `P` be a program that may ask questions "is `w = 1` in `G`?" for words `w` that it has calculated. We build a team of four robots that stops if and only if `P` stops.

The robots `A, B, C` work as in section 1 of the [proof](finite-robot-teams-on-infinite-groups-proof.md) for the robots page. In the state *Home(y,n)* the robots `A` and `C` are at `y`, `B` is at `yg^n`, and `A` knows the current line of the program. The procedures described there can do the following with a number `n ≥ 1`: multiply it by a given prime; test whether a given prime divides it, and divide by it; "print a letter `s ∈ S`", that is, go from Home(`y,n`) to Home(`ys,n`). By Minsky, a program that uses finitely many registers can be carried out with one number `n = 2^{r_1}3^{r_2}...`. So `A, B, C` can carry out everything in `P` except the questions.

The robot `D` waits at `1` during the whole time. Meetings with `D` are ignored except at the following moment. Suppose that the team is in Home(`1,n`) and that `P` asks whether `w = 1`, where `w` is coded in `n`. Then `A, B, C` print the letters of `w` one after the other. They are then in Home(`w,n'`), where `n'` still contains `w`. Now `A` looks whether `D` is at the same place. This is so if and only if `w = 1`. `A` remembers the answer in its state, then `A, B, C` print the letters of `w^{-1}`, so that they are in Home(`1,n''`), and they go on with the line of the program that belongs to the answer. When `P` stops, `A` gets into the state *stop*. ∎

## 4. Part 3: three robots on H x K

Let `K` be a finitely generated torsion group, `H` a finitely generated group with an element of infinite order, and `G = H × K`. We show `Stop_3(G) ≤_T WP(K) ⊕ WP(H)'`. If `WP(H)` is solvable, this is `WP(K) ⊕ 0'`, and by section 1 `WP(K) ⊕ 0' ≤_T Stop_3(G)`. For `x ∈ G` let `x_K` be its coordinate in `K`.

**Lemma A.** Let one robot or two robots run alone on `G = H × K`, from any configuration. Then the `K`-coordinates of the visited places form a finite set.

*Proof.* For one robot this follows from Lemma 1, because `h_K` has finite order. Let there be two robots. If there is a last time at which they are together, then after it each of them runs alone, and we apply the first case. If they are never together, the first case applies from the start. If they are together infinitely often, then at two of these times, `t < t+j`, they have the same pair of states. So the configuration at time `t + j` is `g` times the one at time `t` for some `g ∈ G`, and the configuration at time `t + ij + l` is `g^i` times the one at time `t + l`. Since `g_K` has finite order, finitely many `K`-coordinates occur. ∎

**Lemma B.** For every team of three robots on `H × K` that starts at `1` there is a finite set `F ⊂ K` such that at all times and for any two robots, at places `x` and `x'`, we have `(x^{-1}x')_K ∈ F`.

*Proof.* Consider all configurations of one robot with place in `S_1`, or of two different robots of the team with both places in `S_1`. There are finitely many. For each of them let the one or two robots run alone. By Lemma A, the `K`-coordinates of all places visited in all these runs form a finite set `V ⊂ K`. We may assume `1 ∈ V`.

We choose times `t_0 < t_1 < ...` (finitely or infinitely many), and for each `t_i` a *pair* of robots that are at the same place `y_i` at time `t_i`; the third robot is called *single*. Let `t_0 = 0`, with any pair. Given `t_i` and its pair, let `t_{i+1} > t_i` be the first time after `t_i` at which the single robot is at the same place as a robot of the pair, if there is such a time. The new pair consists of the single robot and one robot of the old pair at the same place; the other robot of the old pair is the new single robot.

At time `t_i + 1` the robots of the pair are at places in `y_iS_1`, and the single robot is at a place in `y_i x_i S_1`, where `y_ix_i` is its place at time `t_i`. From then on up to and including the time `t_{i+1}` (or for ever, if there is no `t_{i+1}`), the two robots of the pair move like the two robots alone, and the single robot moves like one robot alone, because the single robot does not meet the others before the time `t_{i+1}`. So during this time the `K`-coordinates of the places of the pair are in `(y_i)_K V`, and that of the place of the single robot is in `(y_ix_i)_K V`.

At time `t_{i+1}` the new pair is at `y_{i+1}`, and the new single robot, which was in the old pair, is at `y_{i+1}x_{i+1}`. One robot of the new pair was in the old pair too. So `(y_{i+1})_K` and `(y_{i+1}x_{i+1})_K` are both in `(y_i)_KV`, and `(x_{i+1})_K ∈ V^{-1}V`. For `i = 0` all robots are at `1`, so `x_0 = 1`, and `1 ∈ V^{-1}V`. Hence `(x_i)_K ∈ V^{-1}V` for all `i`. So at all times all relative positions have `K`-coordinates in the finite set `F` that consists of `V^{-1}V`, `V^{-1}(V^{-1}V)V` and the inverses of its elements. ∎

**The algorithm.** The choice of `S` does not matter, so let `S` consist of finite symmetric generating sets of `H` and of `K`. Let a team of three robots be given. For `r = 1, 2, 3, ...` we ask `WP(K)` which words of length at most `2r + 2` in the generators of `K` are trivial. With this finite list we write a program `P_r` that may ask questions about `WP(H)`, but not about `WP(K)`, and that simulates the team as follows. It keeps the states of the robots, their coordinates in `H` as words, and for any two robots a word of length at most `r` for the `K`-coordinate of their relative position. If two robots make steps with the `K`-coordinates `s, s'`, each of them a generator of `K` or trivial, the relative position `z` becomes `s^{-1}zs'`, a word of length at most `r + 2`; the list tells whether it is equal to some word of length at most `r`. If so, the program goes on with such a word. If not, `P_r` stops and says *out of range*. The list also tells which words of length at most `r` are trivial, and `WP(H)` tells which robots have the same coordinate in `H`; so the program knows which robots are at the same place. If a robot gets into the state *stop*, `P_r` stops and says *stop*.

For every `r` we ask `WP(H)'` whether `P_r` will ever say *out of range*. If `r` is at least the length of every element of the set `F` of Lemma B, this does not happen. So after finitely many `r` we find one for which `P_r` never says *out of range*. For this `r` the program `P_r` simulates the team correctly for ever, and we ask `WP(H)'` whether it will say *stop*. The answer tells whether the team stops. ∎

(If `K` is infinite, there are teams of four robots without such a set `F`: in section 3 the robots `C` and `D` are at `w` and `1`, for all words `w` about which the program asks.)

## 5. Part 4: torsion groups with a word problem of every degree

Let `Γ` be Grigorchuk's group. We use the following known facts (R. Grigorchuk, 1980 and 1984). `Γ` is a finitely generated infinite torsion group with solvable word problem. It acts on the infinite binary tree, whose vertices are the finite words in `0, 1`, and for every `n` it permutes the `2^n` words of length `n` transitively. So it acts on the infinite words, and the action of a generator on an eventually constant word can be computed and gives an eventually constant word. We let `Γ` act from the right. Let `o = 111...` and let `Ω` be its orbit. For two different `x, y ∈ Ω` let `|x ∧ y| ∈ N = {0, 1, 2, ...}` be the length of their longest common beginning. Then `|xγ ∧ yγ| = |x ∧ y|` for `γ ∈ Γ`.

Let `X ⊆ N`. Let `C` be the vector space over the field with two elements that has a basis `z_n`, `n ∈ N \ X`, and put `z_n = 0` for `n ∈ X`. Let `E` be the vector space over the same field with basis `e_x`, `x ∈ Ω`. Choose a total order on `Ω` and let `β: E × E → C` be bilinear with `β(e_x,e_y) = z_{|x∧y|}` if `x < y`, and `0` if `x ≥ y`. As before, `(v,c)(v',c') = (v+v', c+c'+β(v,v'))` makes `N_X = E × C` a group, in which `C` is central, `(e_x,0)² = 1`, and for `x ≠ y` the commutator of `(e_x,0)` and `(e_y,0)` is `(0, z_{|x∧y|})`.

*`Γ` acts on `N_X`.* Consider the group given by generators `e_x`, `x ∈ Ω`, and `z_n`, `n ∈ N`, and the relations: all generators have square 1; the `z_n` commute with everything; `[e_x,e_y] = z_{|x∧y|}` for `x ≠ y`; `z_n = 1` for `n ∈ X`. With these relations every element can be written as `e_{x_1}...e_{x_l}z` with `x_1 < ... < x_l` and a product `z` of different `z_n`, `n ∉ X`. The relations hold in `N_X`, and the images of these products in `N_X` are different. So the group is `N_X`. The relations do not change if every `e_x` is replaced by `e_{xγ}`. So `Γ` acts on `N_X` by automorphisms with `e_x ↦ e_{xγ}`, `z_n ↦ z_n`.

Let `K_X = N_X ⋊ Γ`, with `γ^{-1}e_xγ = e_{xγ}`.

- *Finitely generated:* by `Γ` and `e_o`. The conjugates of `e_o` are all `e_x`, and every `z_n` with `n ∉ X` is `[e_o, e_{oγ}]` for some `γ ∈ Γ` for which `oγ` begins with exactly `n` ones; such a `γ` exists, because `Γ` is transitive on the words of length `n + 1`.
- *Torsion:* for `k ∈ K_X` some power `k^m`, `m ≥ 1`, is in `N_X`, and `u^4 = 1` for all `u ∈ N_X`, because `u² ∈ C`.
- *`X ≤_T WP(K_X)`:* for every `n` we find a word for an element `γ_n ∈ Γ` for which `oγ_n` begins with exactly `n` ones, by trying. Then `n ∈ X` if and only if the word for `[e_o, γ_n^{-1}e_oγ_n]` is trivial in `K_X`.
- *`WP(K_X) ≤_T X`:* let a word in the generators be given. We first decide whether its image in `Γ` is trivial. If so, the word is equal to a product of elements `γ^{-1}e_oγ = e_{oγ}` with known `γ`. We compute the points `oγ`, which are eventually constant words, sort the product and obtain `e_{x_1}...e_{x_l}` with `x_1 < ... < x_l` times a product of finitely many known `z_n`, each to the power 0 or 1 (for this let the order on `Ω` be a computable one, for example that of the numbers of the words in a list of all eventually constant words). The word is trivial if and only if `l = 0` and all `n` for which `z_n` occurs are in `X`.

So `WP(K_X) ≡_T X`. ∎

## 6. Part 5: groups on which two robots reach the jump

Let `X ⊆ N`. Take the solvable group with two generators in section 5 of the proof for the first page, with other orders of the central elements `z_n`, `n ≥ 1`. For `k ≥ 0` let `z_{2k+1}` have the order `2^T` if the `k`-th program with questions about `X` stops after `T ≥ 1` steps, and infinite order if it does not stop; let `z_{2k+2}` be trivial if `k ∈ X`, and of order 2 if not. Let `G_X` be the group.

- *`WP(G_X) ≤_T X`:* as there; for odd `n` one has to run a program with questions about `X` for at most `log_2|k_n|` steps, and for even `n` one asks whether `n/2 - 1 ∈ X`.
- *`X ≤_T WP(G_X)`:* `k ∈ X` if and only if the word for `z_{2k+2} = [e_0, e_{2k+2}]` is trivial.
- *`X' ≤_T Stop_2(G_X)`:* the `k`-th program with questions about `X` stops if and only if `z_{2k+1}` has finite order. By sections 5 and 1 of the proof for the first page, the question whether a word has finite order is a chase question, and every chase question is a question about the fate of two robots. Neither step needs that the word problem is solvable.

With section 1, `Stop_2(G_X) ≤_T WP(G_X)' ≡_T X'`. So `Stop_2(G_X) ≡_T X'`. ∎

## 7. The examples on the claim page

For a finitely generated torsion group `K` we have `WP(Z × K) ≡_T WP(K)`. By parts 2 and 3, on `Z × K` three robots reach `WP(K) ⊕ 0'` and four reach `WP(K)'`. With `K = K_X` these are `X ⊕ 0'` and `X'`. For `X = 0'` the first is `0'` and the second `0''`, which is strictly harder. There is a set `X` that is not computable and has `X' ≡_T 0'`: by the low basis theorem (C. Jockusch and R. Soare, *Π⁰₁ classes and degrees of theories*, Trans. Amer. Math. Soc. 173 (1972), 33–56) every nonempty `Π⁰₁` class of sets has a member `X` with `X' ≡_T 0'`, and there are such classes without computable members. Then `X ≤_T X' ≡_T 0'`, so both are `≡_T 0'`. If `WP(G)` is solvable, then `WP(G)' ≡_T 0'`, and by part 3 three robots reach it.

*Strictly between.* Let `G = G_X × K_Y`. Then `WP(G) ≡_T X ⊕ Y`. By part 3, `Stop_3(G) ≤_T Y ⊕ X'`. Teams that use only the generators of the factor `G_X` show `X' ≤_T Stop_3(G)`, and `Y ≤_T WP(G) ≤_T Stop_3(G)`. So `Stop_3(G) ≡_T X' ⊕ Y`. Now let `X = 0'`, and let `Y` be a set with `0' ≤_T Y`, `Y ≤_T 0''`, not `0'' ≤_T Y`, and `Y' ≡_T 0'''`. Such a set exists: this is the theorem of Sacks that there is an incomplete recursively enumerable set whose jump is `0''` (*Recursive enumerability and the jump operator*, Trans. Amer. Math. Soc. 108 (1963), 223–239), relative to `0'`. Then `WP(G) ⊕ 0' ≡_T Y`, `Stop_3(G) ≡_T 0''`, and `WP(G)' ≡_T 0'''`, and each is strictly harder than the one before.
