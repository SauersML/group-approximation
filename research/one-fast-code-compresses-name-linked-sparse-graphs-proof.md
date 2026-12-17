---
rg: 2
id: one-fast-code-compresses-name-linked-sparse-graphs-proof
kind: route
title: "Code the names as a set, then for each value of the relation the subset of linked pairs; a short list of programs replaces knowledge of the relation, and a pseudorandom function shows where speed ends"
target: one-fast-code-compresses-name-linked-sparse-graphs
requires: []
---

Logarithms are to base 2, `h(x) = -x log x - (1-x) log(1-x)`, and `e` is Euler's number. We use `h(x) ≤ x log(e/x)`. All codes are prefix-free, so the mean length is at least the entropy. Constants `K` depend only on the alphabet `A` and on `C`, where `L ≤ C log N`.

## 1. The code

List all pairs of a letter program and a relation program with both indices at most `N`. Run every program for at most `N` steps. If it has not stopped, or returns something outside `{1,...,R}`, `R = floor(N/log N)`, take the value 1. A relation program is given the two names in alphabetical order, so `ρ(a,b)` is symmetric.

**Names.** Fix `φ`. For a set `S` of `N` names let `n_(i,x)` be the number of pairs (name, place) such that `φ` of the beginning before this place is `i` and the letter at this place is `x`. For letter laws `q` we have `∏_(a in S) q(a) = ∏ q_i(x)^(n_(i,x))`. This is largest for `q̂_i(x) = n_(i,x)/Σ_y n_(i,y)`. Send the counts `n_(i,x)`: at most `R|A|` numbers of `O(log N)` bits, together `O(N)` bits. Now walk through the tree of beginnings of names. At a beginning with `m ≥ 1` names below it, say how many of them continue with each letter. Give the split `(m_x)` the multinomial probability `m!/∏ m_x! · ∏ q̂_i(x)^(m_x)`. The product over the tree telescopes to `N! ∏_(a in S) q̂(a)`, since the names are distinct. All factors are rational numbers of polynomial size, and there are at most `(m+1)^|A|` possible splits, so arithmetic coding does this in polynomial time with at most `-log(N! ∏ q̂(a)) + 2` bits.

**Links.** Fix `ρ`. The decoder knows `S`. Let `P_i` be the number of pairs in `S` with value `i`, and `M_i` the number of linked ones. For each `i` with `P_i > 0` send `M_i` (at most `2 log N + 1` bits) and the number of the set of linked pairs in the list of all `M_i`-subsets, `ceil(log binom(P_i,M_i))` bits. For every `F` in `[0,1]`

`binom(P,M) F^M (1-F)^(P-M) ≤ 1`, so `log binom(P,M) ≤ -log(F^M (1-F)^(P-M))`. (1)

**Choice.** Take the best `φ` and the best `ρ` and send their indices and `L`, in `O(log N)` bits. Everything takes polynomial time. The total is at most `-log W(g) + K N` for all `q, F`, if `φ` and `ρ` stop within `N` steps and return numbers up to `R`. Taking means, for a relation source,

`𝔼 length ≤ 𝔼(-log P(G_N)) + 𝔼 log(P(G_N)/W(G_N)) + K N = ent(G_N) + o(N log N)`.

This is item 1. For keys of at most `c log N` bits try all of them together with each program. This multiplies the running time by `O(N^c)` and adds `O(c log N)` bits. If `κ_N = o(N log N)`, the code need not know `κ_N`: it tries all keys of all lengths up to `N log N` and sends the length and the key, in `κ_N + O(log N)` bits. This proves the first two points of item 4.

## 2. What is covered

The law splits as `P(g) = P(S) P(E|S)`, and `W` in the same way. So the condition can be checked for names and links separately.

**Names from an ergodic source.** Let `μ` be the law of the first `L` letters, and `p` the probability that `N` independent draws are distinct. Let `B` be the set of names with `μ(a) > N^(-1-δ/2)`. As `LH ≥ (1+δ) log N`, the Shannon-McMillan-Breiman theorem gives `μ(B) → 0`. For draws outside `B` each atom has probability at most `2N^(-1-δ/2)`, so `p ≥ (1-μ(B))^N ∏_(i<N) (1 - 2iN^(-1-δ/2))` and `log(1/p) = o(N)`. Let `ν` be the law of `N` draws conditioned to be distinct, and `ν_1` the law of the first of them. Then `D(ν_1‖μ) ≤ (1/N) D(ν‖μ^N) = (1/N) log(1/p) → 0`, so `ν_1 - μ → 0` in total variation. Here `P(S) = N! ∏ μ(a)/p`, hence

`𝔼 log(P(S)/W(S)) = N 𝔼_(ν_1) log(μ(a)/q(a)) + log(1/p)`.

Fix `k` and `η > 0`. Let `q` be the Markov law of order `k` with the transition probabilities of the source, where each transition law is mixed with weight `η` with the uniform law on `A`. Then `log(1/q(a)) ≤ L log(|A|/η) = O_η(log N)`, so its means under `ν_1` and `μ` differ by `o(log N)`. The mean under `μ` is at most `L(H_k + log(1/(1-η))) + O_(k,η)(1)`, where `H_k` is the entropy of a letter given the `k` letters before it. Again by the Shannon-McMillan-Breiman theorem, `μ(a) ≤ 2^(-L(H-η))` for `a` in a set of `μ`-probability, and so of `ν_1`-probability, tending to 1. So `𝔼_(ν_1) log(1/μ(a)) ≥ (1-o(1)) L(H-η)`. Together the mean is at most `N L (H_k - H + η + log(1/(1-η))) + o(N log N)`. Since `H_k → H`, this is `o(N log N)` if `k → ∞` and `η → 0` slowly. The letter program returns the last `min(u-1, k_N)` letters before place `u`, with `k_N = floor(log N/(3 log |A|))`. This serves all slower `k` at once, since `q` is free. If the names are a fixed set, or independent and uniform on `K ≥ N` strings that can be generated letter by letter, then `log(P(S)/W(S)) ≤ log(N^N/N!) ≤ N log e`.

**Independent links.** Let links be independent given `S`, with probabilities `p(a,b)`. Put `F_i = 𝔼M_i/𝔼P_i`. As `(1-F) log(1/(1-F)) ≤ F log e`,

`𝔼(-log W(E|S)) ≤ Σ_i 𝔼M_i log(e/F_i)`. (2)

On the other side `𝔼(-log P(E|S)) = 𝔼 Σ_pairs h(p) ≥ 𝔼 Σ_(ab in E) log(1/p(a,b))`. So the difference is at most `𝔼 Σ_(ab in E) log(e p(a,b)/F_ρ(a,b))`. It is `o(N log N)` if `𝔼|E| = O(N)` and `𝔼 Σ_(ab in E) log⁺(p(a,b)/F_ρ(a,b)) = o(N log N)`.

The condition in item 2 is enough for this. Links with `p ≤ N^(o(1)) F` add `o(log N)` each. Let `x_i` be the expected number of the other links with value `i`, and `X = Σ x_i = o(N)`. For them `log⁺(p/F_i) ≤ log(1/F_i) ≤ log(𝔼P_i/x_i)`, since `F_i ≥ x_i/𝔼P_i`. By concavity of the logarithm they add at most `Σ x_i log(𝔼P_i/x_i) ≤ X log(N^2/(2X)) = o(N log N)`.

**The models of Aldous and Ross, section 4.** The names are a fixed set (integers in binary, or pairs of such) or uniform distinct strings.

* *Erdős-Rényi:* `ρ` is constant.
* *Small worlds:* let `ρ = 1` for neighbours on the torus, which are always linked, and `ρ = 2 + floor(log distance)` otherwise. The probabilities `a r^(-γ)` with one value of `ρ` differ by at most a factor `2^γ`.
* *Hamming distance:* `ρ` is the distance plus 1, and `p` depends on `ρ` only.
* *Vertex `k` linked to `min(k-1, V_k)`:* let `ρ` tell whether the two integers are neighbours. (2) used only the means of `M_i`, not independence. Neighbouring integers form `N-1` pairs and cost `O(N)`. The expected number of other links is `N/2 + O(1)`, among at most `N^2/2` pairs, so they cost `(1/2) N log N + O(N)`. This is the entropy up to `o(N log N)`.
* *Uniform labelled tree:* with `ρ` constant (2) gives `N log N + O(N)`, and the entropy is `(N-2) log N`.

**Unknown exponent.** The table `T_k` is determined up to `O(k_N/L)` by `T_(k_N)` if `k ≤ k_N`. Let `ρ` return `T_(k_N)(a,b)`, with `a` before `b` in the alphabet and with entries rounded to multiples of `|A|^(-3k_N)`. There are `|A|^(2k_N)` entries, so rounding changes `T_k` by at most `|A|^(-k_N)`. Here `k_N → ∞` so slowly that there are at most `N^(1/2)` rounded tables. As `θ` is uniformly continuous, `p` varies only by factors `N^(o(1))` on the pairs with one value of `ρ`.

**Lemma 1 of Aldous and Ross.** It says that the entropy is `o(N log N)` if the names are fixed, there are at most `βN` links for a constant `β`, except with probability `o(N^(-1) log N)`, and, with probability tending to 1, all but `o(N)` links go from a vertex `i` to one of the first `M_N = N^(o(1))` vertices in a given order `j(i,1), j(i,2), ...` that belongs to `i`. The sources with a long key in section 4 satisfy this with `M_N = 1` and `j(i,1) = f(i)`. So no code is universal for all sources in that lemma.

## 3. Networks that grow

A **history** of `g = (S,E)` with at most `J` rounds is a map `λ: S → {1,...,J}` such that linked vertices have different values. Let `S_j` be the vertices with value `j`, `n_j` their number, and `g_(<j)` the named graph on the earlier ones, with `λ`. For `v` in `S_j` let `X_v` be the set of its neighbours in earlier rounds. A *growth program* `ρ` reads `N, j, g_(<j)`, a name `a` not in `g_(<j)` and a set `X` of vertices of `g_(<j)`, and returns a number up to `R'` or "forbidden". Let `K_(j,c)` be the number of pairs `(a,X)` with value `c`, and let `F_(j,c) ≥ 0` satisfy `Σ_c K_(j,c) F_(j,c) ≤ 1`. Put

`V(g,λ) = ∏_j n_j! ∏_(v in S_j) F_(j,ρ(v))`.

This is the probability that `n_j` independent draws of (name, older neighbours) in each round give `g` with history `λ`.

**Proposition.** Let `J_N = N^(o(1))` and `J_N R'_N = o(N)`. There is a computable code with `length(g) ≤ -log V(g,λ) + o(N log N)`, uniformly in `g`, in histories `λ` with at most `J_N` rounds without forbidden vertices, in the first `N` growth programs (run for a fixed computable time) and in `F`.

*Proof.* Send the program, the numbers `n_j`, and for each round and each value `c` the number `m_c` of new vertices with this value. This takes `O(log N + J_N(R'_N+1) log N) = o(N log N)` bits. Then send the set of the `m_c` pairs `(a_v,X_v)` as a subset of the list of all `K_(j,c)` pairs. The decoder rebuilds `g` round by round. In one round the multinomial theorem gives `(n!/∏ m_c!) ∏ (K_c F_c)^(m_c) ≤ 1`, so `-log(n! ∏ F_c^(m_c)) ≥ Σ log(K_c^(m_c)/m_c!) ≥ Σ log binom(K_c,m_c)`. Rounding costs one bit for each round and value. The coder tries all histories and programs and takes the best. The history itself need not be sent. ∎

So the code is universal for all sources for which some random history satisfies `𝔼(-log V(G_N,λ)) ≤ ent(G_N) + o(N log N)`.

**The hybrid model.** Vertices arrive one by one. A new vertex `v` is linked to each earlier one with probability `α/N`. Let `X_v` be the set of these neighbours and `q_v` their number. In each place it takes a letter at random from the `q_v` letters of its neighbours in that place and one fresh uniform letter. Let `G^ord` be the graph with the arrival times shown and `G` the one without. For distinct names the chain rule gives `ent(G^ord) ≤ ent(G) + log N!`, since `G^ord` is `G` with an order of its vertices. (Aldous and Ross prove that this is an equality up to `o(N log N)`. We do not need that.)

Let `λ(v)` be 1 plus the length of the longest path from `v` that always goes to earlier vertices. Linked vertices have different values, and the neighbours of `v` in earlier rounds are exactly `X_v`. The expected number of such paths with `l` links is at most `N α^l/(l+1)!`. So with `J_N = ceil(log^2 N)` there are more than `J_N` rounds only with probability `o(1)`. The same holds for the event that some `q_v > log^2 N`. In these exceptional cases use a plain code with `O((N + |E|) log N)` bits. This adds `o(N log N)` to the mean by the Cauchy-Schwarz inequality, and one bit tells which code is used.

Put `D = ceil(log log N)`. If `q = |X| ≤ D`, the growth program returns `q` and the numbers `h_i` of places in which exactly `i` of the names in `X` have the letter of `a`, for `i = 0,...,q`. If `D < q ≤ log^2 N` it returns `q`. For larger `q` it returns "forbidden". There are `N^(o(1))` values. With `n_(<j)` the number of earlier vertices put

`F = 2^(-q-1) · binom(n_(<j),q)^(-1) · ∏_i ((1+|A|i)/((1+q)|A|))^(h_i)` for `q ≤ D`, and `F = 2^(-q-1) binom(n_(<j),q)^(-1) |A|^(-L)` otherwise.

For fixed `X` the last factor is a probability law in `a`. For `q ≤ D` it is the true law `p(a|X)` of the new name. So `Σ K_c F_c ≤ 1`. By convexity `Σ_j log n_j! ≥ N log(N/J_N) - N log e`. Hence

`𝔼(-log V) ≤ -N log N + 𝔼|E| log N + Σ_v 𝔼 log(1/p(a_v|X_v)) + o(N log N)`,

where the vertices with `q_v > D` add at most `L log|A|` each, and their expected number is `o(N)`. By the chain rule `ent(G^ord) = Σ_v (ent(X_v) + 𝔼 log(1/p(a_v|X_v)))`, and `Σ_v ent(X_v) = binom(N,2) h(α/N) = 𝔼|E| log N + O(N)`. So the mean length is at most `ent(G^ord) - N log N + o(N log N) ≤ ent(G) + o(N log N)`.

One detail is left. In this model a few names may coincide. Aldous and Ross change the names of a set `Z` of vertices with `𝔼|Z| = o(N)`. This changes the factor `p(a_v|X_v)` only for `v` in `Z` and for later neighbours of `Z`, and each such factor is still at least `((1+q_v)|A|)^(-L)`. Let `Y_v` be the sum of `1+q_w` over `v` and its later neighbours `w`. The second moments of `Y_v` are bounded, so `𝔼 Σ_(v in Z) Y_v ≤ T 𝔼|Z| + O(N/T)` for every `T`, which is `o(N)`. The extra cost is at most a constant times `log N` times this. The entropy changes little, too: from the changed graph with arrival times one gets the old one back by naming the set `Z` (at most `N` bits) and the old names in it (`O(log N)` bits each). So `ent(G^ord)` before the change is at most its value after the change plus `o(N log N)`. ∎

## 4. Long keys and hidden keys

**Long keys.** Let `κ_N ≥ ε N log N` with `0 < ε < 1`. Let the names be `0,...,N-1` in binary, and let the key list for each vertex `i < s = floor(εN)` a vertex `f(i) ≥ s`. The relation is 1 if one name is `f` of the other, and 2 otherwise. Take `F_1 = 1` and `F_2 = 0`. For each key the graph is fixed, so the source has entropy 0. Different `f` give different graphs. So there are `(N-s)^s` graphs, and in every prefix-free code one of them has length at least `s log(N-s) = εN log N - O(N)`. Choosing the worst key for each `N` gives one source.

**Hidden keys.** Assume that one-way functions exist. By Håstad, Impagliazzo, Levin and Luby, and Goldreich, Goldwasser and Micali, there are pseudorandom functions. Let `N = 2^n` and let `f_w^1,...,f_w^r` be pseudorandom functions from `{0,1}^n` to itself, with a common key `w` of `κ = ceil(N^ε)` bits (put `i` in front of the argument of one function). Let `G_w` have all strings of `n` bits as names and the links `{v, f_w^i(v)}` for all `v` and `i` with `f_w^i(v) ≠ v`. For uniform `w` the entropy is at most `κ`, and `G_w` is made in time polynomial in `N`.

Let `G` be the same graph for `r` independent truly random functions. A graph `g` with degrees `d_v` comes from at most `∏_v (d_v+1)^r ≤ (2r+1)^(rN)` tuples of functions, since `Σ_v (d_v+1) ≤ (2r+1)N`. So every single graph has probability at most `(2r+1)^(rN) N^(-rN)`. Given a code with coding in polynomial time, put `l = rN log N - rN log(2r+1) - N`. Fewer than `2^(l+1)` words have length at most `l`, so `P(length(G) ≤ l) ≤ 2^(1-N)`. The test "is the code word of the graph at most `l` bits long" takes time polynomial in `N`, hence in `κ`, and reads the functions at `rN` points. So `P(length(G_w) ≤ l)` is negligible, too. The mean length for `G_w` is at least `(1-o(1)) l = (1-o(1)) r N log N`. ∎

With the key known, `ρ_w(a,b)`, which tells whether one name is some `f_w^i` of the other, is computed in time `N^(O(ε))`, and `W(E|S) = 1` for `F_1 = 1`, `F_2 = 0`. So, for small `ε`, these are relation sources with a random key of about `N^ε` bits, and by section 1 a computable code needs only `O(N)` bits on average.
