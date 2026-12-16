---
rg: 2
id: unstable-group-with-linear-query-tester-proof
kind: route
title: The only exact solutions have A = 1, translation and doubling on Z/3^r give almost solutions, and solutions are tested by one fixed list of words
target: unstable-group-with-linear-query-tester
requires: []
---
`d` is the normalized Hamming distance on `Sym(n)`. It is bi-invariant. Permutations are composed as
functions, so `(ST)(x) = S(T(x))`.

**1. Exact solutions.** Let `(A,B)` be a solution in `Sym(n)` and `C = B A B^(-1)`. Then
`C A C^(-1) = A^2`. Let `m` be the order of `A`. It is also the order of `C`. Hence
`A = C^m A C^(-m) = A^(2^m)`, and `m` divides `2^m - 1`. Suppose `m > 1` and let `q` be the smallest
prime divisor of `m`. Then `q` is odd. Let `t` be the order of 2 in the multiplicative group modulo
`q`. Then `t > 1`, `t` divides `m`, and `t` divides `q - 1`. So `m` has a prime divisor smaller than
`q`, which is a contradiction. So `m = 1` and `A = 1`. Conversely, `(1,B)` is a solution for every `B`.
The same argument applies in every finite group. So every homomorphism from `Gamma` to a finite group
kills `a`, and it factors through

    pi : Gamma -> Gamma/<<a>> = Z,    a -> 0,  b -> 1.

(This group is due to G. Baumslag, J. Austral. Math. Soc. 10 (1969), 497--498.)

**2. Almost solutions.** Let `r >= 1`, `n = 3^r`, `X = Z/3^r`, `A(x) = x + 1` and `M(x) = 2x`. Then `A` is an
`n`-cycle, `M` is a permutation, and `M A M^(-1)(x) = 2(x/2 + 1) = x + 2`. So `M A M^(-1) = A^2`.

*`M` has `r+1` cycles.* For `0 <= k <= r` let `X_k` be the set of elements of additive order `3^k`. It
consists of the elements `3^(r-k) u` with `u` a unit modulo `3^k`. Since 2 is a primitive root modulo
every power of 3, `M` permutes `X_k` transitively. So the `X_k` are the cycles of `M`.

*An `n`-cycle near `M`.* Write the cycles of `M` as `(x_(k,1), x_(k,2), ..., x_(k,l_k))` for
`k = 0,...,r`. Let `C` be the permutation that agrees with `M`, except that it sends the last element
of each cycle to the first element of the next one (the next one after `k = r` is `k = 0`). Then `C`
is an `n`-cycle, and it differs from `M` in at most `r+1` points.

`A` and `C` are both `n`-cycles, so there is `B` in `Sym(X)` with `C = B A B^(-1)`. The permutations
`C A C^(-1)` and `M A M^(-1) = A^2` satisfy

    d(C A C^(-1), M A M^(-1)) <= d(C,M) + d(C^(-1), M^(-1)) = 2 d(C,M) <= 2(r+1)/3^r.

So `(A,B)` violates the relation on at most `2(r+1)` of the `3^r` points. By step 1 every solution has
first coordinate 1, and `d(A,1) = 1`. So `(A,B)` has distance at least 1 from every solution. Since
`2(r+1)/3^r -> 0`, the relation is not stable. Permutation stability of a finitely presented group does
not depend on the finite presentation (Arzhantseva--Paunescu). So `Gamma` is not permutation stable.

**3. Testing.** Let `Gamma` be any group with a finite generating set `S`, and suppose that there is a
homomorphism `pi` from `Gamma` onto a free group `F` with finite basis `t_1,...,t_k` (`k >= 0`) such
that every homomorphism from `Gamma` to a finite group factors through `pi`. By step 1 this holds for
the group in the statement, with `F = Z`. Let `E` be the set of all words in `F_S` that are trivial in
`Gamma`. If `Gamma = <S | E_0>`, then `E` and `E_0` have the same solutions.

For `s` in `S` write `pi(s) = v_s(t_1,...,t_k)` as a word in the basis. Since `pi` is onto, choose
words `u_1,...,u_k` in `F_S` whose images in `F` are `t_1,...,t_k`. For `s` in `S` put

    p_s = s^(-1) v_s(u_1,...,u_k)  in F_S,        P = { p_s : s in S }.

*Solutions satisfy `P`.* Let `tau` be in `Sol_E(n)`. It defines a homomorphism `Gamma -> Sym(n)`, which
factors through `pi`. The word `p_s` has trivial image in `F`. So `p_s(tau) = 1`.

*A tuple far from solutions violates `P` often.* Let `sigma` be any tuple in `Sym(n)^S`. Put
`T_i = u_i(sigma)` and `tau_s = v_s(T_1,...,T_k)`. Then `tau = (tau_s)` is a solution, because it is the
composition of `pi` with the homomorphism `F -> Sym(n)` that sends `t_i` to `T_i`. We have
`p_s(sigma) = sigma_s^(-1) tau_s`, so `p_s(sigma) x = x` if and only if `sigma_s x = tau_s x`. If
`sigma` is in `Sol_E^(>= eps)(n)` then

    sum over s of  Prob_x( p_s(sigma) x != x )  =  sum over s of d(sigma_s, tau_s)  >=  eps,

so for some `s` the probability is at least `eps/|S|`.

*Fixed radius BS-rigidity.* For a solution, `N_(tau,P)` is the point mass at the full set `P`. For
`sigma` in `Sol_E^(>= eps)(n)`, `N_(sigma,P)` gives the full set `P` mass at most `1 - eps/|S|`. So
their total variation distance is at least `eps/|S|`.

*The tester.* Take `N = ceil(5|S|/eps)` independent uniform points `x_1,...,x_N` and accept if and only
if `p_s(sigma) x_i = x_i` for all `s` and `i`. The number of queries is at most `N` times the total
length of the words `p_s`, which is `O(1/eps)`. Solutions are always accepted. A tuple in
`Sol_E^(>= eps)(n)` is accepted with probability at most `(1 - eps/|S|)^N <= e^(-5) < 0.01`.

*It is a Local Statistics Matcher.* That algorithm, with word set `P`, repetition factor `N` and
proximity parameter `delta'`, accepts if and only if the empirical distribution of
`{w in P : w(sigma) x_i = x_i}` over `i = 1,...,N` is within `delta'` of `N_(tau,P)` for some solution
`tau`. Every `N_(tau,P)` is the point mass at `P`. So for `0 < delta' < 1/N` it accepts exactly when
all `N` samples give the full set `P`, which is the tester above. So the bound `O(1/eps)` also holds
for the Local Statistics Matcher.

*It is a proximity oblivious tester.* The test that samples one point and checks the words in `P` does
not depend on `eps`. It accepts solutions with probability 1 and rejects tuples in `Sol_E^(>= eps)(n)`
with probability at least `eps/|S|`. QED

**Remark.** With `k = 0` step 3 says that every finitely generated group without nontrivial finite
quotients is testable with `O(1/eps)` queries. An infinite sofic group of this kind is not
permutation stable, because a sofic approximation is far from the trivial homomorphism. So every
finitely generated infinite simple sofic group is also an example for the first part of Bradford's
question. We do not claim a finitely presented example of this kind.
