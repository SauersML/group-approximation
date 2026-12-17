# Stir the tea: one list comes back unchanged, and yet it comes back more finely cut (gem-puddle; replaces minimax AND all quietness numbers)
1. IDEA. Stir a cup of tea: some point is where it was before. The hotel stirs lists of matrices, and whatever it returns is cut more finely.
   So the list that comes back unchanged is finer than itself. (Brouwer in place of the minimax theorem.)
2. WHAT CHANGES in PAPER.tex. Sections 1-4 up to "Copies are free" stay. Out: "The numbers" (lambda, C, 10^-5), the word "quiet", the second
   player, the lemma "An unbeaten list". The lemma "best of six" and the list V+ stay as they are.
3. THE CUP. Fix a term of the model, size d. Q = all labelled lists that are full, symmetric and honest, no condition on E. Through their forms
   Q_j(r) = sum over label j of |<u,r>|^2 this is a compact convex set in a space of finite dimension, and it contains the matrix 1 with label 0.
4. THE SPOON. T(X) := V+, built from X exactly as in the last section. For EVERY X in Q, quiet or not, V+ is in Q: Y_i is bounded and
   honest, the projections P make H_i honest, V is bounded, and y fills it up. The forms of V+ are continuous in those of X: products are
   polynomial in the forms, Lambda_i is linear, y = sqrt(1-(1-eta)D) with 1-(1-eta)D >= eta. By Brouwer there is X with T(X) = X (same forms).
5. X IS QUIET FOR FREE. The two estimates of the paper hold for every X in Q, since their o(1) is uniform on bounded lists:
     E(V)^2 <= (36K/n) E(X)^2 + o(1),    E(V+)^2 <= (1 + 2^7) E(V)^2.
   E depends only on the forms, so E(X) = E(V+), and with n >= 10^4 K:  E(X)^2 <= (1/2) E(X)^2 + o(1).  Hence E(X) = o(1).
   So each Lambda_i and each check moves X by o(1). What is left of the errors: leaving out one of n rooms, 6 sqrt(2/n), and eta = 2^-7.
6. FINER THAN ITSELF. Draw u, v from X with probability |(sigma u) v|^2. Swapping u and v changes nothing, so u has the higher label exactly
   as often as v: Phi(X,X) = 0. But X = V+, and as in the paper Phi(X,V+) > 1/5 - 1/25 > 0. Contradiction. END.
   WALLS. 1: finite size is used once, Brouwer in the finite-dimensional cup (and the top label L). 5: bad corners are handled by the "best of six"
   lemma, unchanged. 6, 7: nothing is repeated, T is used once. 8: labels are compared, never added up. 9: works for matrices.
7. MISSING. Nothing that I can see, but only its author has checked it. Not shorter: hotel, copies are free, best of six. Rank and weakly sofic: no.
   Tried and failed: three factors and 8 patterns, u = v1 v2* v3 x_I. That list is not closed under *, and then one matrix y cannot fill it up.
   Tried and failed: no fixed point, only repeat T. Nobody is unbeaten along the way, since A beats B beats C beats A is possible.
8. LENGTH. Saves about half a page to a page of the nine, and most of the constants. The story gets one picture: the cup.
