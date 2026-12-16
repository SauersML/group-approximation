---
rg: 2
id: twisted-surface-relator-newton-step-proof
kind: route
title: The proof of the untwisted Newton step, with the fixed unitary absorbed in the last suffix of the word
target: twisted-surface-relator-newton-step
requires: []
---
This is the proof of `surface-relator-newton-step`, written out again with the fixed factor Om. C denotes constants depending only on g; they may change from line to line, and the constant of the claim is chosen last, larger than all of them. For tuples, ||u|| and ||u||_2 mean the maximum over the components.

**1. Derivative of the word.** W(T) = w_g(T) Om is a word in the T_j followed by the fixed letter Om, which is not varied. Let u = (u_1,...,u_2g) be self-adjoint matrices and T e^{iu} := (T_j e^{i u_j})_j. If X is one of the generators and W = P X S is the decomposition of the word at the occurrence of X, then P X e^{iu} S = W e^{i S^-1 u S}. If W = P' X^-1 S' is the decomposition at the occurrence of X^-1, then P' e^{-iu} X^-1 S' = W e^{-i s' u s'^-1} with s' = (X^-1 S')^-1. Put s_X = S^-1 and s'_X = (X^-1 S')^-1. These are unitaries. Define

D(u) = sum_X ( s_X u_X s_X^-1 - s'_X u_X s'_X^-1 ).

Expanding all exponentials, for ||u|| := max ||u_X|| <= 1,

(1.1) W(T e^{iu}) = W (1 + i D(u)) + E, with ||E|| <= C ||u||^2 and ||E||_2 <= C ||u|| ||u||_2,

because every term of E contains at least two factors u.

**2. The adjoint and the Laplacian.** For the inner product tr(y*x), D* w = ( s_X^-1 w s_X - s'_X^-1 w s'_X )_X. With h_X = s_X s'_X^-1 this gives

(2.1) L w := D D* w = sum_X ( 2 w - h_X w h_X^-1 - h_X^-1 w h_X ), and <L w, w> = ||D* w||_2^2 = sum_X ||[h_X,w]||_2^2.

So e^{-tL} = e^{-4gt} exp( t sum_X (Ad h_X + Ad h_X^-1) ) is an average of maps Ad(unitary). Hence ||e^{-tL} w|| <= ||w|| and ||e^{-tL}w||_2 <= ||w||_2 for t >= 0, and e^{-tL} preserves tr and self-adjointness.

**3. Gap of L.** For X = A_i write S = [A_{i+1},B_{i+1}]...[A_g,B_g] Om, A = A_i, B = B_i. The word ends in A B A^-1 B^-1 S. Thus

- s_A = S^-1 B A B^-1, s'_A = S^-1 B A, h_A = S^-1 (BA) B^-1 (BA)^-1 S;
- s_B = S^-1 B A, s'_B = S^-1 B, h_B = S^-1 B A B^-1 S.

Conjugated by S, h_B is BAB^-1 and h_A is B A B^-1 A^-1 B^-1, so h_B^-1 h_A = S^-1 A^-1 B^-1 S. Therefore S^-1 (BA) S = (h_B^-1 h_A)^-1, then S^-1 B S = h_B^-1 S^-1 (BA) S, then S^-1 A S. Let T~_j = Om^-1 T_j Om. For i = g one has S = Om, so Om^-1 A_g Om and Om^-1 B_g Om are words of bounded length in the h's. Going down in i, S = S_1 Om with S_1 = [A_{i+1},B_{i+1}]...[A_g,B_g], and Om^-1 S_1 Om is a word of bounded length in the h's. As S^-1 A S = (Om^-1 S_1 Om)^-1 (Om^-1 A Om) (Om^-1 S_1 Om), also Om^-1 A_i Om, and in the same way Om^-1 B_i Om, are such words. By the Leibniz rule max_j ||[T~_j,w]||_2 <= C max_X ||[h_X,w]||_2. As ||[T~_j,w]||_2 = ||[T_j, Om w Om^-1]||_2, the tuple T~ has the same gap as T. So if T has gap k then

(3.1) <L w, w> >= (k^2/C) ||w||_2^2 whenever tr w = 0.

**4. One step.** Let T have gap k/2 (so (3.1) holds with a larger C), ||W-1|| <= 4h, Tr arg W = 0, and w = arg W, so tr w = 0, ||w|| <= 5h, and ||w||_2 <= 2||W-1||_2. Put t_0 = C_1 k^-2 log(1/h), y_t = e^{-tL} w and

u = - D* int_0^{t_0} y_t dt.

Then D(u) = - int_0^{t_0} L y_t dt = -(w - y_{t_0}). With (3.1), if C_1 is large enough, ||y_t||_2 <= e^{-k^2 t/C} ||w||_2, hence ||y_{t_0}||_2 <= h ||w||_2, and

(4.1) ||u|| <= 2 t_0 ||w|| <= C k^-2 h log(1/h), and ||u||_2 <= C int ||y_t||_2 dt <= C k^-2 ||w||_2.

Since W = 1 + i w + O(w^2), (1.1) gives

W(T e^{iu}) - 1 = i w - i (w - y_{t_0}) + (terms bounded by products w^2, w D(u), E) = i y_{t_0} + F,

||F||_2 <= C (||w|| + ||u||)(||w||_2 + ||u||_2), and ||F|| <= C (||w|| + ||u||)^2.

Consequently, by the hypothesis on h,

(4.2) ||W(Te^{iu})-1||_2 <= (h + C k^-4 h log(1/h)) ||w||_2 <= (1/2) h^(1/2) ||W(T)-1||_2,

(4.3) ||W(Te^{iu})-1|| <= ||arg W(T)|| + C k^-4 h^2 log(1/h)^2.

Along the path s -> W(T e^{isu}), 0 <= s <= 1, the word stays within C k^-2 h log(1/h) < 1/2 of 1, and its determinant is det Om = 1 because w_g is a product of commutators. So Tr arg of it is a continuous function with values in 2 pi Z, and stays 0.

**5. J steps.** Start with T of gap k and apply step 4 J times. By (4.3), with ||arg W|| <= ||W-1|| + ||W-1||^2, the operator norm of W-1 grows in each step by at most C k^-4 h^2 log(1/h)^2 + 16 h^2 <= h/J, so it stays at most 2h <= 4h, using the hypothesis on h. The total operator-norm change of T is at most J C k^-2 h log(1/h) <= h^(1/2), and this is at most k/C for any prescribed C, so the gap stays at least k/2 in every step (a change of each T_j by at most r in operator norm changes ( sum_j ||[T_j,x]||_2^2 )^(1/2) by at most C r ||x||_2). By (4.2) the final Hilbert-Schmidt error is at most h^(J/2) 2^-J ||W(T)-1||_2 <= h^(J/2). QED
