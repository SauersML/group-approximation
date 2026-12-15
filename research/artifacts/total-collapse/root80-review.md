# Permutation power of the shift image

**Yes.** In the setting of `mono80-review.md`, absorb the fixed inner conjugacy and suppose U is the shift image and V=U^p a permutation, p≥1. Put ε=ind(U)=±1 by the primitive index proof there. Every nonzero (i,j) entry of U^k satisfies |i−j−εk|≤K uniformly in orbit and k∈ℤ. Undoing fixed conjugacy adds at most the sum of the propagation bounds of the conjugator and its inverse.

V−1 has no nonzero right annihilator: in the source, a finitely supported column fixed by shift by p is zero. A finite cycle on any orbit gives a nonzero finitely supported fixed column (its indicator), persisting at those coordinates on a nonempty clopen neighborhood of the base point. Prescribe that origin column there and zero elsewhere; covariance gives a nonzero element annihilated by V−1. Thus there are no finite cycles.

Apply the crossing recurrence and valley/peak arguments of `mono80-review.md` unchanged: all paths are through paths and orientation is clopen with uniform backtracking bound C. Write π for V on an orbit, r for propagation of U. Since U commutes with V, U_{ij}≠0 implies |π^n(i)−π^n(j)|≤r for every integer n. Thus the orientation projection commutes with **U**, whose centralizer has no nontrivial idempotent. Orientation is constant. Signed crossing index εp gives exactly p paths of sign ε. Invert U and V if needed to have ε=1, taking r for the resulting U.

**Uniform synchronization without Baire.** Join paths when some U entry couples them in either direction. Each component of size d spans a free rank-d module over F₂[t,t⁻¹], t acting by V (one basis vertex per path). U preserves it and acts by a Laurent matrix A since columns are finite and U commutes with V. Then (det A)^p=t^d, so p divides d by valuation at zero, even in characteristic dividing p. Hence the graph is connected. Root a spanning tree at the path of any j, with representative j. Along each tree edge shift both witnesses by the same π power to make the parent witness its chosen representative; take the child witness as its representative. Every tree edge now has length ≤r at every synchronized time. Thus the layers F_n of all p representatives advanced by π^n partition ℤ and lie within D=(p−1)r of x_n=π^n(j). No continuous choice of tree is required.

Let P_n be the union of layers of times <n and L_a the integers <a. By backtracking on the root path, F_m lies at or below x_n+C+D for m<n, and at or above x_n−C−D for m≥n. Thus P_n differs from L_{x_n} only within radius C+D of x_n. For sets with finite symmetric difference write Δ(A,B)=|A∖B|−|B∖A|. Additivity gives

    pn = Δ(P_n,P_0) = Δ(P_n,L_{x_n}) + x_n−j − Δ(P_0,L_j).

Hence |π^n(j)−j−pn|≤2(2(C+D)+1) for all n,j. For k=pn+s with 0≤s<p use U^k=V^n U^s, adding at most (p−1)(r+1) to this bound. Reversing the inversion restores ε.

This proves bounded spread under the permutation-power hypothesis, not that every unit or shift image has such a power. It does not by itself produce continuous path labeling or permutation conjugacy for U.
