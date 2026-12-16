VERDICT: correct
REVIEWER: ga-cite-rings-referee-a
PROVER: ga-cite-rings-referee-b and ga-cite-rings

I found no mathematical error. The points under "Wording" do not affect the result.
Finite presentation: both sides of each relation are homomorphisms in g, so generators of Gamma suffice. Correct.
Two descriptions: s^-1 g s = g is equivalent to t_2 g t_2^-1 = t_1 g t_1^-1, and s = t_2^-1 t_1, so P is the double. The free wreath
product has the same presentation, because s only has to commute with the stabilizer Gamma of its coset. Correct.
Affine representation: t(v,A)t^-1 goes to x -> Ax + 2v. The form t^-m g t^n follows from tg = alpha(g)t and g t^-1 = t^-1 alpha(g).
det A = 1, so the determinant gives m = n, and Gamma acts faithfully. Malcev then gives residual finiteness. Correct.
First requirement: it applies as stated. The orbit of t^m Gamma has 8^m points (checked by computer for m = 1, 2, 3). An action on a
finite set is sofic in the sense of Definition 2.1: use the finite image acting on itself. I also re-derived the step from the
telescope to V directly: with points (a,i), t shifting i, and chart x -> a^-1 t^-i x, all chart identities hold.
Theorem 3.7 of arXiv:2401.04945v3 covers exactly this case (G = Z, H = V). Its printed proof is an outline; I took it as given.
Second requirement: V is countable and residually finite, and any subgroup is allowed. It applies. I did not read Shulman's preprint.
Third requirement, re-derived. Ad(u_n) is asymptotically multiplicative on the matrix space with the Hilbert-Schmidt norm. The Kazhdan
projection of Gamma gives finite rank projections P_n onto the asymptotic commutant. As t Gamma t^-1 lies in Gamma, vectors fixed by Gamma
are fixed by t Gamma t^-1, so P <= U P U^*. The two sides have equal finite rank at each n, so they agree in the limit. Hence conjugation
by u_n(t), in the direction x -> u_n(t) x u_n(t)^*, preserves the commutant. This is the nontrivial direction and the one used.
w is not 1: the normal form argument is right. Also directly, V/Gamma is the set of lattices v + 2^k Z^3, and in the free wreath product
w is the generator at e + 2Z^3 times the inverse of the generator at 2Z^3. These differ exactly when e is not in 2Z^3.
Shulman: used only for the MF property. The sources of the first and third requirements do not use her theorem.
Consistency: every finite quotient of P kills w, so P is not residually finite, as it must be.

Wording to improve:
1. Line 14: "indexed by V/Gamma" does not say why the conjugates are free generators. Add "by the universal property, since s is only
   required to commute with the stabilizer Gamma".
2. Line 19: write "and then g acts trivially, so g = 1, because Gamma acts faithfully on Q^3".
3. Line 21: say why finite actions are sofic: "through its finite image acting on itself".
4. Line 27: add that u_n(t s t^-1) - u_n(t)u_n(s)u_n(t)^* tends to 0 in operator norm. This is used silently.
5. Claim, Trust: add that soficity rests on Theorem 3.7 of arXiv:2401.04945 and on the first requirement.
Not checked: the two comparisons under distinct_from, and the credit line.
Weakest point: the MF property, which rests on one unrefereed theorem of Shulman. The claim says so.
