# Disjoint-root annihilation characterizes the standard and dual sum

**Pass.** Let R and B be associative unital 𝔽₂-algebras, n≥4 (in particular n≥6), and ρ:E_n(R)→B× a group homomorphism. Write x_ij(a)=I+e_ij(a), where e_ij(a) has a in position ij only, and A_ij(a)=ρ(x_ij(a))−1 for i≠j. Suppose

    A_ij(a) A_kl(b)=0   for i,j,k,l pairwise distinct and a,b arbitrary.   (D)

Then there are unique binary-linear maps F,G:M_n(R)→B, F multiplicative and G antimultiplicative, whose ranges annihilate each other in both orders, such that for all g∈E_n(R)

    ρ(g)=1−F(I)−G(I)+F(g)+G(g⁻¹).

Neither map has to preserve the ambient unit. Conversely this formula always gives a homomorphism satisfying (D). Here G amounts to an algebra homomorphism M_n(Rᵒᵖ)→B applied to the inverse transpose with entries in the opposite ring. This is an internal decomposition by three orthogonal idempotents, not a claim of conjugacy to coordinate blocks over an arbitrary coefficient ring.

## 1. Differentiate by conjugation, without assuming linearity

If h centralizes x_kl(b) and conjugates x_ij(a) to x_ij(a) x_uv(c), conjugate a vanishing product A_ij(a)A_kl(b) by ρ(h) and subtract the original. The result is

    ρ(x_ij(a)) A_uv(c) A_kl(b)=0.

Cancel the invertible left factor. For four distinct indices take h=x_ki(1) to get A_kj(a)A_kl(b)=0; take h=x_jl(1) to get A_il(a)A_kl(b)=0. Both claims follow directly from matrix multiplication in characteristic two. Thus distinct roots sharing a row or sharing a column annihilate. From the first vanishing product take h=x_jl(1), which centralizes x_kl(b) and appends x_kl(a) to x_kj(a); this gives A_kl(a)A_kl(b)=0 as well. Hence

    A_ij(a) A_kl(b)=0   whenever j≠k and i≠l.                    (1)

The root addition law now gives additivity of A_ij (hence binary linearity). For distinct i,j,k use x_ij(a)x_jk(b)=x_jk(b)x_ij(a)x_ik(ab). By (1) the final increment is killed by each preceding increment, giving

    A_ij(a) A_jk(b)+A_jk(b) A_ij(a)=A_ik(ab).                    (2)

## 2. Split every off-diagonal root into two orientations

For distinct i,j,k and a fourth index t, expand A_jk(b) through t using (2), and then combine the first two terms of the surviving chain by (2):

    A_ij(a) A_jk(b)=A_ij(a) A_jt(b) A_tk(1)=A_it(ab) A_tk(1).

The dropped terms have A_ij(a) and A_tk(1) adjacent, so vanish by (D). This proves both independence from the intermediate index (set b=1, compare any two intermediates) and dependence only on ab. Define F_ik(c)=A_ij(c)A_jk(1) and G_ik(c)=A_ik(c)−F_ik(c). Then

    F_ik(ab)=A_ij(a) A_jk(b),    G_ik(ab)=A_jk(b) A_ij(a).

All are linear. The same proof in Bᵒᵖ exchanges F and G: the identities (1),(2) are symmetric under reversal, without changing coefficient order in R. No assumption that ρ itself is a homomorphism into the opposite group is needed.

For off-diagonal indices, F_ij(a) A_kl(b)=0 if j≠k: expand F_ij through p outside {i,j,l}, so A_pj(1) A_kl(b)=0 by (1). Likewise A_kl(b) F_ij(a)=0 if l≠i by taking p outside {i,j,k}. These choices need only n≥4. Thus F_ij(a) G_kl(b)=0 by expanding G_kl(b)=A_pl(1) A_kp(b) with p outside {k,l,j}; for G_kl(b) F_ij(a) choose p outside {k,l,i}. Consequently

    F_ij(a) F_kl(b)=0 if j≠k,
    F_ij(a) F_jk(b)=F_ik(ab) for three distinct indices.

Indeed replace the second F by A in the first identity. By the same identity in Bᵒᵖ, G_ij(a) G_jk(b)=0 when i≠k. Thus expanding A_ij(a) A_jk(b) gives only the F F term for distinct i,j,k. The reversed identities for G follow in Bᵒᵖ.

## 3. Close the diagonal, including opposite roots

Put F_ii(c)=F_ij(c)F_ji(1) for j≠i. With t distinct from i,j,

    F_ij(a) F_ji(b)=F_ij(a) F_jt(b) F_ti(1)=F_it(ab) F_ti(1).

Again b=1 proves independence and the general case gives the diagonal product. For F_ii(a)F_kl(b) with k≠l choose j outside {i,k,l} and expand the diagonal: if i≠k the adjacent factors vanish, otherwise the two successive distinct-index products give F_il(ab). Similarly F_kl(a)F_ii(b) is zero unless l=i, when expanding through that same spare j gives F_ki(ab). Expand the second diagonal to obtain the diagonal-diagonal law from these. Hence summation over all positions defines a multiplicative linear F on M_n(R). Reversal gives the antimultiplicative G. Orthogonality extends since each diagonal is a product of off-diagonal terms of its own kind.

The formula in the statement is multiplicative by orthogonality and has value 1 at I. It agrees with ρ on elementary generators since x_ij(a)⁻¹=x_ij(a), so it agrees everywhere. Conversely the formula implies (D) by matrix multiplication. Uniqueness follows since multiplying increments on a chain through a third index recovers F_ik(a), reversing recovers G_ik(a), and diagonal values are products. In particular the idempotents F(I), G(I), 1−F(I)−G(I) commute with the group image and belong to its unital binary algebra; they need not be central in B.

## Audit, limitations, next steps

* A square-zero increment by itself does not justify root additivity for two different coefficients. Also (2) alone does not separate the two orders. The conjugation cancellation and disjoint four-index chain are the respective remedies. No division by two or diagonalization of involutions occurs.
* Unital R matters for the unit transvections and coefficient factorizations. Without a unit take R two-dimensional with zero multiplication and E defined in its unitization. The elementary group is additive; let one root coordinate act by the regular representation of its additive group over 𝔽₂ and all others trivially. Then (D) holds but the two basis increments on that root have nonzero product, impossible for an orthogonal sum of maps from a square-zero matrix algebra. Rank three is not covered: (D) is vacuous there and the tensor square of the natural representation over 𝔽₂ violates shared-row vanishing (apply the increments for 12 and 13 to the tensor of basis vectors 2 and 3).
* For simple R each nonzero orientation is faithful by matrix simplicity. Neither one alone is forced: direct sums can realize both. A general algebra B gives no change of basis making the corners free. In the setting of `transfer74.md` and `general74-review.md`, this argument is conditional on (D) for the given ρ, not merely existence of some embedded source algebra. The separate next step is to derive (D) from activity restrictions, or reduce to a suitable amplified source where that condition holds. No bound on activity is used here.
