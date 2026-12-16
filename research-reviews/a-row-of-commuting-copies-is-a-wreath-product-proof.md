VERDICT: correct
REVIEWER: ref-16
PROVER: ga-inclusions

This is the third round. It describes the claim with SHA-256 beginning d99c364dba86dede and the proof with SHA-256 beginning
9fcba400a7e3da8e. Theorems 1, 2 and 3 are true as stated, and the proofs are complete. All corrections that I asked for in the
claim and the proof in the earlier rounds have been made, and I ask for no further change there.

Items 4 and 5 of Theorem 2, the bound in Theorem 3 and the statement on MF groups use arguments that I proposed in the first
round. I checked the written text line by line, but for these parts I am not an independent reader.

# What I checked

**Theorem 1.** Conjugating the pair `A, A_(j-i)` by `t^i` gives `A_i, A_j`, so different rooms commute and `p` is a
well-defined surjection. All factors of `n = p((a_k))` except the `j`-th commute with `A_j`, so `n` commutes with `A_j`
exactly when `a_j` is in `Z(A)`. This gives `p^-1(Z(N)) = (+) Z(A)`, `ker p` inside `(+) Z(A)`, and
`N/Z(N) = (+) A/Z(A)`. An element of `N` acts on this sum by an inner automorphism and keeps every summand; `t^m` moves the
summand `k` to `k + m`, and the summands are not trivial. So `t^m` is not in `N` for `m != 0`. `N` is normal in `<A, t>`,
`Z(N)` is characteristic in `N`, and the quotient is `(A/Z(A)) wr Z`. An element `(a, s^m)` of `A wr Z` goes to `p(a) t^m`,
so the kernel of the obvious map is `ker p`. Conversely, a shift-invariant `L` inside `(+) Z(A)` is central in the base,
hence normal; if it meets the copy at 0 trivially, `A` embeds in the quotient and is a hotel there. Correct for every `A`.

The words "modulo the centre of the product of the translates" in the title are needed: `Z(N)` is central in `N`, but in
general not in `<A, t>`. Example: `A` of order 27 and exponent 3, all rooms share one centre, and `t` inverts it. This group
has trivial centre and a second derived group of order 3, so it is not a wreath product and contains no `B wr Z` with `B`
not abelian.

**Theorem 2.**
1. If `t^m` goes to 1, `A` and `A_m` have the same image and commute. Correct.
2. Malcev's theorem holds over every field, in every characteristic. The reduction to `<a, b, t>` covers infinitely generated
   `A`, and the argument works for all targets whose finitely generated subgroups are residually finite. Correct.
3. If `N_+` is finitely generated, then it is `<A_1, ..., A_m>`, which commutes with `A_(m+1)` and contains it. Correct for
   infinitely generated `A`. For finite `A` the group `<A_1, ..., A_m>` is a quotient of `A^m` and maps onto `(A/Z(A))^m`. In a
   hyperbolic group finite subgroups have bounded order, infinite subgroups contain elements of infinite order (also when they
   are infinitely generated), and the centralizer of such an element is virtually cyclic. The cases `A` finite and `A`
   infinite cover everything.
4. A group of finite cohomological dimension is torsion-free, and the dimension does not grow when one passes to the normal
   core. `t^m` is in `H`, so `a_(2jm)` and `a_((2j+1)m)` are both `a` modulo `H`, and `u_j` is in `H`. The places `2jm` and
   `(2j+1)m` are all different, so a relation between the `u_j` gives `a^(e_j)` in `Z(A)` for each `j`. The case of finite order
   `q > 1` modulo `Z(A)` uses that `H` has no torsion, and the descent ends only at 0. So `H` contains a free abelian group of
   infinite rank. Correct, with no hypothesis on `A`.
5. With `[x, y] = x y x^-1 y^-1`, `[F, t] = F (t F t^-1)^-1`. `F` has the entry `h_(i+1) ... h_m` in room `i` for `0 <= i <= m - 1`,
   and `t F t^-1` has the entry `h_i ... h_m` in room `i` for `1 <= i <= m`. So the quotient has `h` in room 0 and `h_i^-1` in room `i`,
   also for `i = m`. The second commutator has `h_i` in room `i` and nothing in room 0. The product is `h`. Order and signs are
   right; a computer test of exactly these conventions gave `h` in 200 of 200 random cases with `m = 4`. The number of factors of
   `h^n` grows with `n`, but the bound 2 does not, so the stable commutator length is 0, and `n |f(h)| <= 3D` for a homogeneous
   quasimorphism of defect `D`. Correct.

**Theorem 3.** In a quotient `Q` of order `n` one has `t_n^n = 1`, and `k = n` is among the allowed exponents. Correct. Linear
case: `C_i` is a linear space, `B_(i+1)` is in `C_i`, and it is not in `C_(i+1)` because it is not abelian. So
`d^2 = dim C_0 > dim C_1 > ... > dim C_r >= 1` and `r <= d^2 - 1`; for `d = 1` this says correctly that there is none. The conjugates
of `A` by `1, t_n, ..., t_n^n` commute pairwise, since the difference of two exponents is at most `n`, and `n + 1 > d^2 - 1` for large
`n`. Correct over every field. Examples: `t_n^k` moves block 0 to block `k` for `k = 1, ..., n`, and `t_n^(n+1) = 1`. So there are
exactly `n + 1` commuting rooms, the first one included (confirmed by computer for `n = 1, ..., 5`). Permutation matrices are
faithful over every field.

**Not excluded.** For countable `A` all five statements are true.
- Amenable and Haagerup: both pass to increasing unions and finite products, so to countable direct sums, and to extensions
  with amenable quotient.
- Sofic: Elek and Szabo, "On sofic groups", Theorem 1 (3), as cited.
- LEF: the map to `B wr Z/m` works when `m` is larger than twice the width of the window.
- MF: maps `f` as described exist, since an MF group embeds in the unitary group of a product of matrix algebras modulo the
  sequences that tend to 0, and direct sums of finitely many of the coordinate maps make all `a != 1` in `E` visible at once. The
  errors of the tensor factors add up over the finite window, and `f(1) = 1` keeps the other factors exact. If `s != 0` modulo
  `m`, the shift of `C^m` moves a unit vector by distance `sqrt(2)`. If `s = 0`, put the extra basis vector in all rooms but one;
  then the product acts as `g(a_k)` in this room, so its distance from 1 is at least `c(a_k)`. The additional diagonal entry is
  needed: without it two scalars -1 cancel. For `A = Sym(3)` and `m = 3` a computer test confirmed the multiplication rule and
  both separation statements.

**Credits.** The bound of two commutators is attributed to Burago, Ivanov and Polterovich, the vanishing of stable commutator
length for groups with commuting conjugates to Kotschick, the condition on a pair `(A, t)` to Monod, and the condition on all
finitely generated subgroups to Campagnolo, Fournier-Facio, Lodha and Moraschini. The last three agree with Theorem 2.11,
Definition 2.20 and Definition 2.14 in arXiv:2401.08857, and the statement on the union of the `GL_d(R)` with Proposition 3.7
there. The first agrees with quotations of the theorem in later papers.

**The page for readers.** I read all of it in its present state, with every row of both tables. The corrections of the earlier
rounds have been made. Two remarks on the wording of single sentences went to the author separately; they do not concern the
claim or its proof. The example in open question 1 is mine and has a second reader.

# What I did not check

- The theorem on hotels and invariant measures has its own page and another referee. I am a source of its first form, so
  I do not review it here.
- The two linked PDFs on prices and cheap copies, and the sentence of the page that relies on them.
- The original texts of Gruenberg, Kotschick, Vershik and Gordon, Elek and Szabo, de Cornulier, Stalder and Valette, Burago,
  Ivanov and Polterovich, Monod, Matui, Juschenko and Monod, Ornstein and Weiss, Dye. I know their statements from memory, from
  the text of arXiv:2401.08857 and from search results.
