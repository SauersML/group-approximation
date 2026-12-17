# gem-needle-4: The odd ring (FAILED as something new: main has it, with a better constant). A picture for wall 11
1. **Idea.** Walk round an odd ring in steps of two: nearly nobody sees a change of colour. In steps of one: nearly everybody does.
2. **Picture.** m chairs in a ring, m odd, coloured black, white, black, white, ..., so exactly one pair of neighbours has the same colour.
3. **Group.** The test group of wall 11: g u^2 g^-1 = u, [x, u^2] = 1. Take u e_i = e_(i+1), x e_i = (-1)^i e_i for 0 <= i < m, and g e_i = e_(i/2), where i/2 is
   taken modulo m.
4. **What it shows.** g u^2 g^-1 = u exactly. x u^2 - u^2 x has rank 2. But xu + ux has rank 1: x and u ANTIcommute, up to one chair. The seed holds with an error 2/m
   and its conclusion fails as badly as possible, in rank (characteristic not 2) and in the average norm.
5. **Answer to question 2 of ONE-RULER.** If rank(kx - xk) <= e n for finitely many k, is x near, in rank, to something that commutes exactly? NO, already for the one
   move k = u^2: its commutant is the commutant of u, and every C in it has rank(x - C) >= (m-1)/4.
   *Proof.* In the order of the walk by u^2 the black chairs come first, then the white ones. Let h = (m-1)/2. C looks the same on the first h black chairs and
   on the h white chairs, call this block B. Then B - 1 and B + 1 both have rank at most rank(x - C), and their difference is 2, of rank h.
6. **Why it failed.** `gem-almost-commuting-is-not-near-commuting` on main says this already, for every field and with (n-1)/2 in place of (m-1)/4. ZOO animal 2, the clock,
   is a relative of it. I keep only the picture.
7. **Missing.** Nothing; it is a warning, not a road. A proof must say why V has no such ring.
