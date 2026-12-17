# gem-tugboat-3: no whole number lies strictly between 0 and 1 (the determinant)

1. **In one sentence.** Shuffles are tables of whole numbers, so every volume made from them is a whole number, and a group in which some volume is
   one half cannot be made of shuffles.

2. **Picture.** A box with whole-number corners. Its volume is 0 or at least 1, however large the dimension.

3. **The group.** Any G with x in Z[G] whose determinant in the von Neumann algebra of G (Fuglede and Kadison) is strictly between 0 and 1.

4. **No errors.** The product of the non-zero eigenvalues of A*A, for A an integer matrix, is a non-zero coefficient of its characteristic
   polynomial, so a whole number, so at least 1.

5. **Errors.** log is bounded above on the bounded spectrum, so the average of log can only jump the good way in the limit:
   0 <= limsup (1/d) log det'(A_d* A_d) <= log det(x*x). Few wrong rows do not matter, the matrix stays integral.

6. **Walls.** Read only after writing this card.

7. **What is missing.** (a) The group: that determinants are at least 1 is known for sofic groups and open for the others. (b) Unitary matrices
   have no whole numbers in them, so hyperlinear and MF are out of reach.

8. **Length.** One page after the group. What survives errors on average, as a rule: trace yes, normalized rank yes, distribution of eigenvalues
   yes, determinant only in one direction and only for whole numbers, sign and single eigenvalues no, equality of two dimensions only when the
   errors are uniform (see gem-tugboat-1: drift).
