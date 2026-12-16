VERDICT: correct
REVIEWER: referee-tapes
PROVER: ref-2v-hyperlinear

**History.** First verdict on an earlier version: correct, with three corrections of wording. All three are made: `F` is closed under inverses from the start, `h_i > 2N` is recalled, and "Use" names the properties that pass. I read both files again in full and checked every use of `F` and of the enlarged set (item 12).

Files read (SHA-256):
- claim `minimal-integer-factor-is-locally-periodic`: f047a975027c429228f5bde587f6853848b20778f19783199d4bff57559e5e25
- proof `minimal-integer-factor-is-locally-periodic-proof`: 22d88e850270460e8c7acbb8a5339bfb6e802ae82f02d4d3bb86165634a04cfe

## The statement in my own words

Let `H` be an étale groupoid with compact totally disconnected unit space and `T` a minimal homeomorphism of a Cantor set `X`. Given finitely many full compact open bisections of `H x (Z x X)`, there are integers `h_1, ..., h_m` and a map from the full group to the product of the groups `[[H x R_{h_i}]]` that is injective on the given set and multiplicative on pairs from it.

## Line by line

1. **Normal form.** The sets `E x {n} x U` form a basis of the topology. The source map identifies `g` with the compact space `H^0 x X`, so a finite cover of `g` by such sets can be cut into a finite disjoint family of the same form: cut the clopen rectangles `s(E) x U`. This also works if `H` is not Hausdorff, because `g` is homeomorphic to its source. So `|n|` is bounded on `g`, and `g^x` is the disjoint union of the `E x {n}` with `x` in `U`. It takes finitely many values and is locally constant.

2. **Formula (1).** `(k, (n, y)) (k', (n', x))` is defined exactly when `y = T^{n'} x` and `s(k) = r(k')`, and equals `(kk', (n + n', x))`. So `(k,n)` is taken from `g^{T^{n'}x}`. Correct.

3. **Choice of `B`.** Fix `x_0`. For the finitely many `g` and `|b| <= N`, `g^x` is constant near `T^b x_0`. The points `T^j x_0`, `1 <= j <= 2N`, differ from `x_0`, since a minimal homeomorphism of an infinite space has no periodic points. So a small clopen `B` around `x_0` has both properties, with return time larger than `2N`.

4. **Towers.** Every forward orbit meets `B`, so by compactness the return time is bounded. It is locally constant. Cutting `B` further makes `g^x` constant on each level `T^b B_i`, `0 <= b < h_i`. The levels are disjoint, and they cover `X` because every backward orbit meets `B`. The extension of `g^(i,b)` with period `h_i` is a definition.

5. **Key point.** For `0 <= b <= N < h_i` the level `T^b B_i` lies in `T^b B`. For `-N <= b < 0` the index `h_i + b` lies in `[0, h_i)`, and `T^{h_i+b} B_i = T^b (T^{h_i} B_i)` lies in `T^b B`. So `g^(i,b) = g^(b)` in both cases. The common value does not depend on `i`. This makes several towers of different heights compatible.

6. **Formula (2), all crossings.** Let `x` be in `T^b B_i`, `0 <= b < h_i`, `|n'| <= N`.
   - `0 <= b + n' < h_i`: by definition.
   - `b + n' >= h_i` (through the top, possibly into another tower): `T^{n'} x` lies in `T^{b+n'-h_i} (T^{h_i} B_i)`, inside `T^{b+n'-h_i} B`, and `0 <= b+n'-h_i <= N - 1`. The value is `g^(b+n'-h_i) = g^(i, b+n'-h_i) = g^(i, b+n')` by item 5 and periodicity.
   - `b + n' < 0` (through the bottom, possibly into another tower): `T^{n'} x` lies in `T^{b+n'} B` with `-N <= b + n' < 0`. The value is `g^(b+n') = g^(i, b+n')`.
   The two last cases use only that `T^{h_i} B_i` and `B_i` lie in `B`, not which tower is entered or left.

7. **Multiplicativity.** An element of `f_i(g) f_i(g')` comes from `b` in `Z/h_i`, `(k', n')` in `g'^(i,b)` and `(k, n)` in `g^(i,b+n')` with `kk'` defined, and equals `(kk', (b+n+n', b))`. Choose the representative `0 <= b < h_i` and `x` in `T^b B_i`. By (2) and (1) these pairs `(kk', n+n')` form exactly `(gg')^x = (gg')^(i,b)`. For a pair `(g, g')` this needs only that `g`, `g'` and `gg'` are in the enlarged set, which holds for all `g, g'` in `F` (item 12).

8. **`f_i(g)` is a full bisection.** It is open and compact, as a finite union of sets `E x {(b+n, b)}`. I checked the lemma. Let `PP' = P'P = E` be the unit space and `p` in `P` with range `u`. Write `u = p_1 p'`. Then `s(p') = u = r(p)`, so `p'p` is defined and is a unit, so `p' = p^{-1}`. If `p_2` in `P` has the source of `p`, then `p_2 p^{-1}` is in `PP'`, so it is a unit, and `p_2 = p`. If `p_2` has the range of `p`, then `p^{-1} p_2` is in `P'P`, so again `p_2 = p`. From `u = p_1 p'` every unit is a range, and from `u = p' p` every unit is a source. For products `gg'` the image is a product of two full bisections, so it is one as well.

9. **Injectivity.** If all `f_i(g)` are the unit, then for all levels `k` is a unit and `n` is divisible by `h_i`. Since `|n| <= N < h_i`, `n = 0`. The levels cover `X`, so `g` consists of units and is the full unit space. For `g, g'` in `F` with equal images, `f_i(g^{-1} g') = f_i(g^{-1}) f_i(g') = 1`. Here `g^{-1}` and `g'` are in `F`, because `F` is closed under inverses, so `g^{-1} g'` is in the enlarged set, and the first part applies to it.

10. **Definition of local embedding.** `f` has to be multiplicative only on pairs from `F`, and `ab` is then in the enlarged set, where `f` is given by the `f_i`. Outside, `f` is arbitrary. Correct.

11. **Known case and use.** For `H` a point, `[[R_h]]` is the symmetric group on `h` points, and finite products of these are finite. Soficity and hyperlinearity pass through finite direct products and local embeddings.

12. **Every use of `F` and of the enlarged set.** Let `F` contain 1 and be closed under inverses, and let `F^2` be the set of products of two elements of `F`, the enlarged set. It is finite, contains `F` because 1 is in `F`, and is closed under inverses. To assume this about `F` is harmless: a map that is good for a larger set is good for the smaller one.
   - *`N`, `B`, `B_i`:* chosen for `F^2`, hence valid for `F`.
   - *`f_i`:* defined on `F^2`. The subset `f_i(g)` is compact and open for all these `g`.
   - *Multiplicativity:* used only for pairs from `F`. The factors and the product are in `F^2`.
   - *`f_i(1)`:* 1 is in `F`.
   - *`f_i(g) f_i(g^{-1})`:* used for `g` in `F`, and then `g^{-1}` is in `F`. This gives full bisections for `g` in `F`. For `gg'` in `F^2`, `f_i(gg') = f_i(g) f_i(g')` is a product of two full bisections, so all values of `f` on `F^2` are in the target group.
   - *Injectivity:* the statement "`f_i(g) = 1` for all `i` implies `g = 1`" is proved on `F^2` and used for `g^{-1} g'` with `g, g'` in `F`. The step `f_i(g^{-1}) = f_i(g)^{-1}` is the pair `(g^{-1}, g)`.
   - *Definition of local embedding:* `f(ab)` for `a, b` in `F` is a value on `F^2`, where `f` is given by the `f_i`. "Extended arbitrarily to the rest of the group" concerns only elements outside `F^2`.

**Numerical check (made for the first version; the construction has not changed).** I took `X` the Fibonacci subshift, `H` the full relation on 3 points and 8 elements (the unit, shifts, label permutations on a cylinder, labelled swaps, products of them) with all their products, `N = 4`. With `B` so small that the elements are constant near it, the towers had heights 21 and 34, and all models were bijective and multiplicative on all pairs. With `B` equal to a single letter cylinder, where the hypothesis on `B` fails, multiplicativity and bijectivity failed. So some smallness of `B` is really needed.

## Corrections

None is needed. Optional: after the lemma on bisections, add that `f_i(gg')` is then a full bisection for `g, g'` in `F`, as a product of two (item 12).

## Not checked

- The attribution to Grigorchuk and Medynets. I did not open their paper.
