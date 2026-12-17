One reader who did not write it has read the first version line by line: correct, with five omissions and one inaccurate sentence. The repairs are in this
text; the repaired passages, marked [r], have not been read again. Facts marked (H) are from S. Henry, arXiv:1807.02627. No claim of novelty.

# The general Simpson conjecture for spaces holds exactly when colimits in Henry's homotopy theory are universal

**Notation.** `P+` is the category of polygraphs without units (Henry: positive polygraphs), `M` the homotopy theory of his weak model structure on
it, equivalently of non-unital strict infinity-categories (H, 6.1.6, 6.1.7, 6.2.5). `*` is the polygraph with one 0-cell, `S` the homotopy theory of
spaces, `O : S -> M` the colimit-preserving functor with `O(pt) = *`, and `G = Map_M(*, -) : M -> S` its right adjoint. The derived functor of
Street's orientals preserves colimits and sends the point to `*`, so it is `O` [r]; the conjecture (H, 6.4.1) says that `O` is an equivalence.
*Colimits are universal* means: for each map `C -> D` in `M`, pullback `M/D -> M/C` preserves colimits.

**Theorem.** `O` is an equivalence if and only if colimits in `M` are universal.

"Only if" is clear, since colimits of spaces are universal. For "if" we use four facts.

- **(a)** `*` generates `M` under colimits. Each polygraph is built in strict categories by pushouts along the cofibrations `bd D_n -> D_n`, the
  inclusion `D_{n-1} -> D_n` is anodyne (H, 6.1.1), so `D_n = *` in `M` and `bd D_n = O(S^{n-1})`. Moreover `*` is compact, because horns are finite. So `M` is
  compactly generated, in particular presentable [r]. It follows that `G` is conservative, and that `C` is `n`-truncated exactly when `G(C)` is [r].
- **(b)** `*` is the terminal object `1` of `M`. The terminal polygraph is fibrant. That it is contractible is shown with the cone in the proof of
  H, 6.3.8, for regular polygraphs. The same proof works for `P+` [r]: by H, 5.4.6 the new cell `Tx` of the cone has source and target with non-zero
  part in the top dimension when `x` is positive, so the cone stays in `P+`; and `x` occurs once in the target of `Tx` and not in its source, so H, 6.1.3 applies.
- **(c)** `G(empty) = empty`, and `G` preserves coproducts, because plexes and horns are non-empty and connected.
- **(d)** Let `C` be a fibrant polygraph and let `C'` arise from `C` by attaching copies of `D_k` along `bd D_k` with `k >= n+2`. Then `C'` has a fibrant
  replacement with the same `pi_j` for `j <= n`. Proof [r]: `C'` has the same arrows as `C` in dimensions below `k`. Add fillers only for horns that have none. A
  horn of a cell of dimension at most `k` has only cells of dimension at most `k-1`, so it lies in `C` and has a filler. So only cells of dimension at least
  `k` are ever added, and `pi_j` sees only arrows of dimension at most `j+1 <= k-1`.

**Step 1. If colimits are universal, then `e : O G(C) -> C` is an equivalence for each truncated `C`.** Induction on `n`, for `n`-truncated `C`.
If `C` is a subobject of `1`, then `G(C)` is empty or a point, and by conservativity and (c) `C` is empty or `1`. Now let `C` be `n`-truncated,
`n >= 0`, and `x : 1 -> C`. Write `P(c,x) = 1 x_C 1` for the object of paths from `c` to `x`; it is `(n-1)`-truncated. Since
`O G(C) = colim_{c in G(C)} 1`, universality gives

    1 x_C O G(C)  =  colim_c P(c,x)  =  colim_c O G P(c,x)  =  O( colim_c Path_{G(C)}(c,x) )  =  O(pt)  =  1.

The second equality is the induction hypothesis, the third holds because `O` preserves colimits and `G` preserves pullbacks. So each fibre of
`G(e)` is `G(1)`, a point. Hence `G(e)` is an equivalence, and so is `e`.

Consequence: on truncated objects `G` is fully faithful, as `Map(C,D) = Map(O G C, D) = Map(G C, G D)`.

**Step 2. Each truncated space `Y` is `G(C)` for a truncated `C`.** By (c) let `Y` be connected, with group `Q = pi_1`. Strict infinity-groupoids
with their units forgotten are fibrant: undo whiskerings by strict inverses and fill with an identity. The left adjoint `F` of "forget the units"
preserves colimits and sends `*` to the point, so `F O` is the fundamental crossed complex, and `G` of a strict infinity-groupoid is its classifying
space in the sense of R. Brown and P. Higgins, with the known homotopy groups and action of `pi_1` [r]. So `BQ` and, for a `Q`-module `A` and `n >= 2`, the
space `K(A,n+1)//Q` with its projection to `BQ` and its zero section are values of `G` on truncated objects. If `Y` is `n`-truncated with `pi_n = A`, then `Y` is
the pullback of `Y_{n-1} -> K(A,n+1)//Q <- BQ`. By induction all three are values of `G` on truncated objects, by Step 1 the maps are too, and `G`
preserves pullbacks.

So for truncated `Y = G(C)` we get `O(Y) = C` and `G O(Y) = Y`.

**Step 3. `Y -> G O(Y)` is an equivalence for all `Y`.** The truncation `Y_n` arises from `Y` by attaching cells of dimension at least `n+2`, in countably many
stages. Start from a fibrant polygraph for `O(Y)`, apply (d) at each stage, and take the union; horns and the `D_j` are finite, so the union is
fibrant with the same `pi_j` for `j <= n` [r]. So `G O(Y) -> G O(Y_n) = Y_n` is an isomorphism on `pi_j` for `j <= n`. So is `Y -> Y_n`. Hence `Y -> G O(Y)` is an
isomorphism on `pi_j` for `j <= n`, for each `n`.

By Step 3 `O` is fully faithful, and by (a) it is essentially surjective. QED

**What is really used.** Only this case of universality: for truncated `C` and a point `x` of `C`, pullback along `x` commutes with the colimit
`O G(C) = colim 1`. In topology this is M. Mather's second cube theorem for the path fibration.

**Boundary test: strict units** (example found by the reader). There (a) to (d) hold and the conjecture is false, so universality must fail. It fails
visibly. Let `C` be free on one 2-cell with trivial boundary. With strict units `C = O(S^2) = K(Z,2)`, glued as `* <- O(S^1) -> *`. Pulled back
along a point the pieces are `O(S^1) <- O(S^1 x S^1) -> O(S^1)`, and they glue to `O(S^3)`, which has `pi_3 = Z`. The pullback of `C` itself is a point.
