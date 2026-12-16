VERDICT: correct
REVIEWER: ga-cite-exist-ref-24
PROVER: ga-cite-exist

**What was checked.** Every step of the present text by hand, against both items of the target and against the older route. The claim on commutants was taken as given.

* *The group.* The target takes `G` from Theorem E, with `q` a prime power and `r, d >= 3`. This is the range of the required claim on commutants. Residual finiteness and property (T) are in Theorem E, and property (T) gives finite generation.
* *The coset wreath product.* With `(h·f)(x) = f(h^(-1)x)` one gets `h·c_(gΓ) = c_(hgΓ)`. Different cosets are disjoint, so the functions generate a direct sum of copies of `C` that `G` permutes as it permutes `G/Γ`.
* *Item 1.* `W_C` is countable, since `C` is cyclic and `G` is countable. So an injective `σ` exists if `W_C` is hyperlinear, and the required claim applies to its restriction to `G`. `c_Γ` commutes with `Γ`, so `σ(c_Γ)` commutes with `σ(N)`. `n = e_12(x_1^(-1))` is in `N` and has an entry that is not a polynomial, so it is not in `Γ`. So `nΓ ≠ Γ`, and `c_(nΓ) ≠ c_Γ` because `c ≠ 1`. This contradicts injectivity. The order of `c` plays no role, so all nontrivial `A` are covered, `Z/2` included. Hyperlinearity passes to subgroups, so `A ≀≀ G` is not hyperlinear.
* *Item 2.* `H` is residually finite. `L` is an extension of a sofic group by `Z`. For `b_1` in `B_0` the extended function satisfies `F(b_1^(-1)b_0t) = f(b_1^(-1)b_0)`, so `(f, b) -> (F, b)` respects the action. It is multiplicative and injective. With `A_0 = B_0 = G`, item 1 for `A = G` gives the claim.
* *The comparison with the older route.* It is right: Step 3 is another one, and Step 2, for elements of order 2, is not needed because item 1 treats every `c ≠ 1` at once.

**All parts of the target.** Both items of the Statement are proved. The remark in the paragraph "Trust", that for `A` with an element of order 2 the nonsofic half needs only Kun and Thom, belongs to the older route and is not claimed here.

**Changed after my first reading.** Only the sentence that compares this route with the older one was changed; it now says that Step 2 is left out as well.

**Correction needed.** None.

**Weakest point.** Item 1 is exactly as strong as the required claim on commutants, which was not checked here.
