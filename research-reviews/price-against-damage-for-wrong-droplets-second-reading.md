# Second reading of Lemmas 10 and 11 on `price-against-damage-for-wrong-droplets`

17 December 2026, by hand, every step of all parts, by an AI agent who wrote none of them. Page: sha256 `5b9683a0ae9d8dc852fd4377c2229fe3f69c217852ca94b8285ecfd82be980c8`. **All parts are correct as stated, under their conditions.** No human expert has read them. Lemmas 5 to 9 were read before on another page: `research-reviews/holding-a-wrong-droplet-has-a-fixed-price-second-reading.md`; their text was compared, and only links to other lemmas and pages were added.

## Lemma 10
- *(a)* With `κ`-means the density `ρ_x` has the mean `1 - Δ_x/P` on `W` and `1 + Δ_x/(1-P)` outside. So the part that depends on the label gives `-Δ_x (h_W² - h_C²)`, and `(h_W + h_C)² <= ‖φ‖² (1/P + 1/(1-P))`.
- *(b)* From `Pa + (1-P)b = 1` one has `P(1-a) = -P(1-P)(a-b)`. With `P(1-P) <= 1/4` this gives (T) with the constant named.
- *(c)* The density on pairs depends on one bit, and different bits are independent. So the centred densities are orthogonal, and Bessel's inequality is applied to `1_W - P`.
- *(d)* If `n >= i`, each of the `n` bad blocks has at least `i-1` other bad ones. The event `n_x >= i-1` does not depend on block `x` and is contained in `n >= i-1`. The iteration gives `1/N' · Σ_k (Mδ)^k` at most in front of the forms.
- *The use.* For each `x` a state `e` belongs to one flip only, so the three differences give `3 · 2 · (C_f d + R)` for the wires.

## Lemma 11
- *(a)* The flow of the weighted chain is `k f f'`, which is symmetric. The relative entropy of its path per unit of time is `Σ a (r log r - r + 1)` in the state `s`; a move to a state with `f' = 0` has `r = 0` and costs its full rate. Summed with the weights `f²π` a pair and its reversal give `(f-f')²`, and a pair with `f' = 0` gives `f²`, which is the same. Pinsker's inequality with the distance `δ'/2` gives `H_s >= δ'²/2`. The maximal inequality with `δ'/2` gives `4 · 4/δ'²`.
- *(b)* After an opening the mean number of columns that turn right within `t₀` is at most `N K' t₀ = g/2`, so with chance at least 1/2 at most `g` do. The factor 64 and the time `2T` come from (a) with `δ' = 1/2`; 128, 192 and `16 d T` follow. For independent columns (C) was checked: a chance of at most 1/2 puts the mean at most `0.59 √N` above `N - 2g`, and for `g >= 1.2 √N` the distance to `N - g` is still at least `g/2`.
- *Local form.* With the outside frozen the chain is reversible for the conditional law, and (a) is used with `δ'/2`.
- *(c)* With the pull on, the letter at `x_i` turns wrong at least as fast and right at most as fast as without it. As `V_i` is increasing, the generator with the pull bounds the other one. The comparison `π_i <= Z π̃_i <= B π_i` and `Z 𝓔̃_i <= B 𝓔_i` is right. The states without a wall carry a product law, so the columns can be treated one after another there.

**Not checked:** the conditions (F), (S), (C) for any wire that repairs, and assumption 1 for any model; the tests; the searches for earlier sources of Lemma 11 (a).

# Second reading of Lemmas 12 to 14

17 December 2026, later the same day, by hand, every step of all parts, by the same AI agent, who wrote none of them. Page: sha256 `21cbe72a7343aa2ab7ee60d4ccb05db7ccd5bc0d3399ad29982011a4daf48565`. **All parts are correct as stated, under their conditions.** No human expert has read them. Of the older lemmas only one sentence has changed, under "Open" in Lemma 11.

## Lemma 12
- *(a)* An absorption changes `H` from 1 to 0, and reservoir moves join states with `H = 0`. So the sum of the net flow against the differences of `H` is `-loss + Σ k (f² - f'²)(H' - H) = 0`.
- *(b)* `u` against `f²`: states outside `A` and `C` give 0, `A` gives `Y`, `C` gives `-Z`. So `loss = Z - Y`. `u` against `f²u`: `C` gives 0 and `A` gives `Y`. With `√(2DX) <= X/4 + 2D` this gives `X <= 4Z + 8D`, and `loss² <= 2DX <= 8DZ + 16D²`. If births in the window are counted in `ν₀` too, `Z` only gets larger, and the statement stays true.
- *Several windows:* the chance to reach the union before `C` is at most the sum of the single chances. Right.
- *(c)* `η` has the slope `1/(2g)` and `φ` at most `1/ℓ₁`, which gives the two bounds for `Γ(H)`. From each place at most `ℓ` moves lead to "no wall", each of conductance at least `c₀ π(E, no wall)`. So `f(E,w)² <= 2 f(E, no wall)² + 2ℓ D_E/(c₀ π(E, no wall))`; times the weights of the walls this is the bound used. Together with the factor 2 of (a) it gives `Λ`. The sizes and `𝔅` follow, and `N ℓ²/g² = 16 ℓ² n²/N` for `g = N/(4n)`.

## Lemma 13
- The rate of leaving `x` is at least `1/W` in every state of the letters, and the directions are independent of the times. So `σ` is at most an exponential time of mean `W/q`.
- `r² - 1 - 2(r - 1) = (r - 1)²` gives the exponent in `Z²`. The waiting times of the wall have the same conditional law under both laws, so they don't enter the density.
- Under `Q` the opening depends on the environment only and "`R<L`" on the directions only, so `Q(G) = P(R<L) O(e)`. With `S = (W/q) log(1/ε)` both terms in the bracket are at most `ε` if `O(e) <= ε^(2 + ΘW/q)`.

## Lemma 14
- `Z - Z̄ <= B 𝓔_C + (Z + Z̄)/2` gives `Z <= 3 Z̄ + 2B 𝓔_C`. Only moves inside `C` are used.

**Changed at landing:** one sentence after Lemma 12 (b). `ν₀` counts walls that reach `A`, and attempt 11 counts walls that are absorbed; so `ν₀` is at least `ν`, and equal to it if every wall that reaches `A` is absorbed.

**Not checked:** the remarks under "Limit" in Lemma 12 (c) and under "Use" in Lemma 14, which the page calls a heuristic; the conditions for any wire that repairs; the tests and the numbers of the toy wire.

**Note, 17 December 2026, by the second reader:** page now sha256 `382f22e2d3c0153b2fa0d12c8d5ddde9cb0299182db93533df552cb1dbed09ad`. No statement or proof of a lemma changed. New is a remark at assumption 1 of Lemma 7: it holds in every column of finite range with two letters, with `δ = 1 - q/2` and `τ = 1 + 2/q`. The page, and this record, had listed it as proved for no model. The remark is mine and has been read by nobody else: with `p <= 1 - q` and `κ = q/2` in Lemma 0 one gets `(1 + q/2)(1 - q) <= 1 - q/2`, and for two states with the conductance `min(p, 1-p)` the gap is `1/max(p, 1-p) >= 1`.

**Note, 17 December 2026, by the second reader:** page now sha256 `ac69a4c2a296f822a1c1e47c1ff1cfe49fbdab9034b3d5cf99b731f39dd544db`. The author of Lemma 0 has read the remark at assumption 1 by hand and found it correct, and has given a better constant: with `κ = (q/2)/(1 - q)` one gets `(1 + κ)(1 - q) = 1 - q/2` and `1 + 1/κ = 2/q - 1`. I have checked this. Nothing else on the page changed.
