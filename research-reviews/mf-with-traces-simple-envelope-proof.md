VERDICT: correct
REVIEWER: ga-cite-rings-referee-c
PROVER: ga-cite-rings

Second reading, of the corrected text. I found no error in the theorem, the corollary or the proof. The proof depends on parts 1 and 2 of `mf-with-traces-closed-under-cyclic-hnn-and-free-products`, whose corrected proof I also
read again and found correct. That node must be on main before or together with this one.

CORRECTED SINCE MY FIRST READING (verdict then: correct, with wording to change): the sentence that the separation from sofic is "not an effect of the center" claimed too much and is replaced; the proof now says why `Z` is MF with
traces, what happens for trivial `G_0`, and that the unions are over countable chains.

CHECKED LINE BY LINE.
- Start. `Z` is residually finite, hence MF with traces, so part 1 applies to `G_i * <x_i>`. The trivial group embeds in the group built from `Z`.
- Orders. In `G_i * <x_i>` with `g != 1`, the word `g x_i g^-1 x_i^-1` is cyclically reduced of length 4. For `h != 1` the word `h x_i` is cyclically reduced of length 2. For `h = 1` it is `x_i`, of infinite order.
  So all elements used have infinite order.
- Chain. There are countably many pairs `(g,h)`. Put them in a sequence. At each finite stage the group is an HNN extension of the previous one with infinite cyclic associated subgroups. The base embeds, so the elements for the later
  pairs keep infinite order. Each stage is countable and MF with traces by the first requirement, and the union is too, because the definition only concerns finite subsets.
- Convention. `t [g,x_i] t^-1 = h x_i` is the relation `t a t^-1 = b` of the first requirement, with `a = [g,x_i]` and `b = h x_i`.
- Simplicity. If `g != 1` is in `N` and in `G_i`, then for every `j >= i` it is a nontrivial element of `G_j`, and `[g,x_j] = g (x_j g^-1 x_j^-1)` is in `N`. Its conjugate `h x_j` by a letter of `G_(j+1)` is in `N` for all `h` in `G_j`.
  With `h = 1` we get `x_j`, then every `h`. So `N` contains all `G_j` with `j >= i`, hence `N = S`. The group `S` is not trivial.
- Corollary. `K` is on main as MF with traces, and as not sofic by Burton-Juschenko, which I took as given. Soficity passes to subgroups, and MF with traces implies hyperlinear. The dependence on the preprint is stated.
- Consistency with the obstruction for simple hosts (`total-collapse-simple-host-obstruction`): the group there is not hyperlinear, so it is not MF with traces, and there is no conflict.
- `distinct_from`: the three descriptions agree with the nodes on main. The new sentence on the infinite center of the dyadic group is right: the center contains `Z[1/2]/Z`.

WEAKEST POINT. The whole argument rests on the closure theorem for HNN extensions, used infinitely often. That is legitimate, because its conclusion is the same property as its hypothesis. The corollary rests on an unrefereed preprint.
