# Review: clean, exchange, Bass stable range one

**Pass** over any field. Checked the exchange, stable rank and idempotent-pair questions and `sk-algebraic-putnam-2026-09-13-part2.md` locally.

1. If a²=a take e=1−a, so 2a−1 is an involution. Otherwise choose propagation bound w≥1. The origin column of a²−a is nonzero on a nonempty clopen set, so every orbit segment of some length L hits it. In a tile [0,h) reserve the first and last 4w sites; put 2w intervals of length L between, with 4w unused sites between consecutive intervals. Heights ≥8w+2wL+(2w−1)4w suffice. Choose one good site per interval. Use a clopen first-return partition with these minimum heights by aperiodicity and minimality; refine by heights and coefficient data along levels. All choices are once per type.

2. For D the tile compression and U spanned by the chosen coordinates, Q=D²−D agrees with a²−a on U. Its chosen columns are nonzero with disjoint radius-2w supports avoiding the first and last 2w sites. Thus Q is injective on U and QU disjoint from W+DW for W the first and last w sites. DU has zero W-coordinates. This rules out all scalar or idempotent bad blocks simultaneously.

3. Fix ℓ:U→W an isomorphism. Write A(u)=Du−ℓu and B(v)=v−Dv+ℓv. In A(u)+B(v)=0 the W-coordinates force u=v and then u=0. Thus set eA=A, eB=0. On this domain g=D−e gives

   g(A(u)+B(v)) = Q(u−v)+Dℓ(v−u)+ℓu.

   Zero forces u=v by support and injectivity of Q, then ℓu=0. Also g(u)=ℓu. Q is needed only for output independence.

4. For proper current domain S and image gS choose z outside their union. Two proper linear subspaces never cover a space even over F₂: if incomparable add a vector from each difference. At least one of Dz and Dz−z is outside gS. Accordingly extend by ez=0 or ez=z; e stays idempotent on the enlarged domain and g stays injective. Iterate. Do not demand z be a coordinate vector.

5. D,e,g,g⁻¹ are in the finite tower algebra (shifts restricted to levels give matrix units). In orbit representations N=a−D maps into the sum of W and vanishes on the sum of U. Hence Ng⁻¹N=0 and a−e=g+N has inverse g⁻¹−g⁻¹Ng⁻¹ in the ring. Orbit computations detect identities by faithfulness.

6. Put t=a−e. The exchange witness p=t(1−e)t⁻¹=a(1−e)t⁻¹ has complement te t⁻¹=−(1−a)e t⁻¹. For ax+by=1 apply exchange to **by**, obtaining p∈bR and 1−p∈axR. Now aR+pR=R; use idempotent-pair stability to get a+pc=a+bq a unit, avoiding Camillo–Yu. Explicitly pick ar+ps=1, α=(1−p)a, π=rα. Then αr=1−p, π²=π and π∼1−p via α and r(1−p). Internal cancellation gives z∈pR(1−π), z′∈(1−π)Rp with zz′=p, z′z=1−π. Then α+z=a+p(z−a) has inverse r(1−p)+z′. Do not infer stable range one just from cleanness.

7. Existing cancellation proof is usable. Minor precision: Δ_c vanishes on columns outside [c−w,c+w), not necessarily at c−w; rows may extend to [c−2w,c+2w). This larger window also supports Δ_c(2e−1), so cut spacing >4w+2 still works. For integer Gottschalk–Hedlund avoid external citation: take a minimal compact invariant subset of the bounded two-sided orbit closure in the skew product (x,n)↦(Tx,n+f(x)) for f=1_W−1_W′. It projects onto X. Two heights in one fiber would make the minimal set intersect, hence equal, its translate by a nonzero integer, impossible by boundedness. Thus it is the graph of a continuous integer transfer function. Matching tower levels gives cancellation as in the repo.
