# Cross two copies to turn a single tracial obstruction into all three failures

15 December 2026. **Conditional reduction, not a new construction of the initial obstruction.** In this note MF means an abstract embedding into a norm matrix corona. No property (T) is used in the reduction. A property-(T)-free proof of the premise is still missing. The checked `double84-review` uses equal signs on the tags; below we reverse one tag. This makes the linear step of the matrix proof automatic.

## The input and the output

Take any finite presentation G=⟨X | R⟩ and word w. Assume w is nonidentity in G but dies in every homomorphism to a normalized Hilbert–Schmidt unitary metric ultraproduct. From this data alone construct a finite presentation P which contains G, but for which **all generators** tend to identity in every sequence of approximate unitary representations in either normalized HS or operator norm. In fact the same is true in rank and every unitarily invariant norm, with the quantitative bound below. Therefore P is neither hyperlinear nor sofic nor MF. It contains a nonabelian free subgroup and acts on a tree without a global fixed vertex. The proof works unchanged for torsion w.

## Two copies and one crossing

In A=G*⟨t⟩ list X followed by t as g₁,…,gₙ. Put w_j=tʲwt⁻ʲ. Form 2n words D₁,…,Dₙ,B₁,…,Bₙ; for the kth word in this list give it its own pair r=3k−2, s=3k. Use

    D_i = w_r g_i w_s⁻¹,      B_i = w_r w_s⁻¹.

Take two copies of A, identifying B_i on each side with D_i on the other. That is the whole construction.

**Inside the group the tags prevent cancellation.** The positive words begin tʳw and end w⁻¹t⁻ˢ. Between those two syllables is t² for a blank or trivial generator, t³ for t, or t⁻ʳg_i tˢ for a nonidentity G-generator. Inversion exchanges endpoints. Across a junction the power of t is nonzero unless the same private endpoint is used twice, which requires adjacent inverse words. Thus a reduced string in these 2n words survives free-product reduction. The crossing is an amalgam over a free group of rank 2n. Both copies embed by normal form. The edge is proper on both sides since its words miss w (a nonempty reduced string starts with a nonzero t power). The Bass–Serre action has no global fixed vertex.

**Inside a tracial model the tags all disappear.** Restriction kills both copies of w. The B's become identities and the D's become the generators. Crossing them kills every generator. This already excludes hyperlinearity and soficity: the squared normalized HS distance between permutation matrices is twice their normalized Hamming distance.

**Near the identity the tags cancel to first order.** Each of the 2n crossing relators D_i B_i⁻¹, in the appropriate copies, has exponent vector precisely a coordinate vector. Neither a search for commutator decompositions nor a simplicity theorem is needed.

## The same crossing rules out operator models

Suppose there are arbitrarily accurate operator models moving some generator by a fixed positive amount. Write m=2n, let L≥1 bound the crossing word lengths, and choose a fixed a>0 smaller than this amount with L²a≤1/4. In such a tuple U let M count, with multiplicities over all generators, the eigenvalues farther than a from 1. Hence M>0. Write δ for the largest operator defect of the displayed defining relators of P.

First replace just those M eigenvalues by 1, obtaining V. On any vector v, put D=max_i ‖(V_i−I)v‖. For the crossing word q_i with exponent vector e_i,

    ‖(q_i(V)−I)v − (V_i−I)v‖ ≤ L²aD.

Indeed telescope by prefixes. Dropping each prefix costs at most its length times aD; replacing an inverse deviation by minus the forward deviation costs at most aD. The surviving linear sum is exactly the single ith deviation.

Outside codimension (1+mL)M the old and new generator and crossing-word actions agree on each vector: intersect the kernels of their differences and use rank telescoping. Thus on that subspace D≤δ‖v‖+D/4. By min-max, across all generators at most m(1+mL)M deviations exceed 2δ.

Now make the opposite edit to **the original tuple**: round deviations at most 2δ to zero. The span of the remaining eigenspaces reduces every newly edited generator. Its dimension is at most m(1+mL)M, while all M original large deviations survive for 2δ<a. The sum of normalized squared HS generator displacements on that span is at least a² divided by m(1+mL). Relators of length l have operator error at most (1+2l)δ there. Letting δ tend to zero yields a nontrivial tracial model, contradiction. The argument does not assume the unedited tuple leaves the small span invariant. Thus P is not MF.

For the rank and all-norm conclusion apply the earlier `finite-collapse` theorem to this same finite presentation (see `total-collapse-finite-test`). It gives a constant C independent of d and t≥0 with

    Σ_i N_t(U_i−I) ≤ C Σ_{r defining P} N_{t/C}(r(U)−I),

where N_t counts singular values strictly above t. In particular the assertion includes t=0. The operator argument above was written separately to give a short self-contained proof of the requested three implications.

## Exactly what is left

It suffices to show that a word nontrivial in a finite presentation cannot move more than 1 in normalized HS norm whenever the defining relators have error below a fixed positive tolerance. Indeed in a tracial model moving w, pad with the conjugate and two identities, then take a fixed tensor power: the new marked normalized trace is (1−‖w−I‖₂²/4) to that power, eventually below 1/2. Conversely, a nonhyperlinear countable group must have an invisible nonidentity word: if each nonidentity element were detected somewhere, the same padding, tensor products and a diagonal argument would yield regular-trace models. Some finite list of its relations already enforces the bound 1 at some positive tolerance, or exhausting the relations would detect the word. The word is still nontrivial in that finite presentation, since it maps onto its original value. This is an existence reduction, not an algorithm for verifying the inequality.

The issue is therefore **not** proving three unrelated estimates. It is proving one such marked HS bound, for an algebraically nontrivial word, with no Kazhdan input. The original group need not be MF, the word need not be central and no bound in operator norm is required of the input. An existing proof of the word bound that uses property (T) does not meet the requested restriction. A non-embeddable trace on a general algebra does not by itself supply a word killed in every tracial group model.
