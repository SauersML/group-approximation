# Flat losses still cost logarithmic entropy

**Negative result about recycling, not nonhyperlinearity.** In the strategy of `positive-dimension.md`, neither the random-unitary origin of smoothing nor exact agreement of its incoming and outgoing deficits suffices. Here both deficits are *scalar*, every input path is unitary with small energy, and the successful part can have arbitrarily strong energy contraction. Yet **any** normalized output keeping a fixed strict contraction of mean squared energy loses order $\ell\log d$ entropy. It need not even retain the successful part. This example does not model the overlapping copies of $2V$.

## An expanding finite action without Property (T)

Use Bourgain–Gamburd (*Uniform expansion bounds for Cayley graphs of $SL_2(\mathbb F_p)$*) for the reductions of the two elementary integral shears with off-diagonal entry 1 and their inverses. These generate $SL_2(\mathbb Z)$ by the Euclidean algorithm and hence meet the non-elementarity hypothesis. Only finite Cayley graph expansion is used. Write $G=SL_2(\mathbb F_p)$, $d=|G|$, $u_g$ the left regular matrices, and $C_g=\operatorname{Ad}u_g$ on normalized HS space $H=M_d$. On matrix units the action is simultaneous left translation, thus $d$ copies of the regular action. Its invariant projector $P$ has rank $d$, with orthonormal basis of right translations $v_g$ for its range.

Fix a desired squared-energy ratio $0<r<1$ and $0<\epsilon<1-r$. Take a fixed power of the lazy symmetric walk so its operator $W$ on $H$ satisfies $P\le W\le P+\epsilon(I-P)$, by expansion and positivity. List its words with multiplicities as $S$ of size $m$ (laziness by repeating the identity). Then

$$L=\sum_{s\in S}(C_s-I)^*(C_s-I)=2m(I-W),\qquad R=(I-L/(4m))^k=((I+W)/2)^k.$$

This is precisely polynomial random-conjugation smoothing of fixed word length. On $P^\perp$, $2m(1-\epsilon)\le L\le 2m$ and $\|R|_{P^\perp}\|\le a=((1+\epsilon)/2)^k$. Take $k$ fixed as large as desired with $a^2<r$.

## Unitary paths and identical deficits

For $0<\eta<1/2$ choose independently uniform $g\in G$ and diagonal $D$ of independent fair signs. Set

$$X=(\sqrt{1-\eta}\,I+i\sqrt\eta\,D)v_g,\qquad \rho=\mathbb E|X\rangle\langle X|=(1-\eta)P/d+\eta I_H/d^2.$$

Indeed the signs kill cross terms and the supports of the $v_g$ partition the matrix entries. Every $X$ is unitary and $\langle X,LX\rangle\le 2m\eta$ since $v_g$ is invariant. Put $e(\sigma)=\operatorname{Tr}_H L\sigma$. For $Q=R\rho R$,

$$e(Q)\le a^2e(\rho),\qquad (1-a^2)\eta(1-1/d)\le\ell=1-\operatorname{Tr}_H Q\le\eta(1-1/d).$$

The two matrix deficits $I-\mathbb E(RX)^*(RX)$ and $I-\mathbb E(RX)(RX)^*$ are exactly $\ell I$. In fact $Q=(1-\eta)P/d+\eta R^2/d^2$. In ordinary vectorization (sending $X$ to $\operatorname{vec}(X)/\sqrt d$), each $C_g$ is $u_g\otimes\bar u_g$, up to leg order. Both partial traces vanish for $g\ne1$ and are scalar for $g=1$. This proves the assertion since $P,R^2$ are linear combinations of the $C_g$ and reduced states give the matrix moments divided by $d$, up to transpose. Even $\rho-Q$ is positive here.

## Price of any repair

Let $\sigma$ be any state on $H$ with $e(\sigma)\le r e(\rho)$. Its mass $q$ outside $P$ satisfies $q\le r\eta(1-1/d)/(1-\epsilon)$. Pinching to the two spectral blocks and maximizing entropy in each gives, in nats,

$$S(\sigma)\le h(q)+\log d+q\log(d-1),$$

where $h$ is binary entropy. For $\rho$ equality holds at $q_0=\eta(1-1/d)$. Hence

$$S(\rho)-S(\sigma)\ge (1-r/(1-\epsilon))\ell\log(d-1).$$

This holds even for nonlinear repairs, arbitrary changes to the successful component, and arbitrarily small $\eta$, for example $\eta=(\log d)^{-1/2}$. An additive energy allowance $b$ only increases the mass bound by $b/[2m(1-\epsilon)]$; $b=o(\eta)$ makes no essential difference. A subsequent fair binary mixture of two unitary images can gain at most $\log 2$. Conversely $Q+\ell P/d$ restores trace and both moments at zero additional energy. Its entropy loss is at most $\ell\log d+h(\ell)$: use the mixture upper bound on $\rho=Q+(\rho-Q)$ with the lost part of normalized entropy at most $2\log d$, and concavity on the repair. Thus the logarithmic order is real even for optimal coupling of the deficits.

## What failed, and what remains

* **Coherent averaging and recycling the failure flag.** The two Kraus operators $R,\sqrt{I-R^2}$ on $H$ give a trace-preserving unital channel, even the mean of conjugations by $R\pm i\sqrt{I-R^2}$. They commute with $L$, so the sum of output energies is *exactly* the input energy. Returning the failure unchanged, or waiting for eventual success by repeating this commuting test, does not cool: each spectral value keeps its total mass ($R\ge2^{-k}I$). Keeping individual random words also fixes this particular $\rho$ under conjugation on $H$. A unitary dilation with a fresh pure register of dimension $f$ followed by discarding it loses at most $\log f$ entropy by subadditivity, so a fixed register cannot achieve the desired cooling uniformly. Saving registers indefinitely leaves no fixed entropy ceiling.
* **Incoming versus outgoing loss.** The conditional variance identity for a random conjugation $Z$ of $X$ with mean $RX$ gives $\mathbb E_Z|Z-RX|^2=\mathbb E_Z|Z|^2-|RX|^2$, also on the other leg using adjoints. Thus a natural failure ensemble restores both moments on average. Here, as for the flag, the restored state is exactly $\rho$. The product coupling $\ell I_H/d^2$ maximizes filler entropy but reloads the hot sector; the invariant coupling cools but pays the logarithm. The bound covers every intermediate coupling, polar completion, or rescaling that achieves cooling. Maximizing entropy subject to an energy budget cannot remove the cost: $\rho$ already maximizes entropy at its outside mass and the energy nearly measures that mass.
* **Only count good energy.** If a bad sector is allowed to accumulate without bound, the total trace of readable paths need not persist. Even if one only asks to reduce the outside mass to $r q_0$ at fixed trace, the same pinching proof applies directly. A new argument would need structure of *reachable* ensembles beyond low energy, flat moments and bounded paths, or a way to reuse the bad sector without counting its entropy as available for future bits. The example has a single action, not the geometric comparison between different copies; it does not exclude such an argument.
