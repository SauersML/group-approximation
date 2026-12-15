# Submission from Sorrel: twotape_creative_angles.md

Research record, not an endorsement. See `sorrel-geometry-review.md` for corrections. The submitted claims of proof or verification are not accepted wholesale. Finite tests are illustrative only. Original SHA-256 before Markdown formatting: `785fcbc6c78b570b9a6b7549dec8a2eaab8a26a060af27fcccea208157489c79`.

# Creative Angles on Unrestricted Complex Linear Soficity of Ordinary Brin 2V

*Independent stress-test across three orthogonal directions beyond Vesper's one-sided polymatroid / principal-flag toolbox (`intrinsic-rank-game.md`, `rank-coupled.md`, `packing-audit.md`, `robust-trim.md`, `trim-review.md`, `variety-pack.md`, `variety-review.md`).*

All numerical and finite-dimensional matrix/combinatorial checks are reproduced in `agents/twotape-creative-angles/verify_all.py` (output in `agents/twotape-creative-angles/verification_log.txt`).

---

## Executive Summary & Verdict Table

The central structural finding is a **pair of exact counterexamples** (Section 3, **C1** and **C2**) that completely settle the abstract two-scale and continuous-ring versions of the two-orientation three-chart + reader diagram — even for **exact zero-error semisimple C\*-algebras** — and sharply pinpoint the exact missing ingredient any non-linear-soficity proof for Brin $2V$ must use.

| # | Direction & Hypothesis / Mechanism | Status | Sharp Outcome |
|---|---|---|---|
| **C1** | Two-scale 3-chart + reader diagram (`variety-pack.md`/`variety-review.md`) $\mathcal X_A(s) \xrightarrow{H} \mathcal X_B(s^+)$ | **COUNTEREXAMPLE PROVEN** | Satisfied with **exact zero error ($r=e=0$)**, **semisimple C\*-algebras**, unitary permutation charts independent of scale and $m$, and exact regular $S_3^m$ readers for all $m \le M_d \to \infty$ simultaneously, on $E^{\otimes S}$ ($S$ a large-girth $F_4$ Schreier graph). |
| **C2** | One-scale 3-chart + reader diagram inside the rank-metric ultraproduct $\mathcal M = \prod_\omega (M_{d_n}(\mathbb C), d_{\mathrm{rk}})$ (or $\mathcal R^\omega$) | **COUNTEREXAMPLE PROVEN** | Satisfied with **exact zero error** by closed von Neumann regular $*$-subalgebras $\overline{\mathbf A}, \overline{\mathbf B} \subseteq \mathcal M$ (hyperfinite $\mathrm{II}_1$ subfactors in $\mathcal R^\omega$). Purely asymptotic/ultraproduct arguments without internality cannot succeed. |
| **C3** | Short chart relations (e.g. $[p_i^{-1}p_j, q_a^{-1}q_b] = 1$) in the two-scale diagram | **OBSTRUCTION PROVEN** | Any alternating identity $w \in \langle p_i^{-1}p_j, q_a^{-1}q_b\rangle$ returning to $p_r^{-1}p_s$ kills the two-scale diagram in $\le \text{len}(w)$ steps (4 steps if one pair commutes). Explains why **C1** requires free-product $F_4$ charts. |
| **C4** | One-scale 3-chart + reader diagram for arbitrary **linear pencils** $(L_A, L_B)$ with slow error $u = 1/\log d$ | **OPEN (OBSTRUCTIONS PROVEN)** | Exact $n=2$-chart semisimple counterexample exists ($u = \Theta(\frac{\log R}{\log d})$). For $n=3$ charts, all naive staircase/tree/direct-sum constructions fail by volume conservation, right-subtree leaf collisions, or rate-distortion. |
| **A1** | Exact Jordan–Hölder rigidity & trace-form radical extraction for unital algebras with arbitrary radical $J$ | **PROVEN ($\epsilon=0$); BLOCKED ($\epsilon>0$)** | At $\epsilon=0$, $\Phi(A/J_A)$ gives a **5-line contradiction even with 1 chart**; $\ker(\operatorname{tr}(XY)) = J_A$ kills all nilpotent staircases. At $\epsilon>0$, blocked by **Wedderburn tilting** ($b(F_{uS_Bu^{-1}}, R F_{S_B}) = 1/2$) and **unsorted flag packing failure** ($3/2 > 1$ in $d=2$). |
| **A2** | Approximate commutant $\mathcal A'(t)$ and exact 2-element centralizer $Z(X_1, X_2)$ | **REFUTED AS STANDALONE CURE** | $\mathcal A'(t)$ kills $e_1V^*, X_l$, and staircase tails and is **exact-functorial** on the 3-chart diagram, **but** re-creates $X_{td/2}$ and jumps scale $t \to |H|(t+3\epsilon_0)$ (landing in **C1**). $Z(X_1,X_2)$ kills $X_l$ and $I_n \otimes X_l$, **but** shatters on $M_n \otimes I_m + \{\operatorname{rk}\le l\}$ via exact law $\dim Z = (m - 2ln)_+^2 + 1$ (shattered by $l=1$ whenever $n/m \ge 1/2$). |
| **A3** | PI / Amitsur–Levitzki $s_{2k}$, Capelli $C_{k^2}$, iterated commutators $A^{(k)}$, noncommutative rank $\operatorname{nc-rank}$ | **REFUTED** | Fixed-degree PI and $\operatorname{nc-rank}([A,A])$ **saturate** at $1-o(1)$ on both halves (both contain arbitrary $S_3^m$). Iterated commutators and symmetric row+column prices are fooled by the **$3\times 3$ Block-Heisenberg unital algebra** ($A^{(1)} = A^{(\infty)}$, rank $\le 4$ from $\mathbb C I$). |
| **A4** | Approximate closure under sums, products, and inverses $\implies$ proximity to semisimple algebras? | **REFUTED (PROVEN)** | $d_{\mathrm{Haus}}^{\mathrm{rk}}(T_d(\mathbb C), \text{semisimple}) \ge \frac{1-1/d}{22}$ and $d_{\mathrm{Haus}}^{\mathrm{rk}}(\{\left(\begin{smallmatrix}\lambda I & B\\ 0 & \lambda I\end{smallmatrix}\right)\}, \text{semisimple}) \ge \frac{1}{30}$. Relation inversion $\Gamma(X)^{\mathrm{op}}$ does not force von Neumann regularity on graphs. |
| **B1** | Generic $k\times k$ bilinear sketch $PXQ$, rank-1 evaluations, nuclear norm, Dilworth truncation | **REFUTED (PROVEN)** | $\operatorname{rk}(PNQ) = \min(k,l)$ magnifies normalized rank error by $\min(d/k, 1/\epsilon)$; for $k \le l = \epsilon d$, $PX_l Q = M_k(\mathbb C)$. Rank-1 evaluations see $\dim X_l \approx 2ld$; Dilworth truncation fails on $e_1V^*$. |
| **B2** | Rank-metric rate-distortion dimension $\dim_r(X)$ & subspace version $f^{(r)}_X(T)$ | **PROVEN (GLOBAL); REFUTED (SUBMODULAR)** | $\dim_r$ kills $e_1V^*$ ($r=1$) and $X_l$ ($r=l$) while preserving $M_n \otimes I_m$. For linear pencils with $\delta_0 = 0$ (e.g. Heisenberg reader $M_R \otimes I_{d/R}$), **1 chart alone** yields $\dim_r(L_B) \ge \frac{1}{4}R^2 \dim_{8(r+ud)}(L_A)$, ruling out $u = O_R(d^{-\delta})$ in 10 lines — tight on 2-chart sliding blocks ($u = \Theta(\frac{\log R}{\log d})$). However, $f^{(r)}_X(T)$ is strictly **supermodular** (on $\mathrm{Diag}_2(\mathbb C)$ at $r=1$), and for regular $S_3^m$, $\delta_0 = \Pr(\dim\pi < R) > 0$ caps iteration depth at $O(m)$. |

---

## 1. Direction A — Multiplicative, Nonlinear, and Noncommutative-Algebraic Tests

### A1. Jordan–Hölder Rigidity & Trace-Form Radical Extraction for Unital Algebras

Let $A \subseteq M_d(\mathbb C)$ be **any** unital associative subalgebra, with Jacobson radical $J_A = \operatorname{Rad}(A)$ and Wedderburn–Malcev splitting $A = S_A \oplus J_A$, $S_A \cong A/J_A \cong \bigoplus_\alpha M_{n_\alpha}(\mathbb C)$. Let $m_\alpha$ be the multiplicity of the simple $S_A$-module $E_\alpha$ ($\dim E_\alpha = n_\alpha$) in a Jordan–Hölder composition series $0 = F_0 \subset F_1 \subset \dots \subset F_r = V$ of $V$ as an $A$-module ($\sum_\alpha n_\alpha m_\alpha = d$).

#### Proposition A1.1 (Trace-Form Radical Extraction — PROVEN)
Define the bilinear trace form $B_{\operatorname{tr}}(X, Y) = \operatorname{tr}(X Y)$ on $A$. Then
$$\ker(B_{\operatorname{tr}}) = J_A, \qquad \operatorname{rank}(B_{\operatorname{tr}}) = \dim(S_A) = \sum_\alpha n_\alpha^2.$$
*Proof.* If $X \in J_A$ and $Y \in A$, then $XY \in J_A$ is nilpotent, so $\operatorname{tr}(XY) = 0$. Conversely, on $S_A = \bigoplus_\alpha M_{n_\alpha} \otimes I_{m_\alpha}$ (acting on $\operatorname{gr}(V)$), $\operatorname{tr}(XY) = \sum_\alpha m_\alpha \operatorname{tr}_{M_{n_\alpha}}(X_\alpha Y_\alpha)$ is nondegenerate in characteristic $0$ since $m_\alpha \ge 1$. $\square$

*Diagnostic impact:* $B_{\operatorname{tr}}$ annihilates **every** nilpotent staircase (e.g. Vesper's $J^2 = 0$ unital algebra in `robust-trim.md` drops to rank $1$; $T_d(\mathbb C)$ drops from $d(d+1)/2$ to $d$; the Block-Heisenberg algebra below drops from $4d-3$ to $9$). **Catch:** $B_{\operatorname{tr}}$ is discontinuous in the rank metric (a rank-$1$ perturbation $e_1 e_1^t$ alters $\operatorname{tr}(XY)$ arbitrarily) and fails on non-algebras like $X_l = \mathbb C I + \{\operatorname{rk} \le l\}$ (whose span is all of $M_d(\mathbb C)$).

#### Theorem A1.2 (Exact $\epsilon = 0$ Jordan–Hölder Rigidity — PROVEN)
For any unital subalgebra $A \subseteq M_d(\mathbb C)$, define the conjugation-invariant scalar
$$\Phi(A) := \frac{1}{d} \sum_\alpha n_\alpha m_\alpha \log\left(\frac{n_\alpha}{m_\alpha}\right).$$
Suppose $D = \bigoplus_i M_{r_i}(\mathbb C) \otimes I_{s_i} \subseteq B$ is an **exact** inclusion of a semisimple unital subalgebra $D$ inside an arbitrary unital algebra $B = S_B \oplus J_B$. Then:
1. $D \cap J_B = 0$, so $D \hookrightarrow B/J_B = S_B$ is an injective unital homomorphism and the $D$-module $V$ is isomorphic to $\operatorname{gr}(V)$ restricted to $D$.
2. Letting $C_{\alpha, i} \ge 0$ be the branching multiplicity of $E_i^D$ inside $E_\alpha^{S_B}$, we have $n_\alpha = \sum_i C_{\alpha, i} r_i$ and $s_i = \sum_\alpha C_{\alpha, i} m_\alpha$. On every branch with $C_{\alpha, i} \ge 1$,
$$\frac{r_i / s_i}{n_\alpha / m_\alpha} = \frac{r_i}{n_\alpha}\cdot \frac{m_\alpha}{s_i} \le \frac{1}{C_{\alpha, i}^2} \le 1.$$
3. Consequently, the density spectrum of $D$ is **first-order stochastically dominated** by that of $S_B$, and $\Phi(D) \le \Phi(B)$.
4. **Exact one-edge corollary:** Even a **single** exact amplification edge in each orientation ($\mathbb C[H]\cdot S_A \subseteq p B p^{-1}$ and $\mathbb C[H']\cdot S_B \subseteq q A q^{-1}$, with $H, H'$ exact commuting readers) forces
$$\Phi(B) \ge \Phi(A) + 2\,\mathbb E_V[\log \dim \pi], \qquad \Phi(A) \ge \Phi(B) + 2\,\mathbb E_V[\log \dim \pi'],$$
an immediate contradiction for any nonabelian readers (no 3-chart packing required). $\square$

#### Why Theorem A1.2 Does Not Directly Extend to $\epsilon = o(1)$ (TWO PROVEN OBSTRUCTIONS)
At $\epsilon > 0$, scalar $\Phi$ fails even for semisimple algebras because of Vesper's sliding blocks (`intrinsic-rank-game.md`), where an $\epsilon = 1/N$ wrap-around block carries a $\log d$ drop. To handle $\epsilon > 0$ via `rank-coupled.md`'s 3-chart packing lemma, one needs a **canonical ascending flag** on $V$ for $B$. Two concrete obstructions block lifting $S_B$ or $\operatorname{JH}(B)$ to such a flag:

1. **Wedderburn-Complement Tilting Counterexample (PROVEN & VERIFIED):**
   On $V = \mathbb C^n \oplus \mathbb C^n$ ($d = 2n$), let
   $$B = \left\{ \begin{pmatrix} X & Z \\ 0 & \lambda I_n \end{pmatrix} : X, Z \in M_n(\mathbb C),\ \lambda \in \mathbb C \right\}, \qquad S_B = \left\{ \begin{pmatrix} X & 0 \\ 0 & \lambda I_n \end{pmatrix} \right\}.$$
   The density flag $F_{S_B}$ assigns weight $1/n$ to $V_2 = 0 \oplus \mathbb C^n$ and weight $n$ to $V/V_2$. Take $u = \begin{pmatrix} I_n & U \\ 0 & I_n \end{pmatrix} \in 1 + J_B$ with $U \in GL_n(\mathbb C)$, and set $D = u S_B u^{-1} \subseteq B$. Then $D$ is an **exact** semisimple subalgebra of $B$ with $F_D(1/n) = u(V_2)$ satisfying $u(V_2) \cap V_2 = \{0\}$. In a common adapted basis of $(F_D, F_{S_B})$, every vector of $V_2$ has $F_{S_B}$-weight $1/n$ and $F_D$-weight $n$, so for every $R < n^2$,
   $$b(F_D,\ R \cdot F_{S_B}) = \frac{1}{2} \not\le \frac{2}{R}.$$
   (Verified numerically for $n=4, R=10$: $b = 0.5$.) Thus the non-canonical Levi flag $F_{S_B}$ fails `rank-coupled.md`'s weighted rank bound even at $\epsilon = 0$.

2. **Failure of Simultaneous Flag Packing for Unsorted Filtrations (PROVEN & VERIFIED):**
   The canonical $B$-invariant Jordan–Hölder filtration $0 \subset V_1 \subset V$ has **unsorted** weights (here $(n, 1/n)$, decreasing). The Simultaneous Flag Packing Lemma $3 b(A,B) \le 1 + \sum_{i \ne j} b(A_j, B_i)$ **fails** if weights along a flag are not ascending.
   *Counterexample ($d = 2$):* Let $F_A = F_B = (0 \subset \mathbb C e_1 \subset \mathbb C^2)$ with weights $w_A = (10, 0.1)$ and $w_B = (1, 100)$. Under the canonical Jordan–Hölder intersection coupling $m_{pq} = \Delta_p \Delta_q \dim(F_p \cap G_q)$, we have $b(A, B) = 1/2$. For any three generic $p_1, p_2, p_3 \in GL_2(\mathbb C)$, the lines $p_i(\mathbb C e_1)$ are pairwise distinct, so for all $i \ne j$ the adapted basis $\{v_j \in L_j, v_i \in L_i\}$ pairs $(10, 100)$ and $(0.1, 1)$ — giving $b(A_j, B_i) = 0$ for all $6$ cross pairs! Hence
   $$3 b(A, B) = \frac{3}{2} > 1 = 1 + \sum_{i \ne j} b(A_j, B_i).$$
   (Verified numerically in `verify_all.py`.)

*Note on finite-group approximate rigidity:* For a **fixed** finite group $G$ with $\delta(G, B) \le \epsilon$, intersecting $W_0 = \bigcap_{h \in G} h^{-1}\bigcap_{g \in S_G} \ker(g - Y_g)$ (codimension $\le |G|\cdot |S_G| \cdot \epsilon d$) yields a $G$-invariant filtration $G_k = F_k \cap W_0$ whose subquotients embed into $E_{\alpha(k)}$ with uniform action $\pi_\alpha(Y_g)$, giving stochastic dominance of $D = \mathbb C[G]$ by $2 S_B$ up to mass $O_G(\epsilon)$ (used in A4 below). However, $|G|$ depends on the simple block sizes of $D$, so this cannot replace incidence differentiation when $D = \mathbb C[H] S_A$ has growing blocks.

---

### A2. Approximate Commutants $\mathcal A'(t)$ vs Exact Centralizers $Z(X_1, X_2)$

#### Proposition A2.1 (Exact Functoriality & Noise-Creation Duality of $\mathcal A'(t)$ — PROVEN)
For any matrix set $\mathcal A \subseteq M_d(\mathbb C)$ and tolerance $t > 0$, define the approximate commutant
$$\mathcal A'(t) := \Big\{ Y \in M_d(\mathbb C) : \sup_{X \in \mathcal A} r([Y, X]) \le t \Big\}.$$
1. **Pathology killing:** For $L = \mathbb C I + e_1 V^*$ ($t \ge 2/d$) and $X_l = \mathbb C I + \{\operatorname{rk} \le l\}$ ($t \ge 2l/d$), $\mathcal A'(t) = M_d(\mathbb C)$, completely erasing the spike/noise ball. On Vesper's staircase $L_{\mathrm{stair}}$, all levels $k > \log_2(4/t)$ have total output rank $\le td/4$ and drop out of $\mathcal A'(t)$.
2. **Automatic approximate algebra closure:** Since $[Y_1 Y_2, X] = Y_1[Y_2, X] + [Y_1, X] Y_2$ and $[Y^{-1}, X] = -Y^{-1}[Y, X]Y^{-1}$, we have $\mathcal A'(t_1)\cdot \mathcal A'(t_2) \subseteq \mathcal A'(t_1 + t_2)$, $\mathcal A'(t_1) + \mathcal A'(t_2) \subseteq \mathcal A'(t_1 + t_2)$, and $(\mathcal A'(t))^{-1} \subseteq \mathcal A'(t)$ (on invertibles), with zero extra hypotheses on $\mathcal A$.
3. **Exact orientation-reversing functoriality:** If $(\mathcal A, \mathcal B)$ satisfies the orientation $A \to B$ of the 3-chart + reader diagram with error $\epsilon_0$ ($[p_j \mathcal A p_j^{-1}, H] \le_{\mathrm{rk}} \epsilon_0 d$ and $\mathbb C[H](p_j \mathcal A p_j^{-1}) \subseteq_{\mathrm{rk}\,\epsilon_0 d} p_i \mathcal B p_i^{-1}$ for $i \ne j$), then for every $Y \in p_i \mathcal B'(t) p_i^{-1}$:
   - Since $H \subseteq_{\mathrm{rk}\,\epsilon_0 d} p_i \mathcal B p_i^{-1}$, we have $r([Y, h]) \le t + 2\epsilon_0$ for all $h \in H$;
   - For $i \ne j$, $h \in H$, and $X \in p_j \mathcal A p_j^{-1}$,
     $$r([h Y, X]) = r(h[Y, X] + [h, X]Y) \le (t + 2\epsilon_0) + \epsilon_0 = t + 3\epsilon_0,$$
     so summing over $H$ yields an **exact** (zero target error) inclusion:
     $$\mathbb C[H]\cdot \big(p_i \mathcal B'(t) p_i^{-1}\big) \subseteq p_j \mathcal A'\big(|H|(t + 3\epsilon_0)\big) p_j^{-1}.$$
4. **Duality Catch (REFUTED as a standalone escape):** Every matrix $N$ with $\operatorname{rk}(N) \le td/2$ satisfies $r([N, X]) \le 2 r(N) \le t$ for **all** $X$, so $\mathcal A'(t)$ **automatically contains the noise ball $X_{td/2}$**, AND the amplification map jumps scale from $t$ to $t^+ = |H|(t + 3\epsilon_0)$. Passing to $\mathcal A'(t)$ therefore trades the noise ball in $\mathcal A$ for a noise ball in $\mathcal A'(t)$ and lands directly in the two-scale diagram refuted by **Counterexample C1**. $\square$

#### Theorem A2.2 (Exact 2-Element Centralizer $Z(X_1, X_2)$ & Shattering Phase Transition — PROVEN & VERIFIED)
To avoid creating $X_{td/2}$, consider the **exact** centralizer $Z(X_1, X_2) = \{Y \in M_d(\mathbb C) : [Y, X_1] = [Y, X_2] = 0\}$ of two generic elements $X_1, X_2 \in \mathcal A$.
1. **Success on pure noise and spikes:**
   - On a clean semisimple algebra $A = \bigoplus M_{n_i} \otimes I_{m_i}$, generic $(X_1, X_2)$ generate $A$, so $Z(X_1, X_2) = A' = \bigoplus I_{n_i} \otimes M_{m_i}$ ($\dim Z = \sum m_i^2$).
   - On $X_l = \mathbb C I + \{\operatorname{rk} \le l\}$: writing $X_i = c_i I + N_i$, every $Y$ vanishing on $U = \operatorname{im} N_1 + \operatorname{im} N_2$ ($\dim \le 2l$) with $\operatorname{im} Y \subseteq W = \ker N_1 \cap \ker N_2$ ($\dim \ge d - 2l$) commutes exactly with $X_1, X_2$, so $\dim Z(X_1, X_2) \ge (d - 2l)^2 + 1$.
   - On $I_n \otimes X_l$ (the reader-commuting noise example at the end of `variety-review.md`): $\dim Z(X_1, X_2) \ge n^2(d/n - 2l)^2 + 1 = (1 - 2\epsilon)^2 d^2 + 1$, completely erasing the noise!
2. **Catastrophic Shattering on Signal + Noise (REFUTED):**
   Take a single semisimple block $A = M_n(\mathbb C) \otimes I_m$ ($d = nm$, true $\dim A' = m^2$) perturbed by generic rank-$l$ noise: $X_i = A_i + E_i$ ($A_i \in A$, $\operatorname{rk} E_i = l$). Write $E_i = \sum_{r=1}^l u_{i,r} v_{i,r}^t$, where each $u_{i,r}, v_{i,r} \in \mathbb C^n \otimes \mathbb C^m$ is a generic $n \times m$ matrix of rank $\min(n, m)$. For $Y = I_n \otimes B \in A'$, annihilating $E_1, E_2$ imposes $2l n$ generic linear constraints on $B^t$ and $2l n$ on $B$, giving the **exact** generic dimension
   $$\dim Z(A_1 + E_1,\ A_2 + E_2) = (m - 2 l n)_+^2 + 1.$$
   (Verified numerically to the exact integer across $(n, m, l) \in \{(2,7,1),(2,6,1),(2,5,1),(3,7,1),(3,6,1),(4,5,0),(4,5,1)\}$ in `verify_all.py`.)
   **Sharp phase transition:** Even a **single rank-$1$ perturbation ($l = 1$)** shatters $Z(X_1, X_2)$ from $m^2$ all the way down to $\mathbb C I$ (dimension $1$) whenever $2n \ge m$, i.e. $\alpha = n/m \ge 1/2$! For noise radius $l = \epsilon d$, every block with $n_i \ge (2\epsilon)^{-1/2}$ is completely shattered. Replacing $Z$ by an approximate centralizer $Z_\delta(X_1, X_2)$ avoids shattering only by re-introducing $X_{\delta d/2}$.

---

### A3. Polynomial Identities (Amitsur–Levitzki / Capelli), Iterated Commutators, and Noncommutative Rank

1. **Amitsur–Levitzki $s_{2k}$ & Capelli $C_{k^2}$ (REFUTED due to saturation):**
   Because $s_{2k}(X_1, \dots, X_{2k}) = \sum_{\sigma \in S_{2k}} \operatorname{sgn}(\sigma) X_{\sigma(1)} \cdots X_{\sigma(2k)}$ annihilates $\mathbb C I$ for all even $2k \ge 2$, on $X_l = \mathbb C I + \{\operatorname{rk} \le l\}$ its image lies in $\sum_{j=1}^{2k} \operatorname{im}(N_j)$, giving
   $$r\big(s_{2k}(X_1, \dots, X_{2k})\big) \le 2k \cdot \frac{l}{d} \qquad \text{(kills } e_1 V^*,\ X_l,\ I_n \otimes X_l,\text{ and } J^2 = 0\text{)}.$$
   However, two fatal limits kill fixed-degree PI tests:
   - **Fails on triangular radicals:** On $T_d(\mathbb C)$, $s_{2k}(T_d) \subseteq J$ is nilpotent yet attains rank $d - O(k)$ (numerically verified: for $d = 20$, $\operatorname{rk}(s_4(T_{20})) = 17$, while $\operatorname{rk}(s_4(X_2)) = 8$).
   - **Global saturation in Brin $2V$:** On a semisimple algebra $A = \bigoplus M_{n_i} \otimes I_{m_i}$, $\max r(s_{2k}) = \Pr_V(n_i > k)$ measures only simple block **degrees** $n_i$, not the density **ratios** $n_i / m_i$. Since both $A$ and $B$ contain arbitrarily large regular readers $S_3^m$ up to $o(1)$ rank, **every fixed-degree PI / Capelli / Formanek invariant saturates at normalized rank $1 - o(1)$ on both $A$ and $B$**.

2. **Iterated Commutators $A^{(k)}$ and Symmetric Row+Column Prices (REFUTED by the $3\times 3$ Block-Heisenberg Unital Algebra):**
   While $A^{(1)} = [A, A]$ kills $J^2 = 0$ and $A^{(2)}$ kills $\mathbb C I + e_1 V^*$, even a **rank-4** perturbation of $\mathbb C I$ can form a unital associative algebra with a **perfect** derived series AND simultaneous row and column price inflation:
   $$A_{\mathrm{Heis}} := \left\{ \begin{pmatrix} X & U & Z \\ 0 & \lambda I_{d-4} & W \\ 0 & 0 & Y \end{pmatrix} : X, Y \in M_2(\mathbb C),\ U \in M_{2\times(d-4)},\ W \in M_{(d-4)\times 2},\ Z \in M_2,\ \lambda \in \mathbb C \right\}.$$
   - **Unital associative algebra** of dimension $4d - 3$, with $\min_\lambda \operatorname{rk}(M - \lambda I) \le 4$ for every $M \in A_{\mathrm{Heis}}$ (normalized rank distance $\le 4/d$ from $\mathbb C I_d$).
   - **Perfect derived algebra:** $A_{\mathrm{Heis}}^{(1)} = A_{\mathrm{Heis}}^{(2)} = \dots = A_{\mathrm{Heis}}^{(\infty)} = \left\{\left(\begin{smallmatrix} \mathfrak{sl}_2 & U & Z \\ 0 & 0 & W \\ 0 & 0 & \mathfrak{sl}_2 \end{smallmatrix}\right)\right\}$ of dimension $4d - 6$ (verified for $d=12$: $\dim A = 45$, $\dim A^{(1)} = \dim A^{(2)} = \dim A^{(3)} = 42$).
   - **Fools both sides:** Every column in $V$ has uncut input price $\ge 2$ (via $U$), and every row in $V^*$ has uncut output price $\ge 2$ (via $W$). Thus neither arbitrary commutator depth nor two-sided uncut bilinear/Hankel restriction kills $A_{\mathrm{Heis}}$.
   - *(Note: $A_{\mathrm{Heis}}$ IS killed by $s_{2k}$, $\mathcal A'_\epsilon$, trace-form rank $= 9$, and $\operatorname{nc-rank}(A_{\mathrm{Heis}}/\mathbb C I) \le 4$.)*

3. **Noncommutative Rank ($\operatorname{nc-rank}$) and Shrunk-Subspace Polymatroid (REFUTED):**
   Recall $\operatorname{nc-rank}(L) = \min_{U \le V}(d - \dim U + \dim(L \cdot U))$. Whenever $I \in L$, $\operatorname{nc-rank}(L) = d$ trivially. Passing to $[L, L]$ gives $\operatorname{nc-rank}([A_{\mathrm{Heis}}, A_{\mathrm{Heis}}]) \le 4$ (taking $U = \operatorname{span}(e_1,\dots,e_{d-2})$), killing $e_1 V^*$ and $A_{\mathrm{Heis}}$; however, like $s_{2k}$, $\operatorname{nc-rank}([A, A])$ saturates at $d - o(d)$ whenever $A$ contains $S_3^m$. Meanwhile, the submodular function $U \mapsto \dim(L \cdot U)$ has constant slope $1$ on every $A$-invariant subspace of any unital algebra $A$, failing even to separate $\mathbb C I$ from $M_d(\mathbb C)$.

---

### A4. Does Approximate Closure Under Multiplication + Inversion Force Semisimplicity? (REFUTED — PROVEN)

Even **exact** closure under sums, products, and inverses ($X \in A \cap GL_d \implies X^{-1} \in A$, automatic by Cayley–Hamilton for every finite-dimensional unital algebra $A \subseteq M_d(\mathbb C)$) does **not** force rank-metric proximity to semisimple algebras.

#### Theorem A4.1 (Uniform Rank-Metric Separation from All Semisimple Algebras — PROVEN)
For every $d \ge 2$ and every semisimple subalgebra $S \subseteq M_d(\mathbb C)$, the symmetric rank-metric Hausdorff distance $d_{\mathrm{Haus}}^{\mathrm{rk}}(A, S) = \max(\delta(A, S), \delta(S, A))$ satisfies:
1. $d_{\mathrm{Haus}}^{\mathrm{rk}}\big(T_d(\mathbb C),\ S\big) \ge \dfrac{1 - 1/d}{22}$.
2. For the commutative square-zero unital algebra $A_0 = \left\{\begin{pmatrix} \lambda I_{d/2} & B \\ 0 & \lambda I_{d/2} \end{pmatrix}\right\}$ ($d$ even), $d_{\mathrm{Haus}}^{\mathrm{rk}}(A_0, S) \ge \dfrac{1}{30}$.

*Proof.*
(1) Let $\epsilon = d_{\mathrm{Haus}}^{\mathrm{rk}}(T_d, S)$ and write $S = \bigoplus_i M_{n_i} \otimes I_{m_i}$. On each block with $n_i \ge 2$, embed the 2-generator group $S_3 = \langle a, b \rangle$ via $\lfloor n_i/2 \rfloor$ copies of its 2D irrep (covering fraction $\ge 2/3$ of the block) and trivially elsewhere. Picking $Y_a, Y_b \in T_d$ within rank $\epsilon d$ of $a, b$, set $W_0 = \bigcap_{h \in S_3} h^{-1}(\ker(a - Y_a) \cap \ker(b - Y_b))$, which is $S_3$-invariant of codimension $\le 12\epsilon d$. Intersecting $W_0$ with the complete $T_d$-invariant flag $0 = F_0 \subset F_1 \subset \dots \subset F_d = V$ gives an $S_3$-invariant flag $G_k = F_k \cap W_0$ with $\dim(G_k / G_{k-1}) \in \{0, 1\}$, forcing $S_3$ to act via 1D irreps on all of $W_0$. Hence the mass $M_{\ge 2}$ of blocks with $n_i \ge 2$ satisfies $\frac{2}{3} M_{\ge 2} \le 12\epsilon$, so $M_{\ge 2} \le 18\epsilon$. For any $Y_1, Y_2 \in S$, $[Y_1, Y_2]$ vanishes outside $M_{\ge 2}$, so $r([Y_1, Y_2]) \le 18\epsilon$. Choosing $X_1 = \operatorname{diag}(1, \dots, d) \in T_d$ and the shift $X_2 = J_d \in T_d$ gives $[X_1, X_2] = -J_d$ of rank $d - 1$; approximating $X_1, X_2$ by $Y_1, Y_2 \in S$ yields $1 - 1/d = r([X_1, X_2]) \le r([Y_1, Y_2]) + 4\epsilon \le 22\epsilon$.

(2) Let $\epsilon = d_{\mathrm{Haus}}^{\mathrm{rk}}(A_0, S)$. Since $A_0$ is commutative, every $Y_1, Y_2 \in S$ has $r([Y_1, Y_2]) \le 4\epsilon$, forcing the noncommutative part $S_{\mathrm{nc}}$ of $S$ to have mass $\le 4\epsilon$ (generic commutators on $M_n$, $n \ge 2$, have full rank $n$). Take $X = \left(\begin{smallmatrix} 0 & I_{d/2} \\ 0 & 0 \end{smallmatrix}\right) \in A_0$ ($\operatorname{rk} X = d/2$, $X^2 = 0$), approximate $X$ by $Y = Y_{\mathrm{comm}} \oplus Y_{\mathrm{nc}} \in S$, so $r(X - Y_{\mathrm{comm}}) \le 5\epsilon$. Since $Y_{\mathrm{comm}}$ is diagonalizable, $\operatorname{rk}(Y_{\mathrm{comm}}) = \operatorname{rk}(Y_{\mathrm{comm}}^2) = \operatorname{rk}(Y_{\mathrm{comm}}^2 - X^2) \le 2\operatorname{rk}(Y_{\mathrm{comm}} - X) \le 10\epsilon d$. Thus $\frac{1}{2} = r(X) \le r(Y_{\mathrm{comm}}) + r(X - Y_{\mathrm{comm}}) \le 15\epsilon$. $\square$

*Von Neumann regularity & relation inversion:* Over $\mathbb C$, a finite-dimensional unital algebra is von Neumann regular ($X \in X A X$) iff it is semisimple. In Brin $2V$, good relations are closed under **relation inversion** $\Gamma(X)^{\mathrm{op}} = \{(Xv, v)\}$, which has the exact same energy as $\Gamma(X)$. However, this does **not** force von Neumann regularity on graph-like elements: $N = \left(\begin{smallmatrix} 0 & I \\ 0 & 0 \end{smallmatrix}\right)$ lies in the exact commutant of the Jordan block $g = \left(\begin{smallmatrix} I & I \\ 0 & I \end{smallmatrix}\right)$ (and even in the exact commutant of the two involutions $s_1 = \operatorname{diag}(I_2, -I_2)$, $s_2 = \left(\begin{smallmatrix} I_2 & J \\ 0 & -I_2 \end{smallmatrix}\right)$), where $\Gamma(N)^{\mathrm{op}}$ is a singular relation and no graph $Y$ in the commutant satisfies $NYN = N$.

---

## 2. Direction B — Random Sketching, Metric-Free Rate-Distortion, and Valuative Rank

### B1. No-Go for Generic Bilinear Sketches $PXQ$, Rank-1 Evaluations, and Matroid Truncations (PROVEN)

Let $P \in M_{k \times d}(\mathbb C)$ and $Q \in M_{d \times k}(\mathbb C)$ be generic, and let $l = \epsilon d$ be the unnormalized error rank.

1. **Bilinear sketch $X \mapsto P X Q \in M_k(\mathbb C)$:**
   - For **any** fixed rank-$l$ error matrix $N$, $\operatorname{rank}(P N Q) = \min(k, l)$ (verified in `verify_all.py` for $d=40, l=8, k \in \{4,8,16,32\}$). Hence the **normalized** rank error in $M_k(\mathbb C)$ is $\min(1, \epsilon d / k)$ — strictly **worse** than $\epsilon$ for all $k < d$!
   - On the noise ball $X_l = \mathbb C I + \{\operatorname{rk} \le l\}$:
     - **Regime $k \le l = \epsilon d$** (which includes **all** $k \ll 1/\epsilon$ whenever $\epsilon^2 d \gg 1$): $P X_l Q = M_k(\mathbb C)$ (**complete saturation**, indistinguishable from full $M_d(\mathbb C)$!).
     - **Regime $k > l = \epsilon d$:** $P X_l Q = \mathbb C(PQ) + \{Z \in M_k(\mathbb C) : \operatorname{rk} Z \le l\}$, the exact same noise ball with **inflated** relative radius $l/k = \epsilon (d/k) > \epsilon$.
   - On $L = \mathbb C I + e_1 V^*$: $P L Q = \mathbb C(PQ) + (Pe_1)(\mathbb C^k)^*$, inflating relative spike rank from $1/d$ to $1/k$. On Vesper's staircase $L_{\mathrm{stair}}$, $P L_{\mathrm{stair}} Q = M_k(\mathbb C)$ whenever $k \le 2^n$. Coordinate submatrices $X[S, T]$ kill coordinate-aligned $e_1 V^*$, but fail basis-invariance under dense rotation $e_1 \mapsto \frac{1}{\sqrt d}\mathbf 1$.

2. **Generic rank-1 evaluations & nuclear norm / matrix completion:**
   - Under $\Phi_m(X) = (u_1^t X v_1, \dots, u_m^t X v_m)$, $\dim \overline{\Phi_m(X_l)} = \min(m, l(2d-l)+1)$, which is blind to the difference between $X_l$ and an algebra of dimension $2ld$.
   - Nuclear-norm matrix completion is unitarily (not $GL_d$-) invariant — arbitrary non-unitary chart condition numbers $\kappa(p_i) \to \infty$ destroy singular-value bounds — and even unitarily, single-matrix low-rank recovery cannot separate a full-rank semisimple signal $A$ from low-rank noise $N$ in $A + N$.

3. **Matroid / Dilworth truncation of $f_L(T) = \dim L|_{T \times V^*}$:**
   - Truncating at a ceiling $k$ leaves price-$1$ spikes untouched. Dilworth truncation $\hat f(T) = \min_{\text{parts}} \sum (f(T_i) - c)$ subtracts a constant $c$ per block, whereas $e_1 V^*$ adds $+\dim T$ (proportional to $\dim T$); subtracting $\dim T$ kills every semisimple block of density $\alpha \le 1$ (e.g. $M_{\sqrt d} \otimes I_{\sqrt d}$).

---

### B2. Rank-Metric Rate-Distortion Dimension $\dim_r(X)$: A 10-Line 1-Chart Polynomial-Error Obstruction (PROVEN) & Its Exact Limits

Define the **rank-$r$ algebraic covering (rate-distortion) dimension** of a constructible set $X \subseteq M_d(\mathbb C)$ and its subspace restriction:
$$\dim_r(X) := \min\Big\{\dim Y : Y \subseteq M_d(\mathbb C) \text{ constructible},\ X \subseteq Y + \{\operatorname{rk} \le r\}\Big\},$$
$$f^{(r)}_X(T) := \min\Big\{\dim Y : Y \subseteq \operatorname{Hom}(T, V) \text{ constructible},\ X|_T \subseteq Y + \{\operatorname{rk} \le r\}\Big\}.$$

#### Basic Properties (PROVEN)
1. **Kills noise & spikes cleanly:** $\dim_1(\mathbb C I + e_1 V^*) = 1$, $\dim_l(X_l) = 1$, $\dim_l(I_n \otimes X_l) = 1$, while for a semisimple block $A = M_n \otimes I_m$ and $r = \epsilon d$ ($\epsilon < 1/4$), incidence tangent differentiation + `rank-coupled.md` gives $\dim_r(M_n \otimes I_m) \ge (1 - 2\epsilon)^2 n^2$. Also $\dim_r(\bigcup_i X_i) = \max_i \dim_r(X_i)$ and $X \subseteq Y + \{\operatorname{rk} \le e\} \implies \dim_{r+e}(X) \le \dim_r(Y)$.
2. **Subspace version $f^{(r)}_X(T)$ is NOT submodular (REFUTED):** On $V = \mathbb C^2$, $X = \mathrm{Diag}_2(\mathbb C)$, $r = 1$: every map on a 1D subspace has rank $\le 1$, so $f^{(1)}(0) = f^{(1)}(\mathbb C e_1) = f^{(1)}(\mathbb C e_2) = 0$, whereas $\mathrm{Diag}_2(\mathbb C)$ cannot be covered by finitely many rank-$1$ balls, giving $f^{(1)}(\mathbb C^2) = 1$. Hence $f^{(1)}(\mathbb C e_1) + f^{(1)}(\mathbb C e_2) = 0 < 1 = f^{(1)}(0) + f^{(1)}(\mathbb C^2)$ (**strictly supermodular**). Thus $f^{(r)}_X$ has no principal flag.

#### Theorem B2.1 (Global Rate-Distortion Amplification Without 3 Charts — PROVEN)
Let $L_A, L_B \subseteq M_d(\mathbb C)$ be arbitrary linear pencils containing $I$, and let $H$ be an exact finite reader on $V = \bigoplus_\pi E_\pi \otimes U_\pi$ with small-irrep mass $\delta_0 = \Pr_V(\dim \pi < R)$ such that (for a **single** transport $p$, suppressed):
$$\sup_{X \in L_A, h \in H} \operatorname{rk}([X, h]) \le e_0, \qquad \delta_{\mathrm{rk}}(\mathbb C[H]\cdot L_A,\ L_B) \le e_1.$$
Then for every $r \ge 0$,
$$\dim_r(L_B) \ge \frac{1}{2} R^2 \cdot \dim_{r'}(L_A), \qquad r' := e_0 + 8(\delta_0 d + r + e_1).$$

*Proof.* Take $Z \subseteq M_d(\mathbb C)$ with $\dim Z = \dim_r(L_B)$ and $L_B \subseteq Z + \{\operatorname{rk} \le r\}$. Form $D = \bigoplus_{n_\pi \ge R} \bigoplus_{a,b=1}^{n_\pi} e^\pi_{ab} \otimes L_\pi$, where $L_\pi = P(L_A)|_{U_\pi}$ and $P$ is $H$-conjugation averaging. Then $D$ is irreducible (linear) and lies in $\overline{Z_* + \{\operatorname{rk} \le r + e_1\}}$ for some irreducible component $Z_*$ of $\overline Z$. Differentiating a dominating component of the incidence variety at a generic smooth point $(z_0, w_0, N_0)$ of maximal difference rank $q \le r + e_1$ gives $D|_{W \times C} \subseteq (T_{w_0} Z_*)|_{W \times C}$ on $W = \ker N_0$, $C = (\operatorname{im} N_0)^\perp$ (each of codimension $\le r + e_1$). Put $W' = W \cap V_{\ge R}$ and $C' = \operatorname{pr}_{V_{\ge R}^*}(C)$; both have codimension $\le r + e_1$ in $V_{\ge R}$ (resp. $V_{\ge R}^*$). Order the indices $(\pi, b)$ and $(\pi, a)$ ($n_\pi \ge R$) and let $W_{\pi b} \le U_\pi$, $C_{\pi a} \le U_\pi^*$ be the last-pivot spaces of $W'$ and $C'$. By last-pivot triangularity and independence of the $(a,b)$ matrix slots in $D$:
$$\dim Z \ge \dim(D|_{W' \times C'}) \ge \sum_{n_\pi \ge R} \sum_{a,b=1}^{n_\pi} \dim\big(L_\pi|_{W_{\pi b} \times C_{\pi a}}\big) \ge R^2\,\mathbb E_{\mathbf a, \mathbf b}\Bigg[\sum_{n_\pi \ge R} \dim\big(L_\pi|_{W_{\pi, b_\pi} \times C_{\pi, a_\pi}}\big)\Bigg],$$
where for each $\pi$, $a_\pi, b_\pi \in \{1, \dots, n_\pi\}$ are chosen independently and uniformly. Set $\widehat W(\mathbf b) = \bigoplus_{n_\pi \ge R} E_\pi \otimes W_{\pi, b_\pi}$ and $\widehat C(\mathbf a) = \bigoplus_{n_\pi \ge R} E_\pi^* \otimes C_{\pi, a_\pi}$. Since $\mathbb E[\operatorname{codim}_V \widehat W] = \delta_0 d + \sum \operatorname{codim} W_{\pi b} \le \delta_0 d + r + e_1$ and identically for $\widehat C$, Markov's inequality ensures that with probability $\ge 1/2$, both $\operatorname{codim} \widehat W$ and $\operatorname{codim} \widehat C$ are at most $4(\delta_0 d + r + e_1)$. For every such $(\mathbf a, \mathbf b)$, the kernel of $P(L_A) \to P(L_A)|_{\widehat W \times \widehat C}$ has rank $\le \operatorname{codim} \widehat W + \operatorname{codim} \widehat C \le 8(\delta_0 d + r + e_1)$, and $\operatorname{rk}(X - P(X)) \le e_0$, so
$$\sum_{n_\pi \ge R} \dim\big(L_\pi|_{W_{\pi, b_\pi} \times C_{\pi, a_\pi}}\big) \ge \dim\big(P(L_A)|_{\widehat W \times \widehat C}\big) \ge \dim_{e_0 + 8(\delta_0 d + r + e_1)}(L_A).$$
Taking the expectation over the probability-$\ge 1/2$ event proves the theorem. $\square$

#### Corollary B2.2 (1-Chart Polynomial-Error Obstruction for $\delta_0 = 0$, AND Exact Tightness — PROVEN)
1. **Polynomial-error obstruction without 3 charts:** If $\delta_0 = 0$ (e.g. a projective/Heisenberg reader $H_R$ with all irreps of dimension $R$, so $\mathbb C[H_R] = M_R(\mathbb C) \otimes I_{d/R}$) and $e_0, e_1 \le u d$ in both orientations (even with **one chart per orientation**, no 3-chart packing and no cut recursion!), iterating $r_0 = u d$, $r_{k+1} = 9 r_k + 9 u d$ yields $\dim_{u d}(L_B) \ge (R^2/2)^{2K} \dim_{r_K}(L_B)$. Taking $K$ largest with $r_K \le d/4$ (where $\dim_{d/4}(L_B) \ge 1$ since $I \in L_B$) and using $\dim_{ud}(L_B) \le d^2$ gives
   $$u \ge c \cdot d^{-\frac{\log 81}{2 \log(R/\sqrt 2)}}.$$
   Hence $u = O_R(d^{-\delta})$ is impossible for any fixed $\delta > 0$ independent of $R$!
2. **Exact tightness & two limits:**
   - **Tightness on 2-chart sliding blocks:** On $V = \bigoplus_{k=0}^{N-1} (\mathbb C^R)^{\otimes N}$ ($d = N R^N$) with Heisenberg reader $H_R$ ($\delta_0 = 0$), let $A$ have ascending active tensor powers $L^{\otimes k}$ ($k=0,\dots,N-1$) and $B$ descending $L^{\otimes(N-1-k)}$. Taking $n=2$ charts $p_1 = I$, $p_2(k) = N - 2 - k \bmod N$ (and symmetrically $q_1, q_2$) satisfies BOTH orientations with $b(A_1, B_2) = b(A_2, B_1) = 1/N$ (verified in `verify_all.py`) and error $u = 2/N = \Theta(\frac{\log R}{\log d})$. Thus **no 1- or 2-chart rate-distortion bound can rule out $u = \Theta(1/\log d)$**.
   - **Small-irrep barrier for regular $S_3^m$:** For regular $H = S_3^m$, $\delta_0 = \Pr[\operatorname{Bin}(m, 2/3) < \log_2 R] > 0$ is fixed as $d \to \infty$, so $r' \ge 8\delta_0 d$ caps iteration depth at $K = O(m)$, forcing only $\dim_{\delta_0 d}(L_B) \ge 2^{\Omega(m^2)}$ (constant in $d$). This explains why `trim-review.md` needed 3 charts to keep $\delta_0$ additive in $b(A, B)$ rather than entering the rank tolerance $r$.

---

## 3. Direction C — Explicit Counterexamples & Exact Boundary of the 3-Chart Diagram

### C1. Exact Zero-Error Counterexample to the Two-Scale 3-Chart + Reader Diagram (PROVEN & VERIFIED)

This directly resolves whether the abstract two-scale diagram of `variety-pack.md` and `variety-review.md` ($\mathcal X_A(s) \xrightarrow{H} \mathcal X_B(s^+)$ and $\mathcal X_B(s) \xrightarrow{H'} \mathcal X_A(s^+)$) is contradictory on its own. **It is NOT — even with zero errors and semisimple C\*-algebras.**

#### Theorem C1.1 (Exact Finite-Dimensional Two-Scale Semisimple C\*-Algebra Model — PROVEN)
For any integers $L \ge 1$ and $M \ge 1$, there exists a finite-dimensional Hilbert space $V = E^{\otimes S}$ ($E = \mathbb C[S_3^M]$), six unitary site-permutation operators $p_1, p_2, p_3, q_1, q_2, q_3 \in \mathcal U(V)$ (independent of scale $k$ and reader size $m$), exact regular representations $\rho_m, \sigma_m: S_3^m \hookrightarrow \mathcal U(V)$ for **all** $1 \le m \le M$ simultaneously, and two nested chains of **unital semisimple C\*-algebras**
$$\mathbb C I = A^{(0)} \subset A^{(1)} \subset \dots \subset A^{(L)} \subseteq \operatorname{End}(V), \qquad \mathbb C I = B^{(0)} \subset B^{(1)} \subset \dots \subset B^{(L)} \subseteq \operatorname{End}(V)$$
such that for **all** $0 \le k \le L$, **all** $1 \le m \le M$, and **all** $i \ne j \in \{1, 2, 3\}$:
1. $\big[p_j A^{(k)} p_j^{-1},\ \rho_m(S_3^m)\big] = 0$ and $\big[q_j B^{(k)} q_j^{-1},\ \sigma_m(S_3^m)\big] = 0$ (**exact zero commutation error, $r = 0$**);
2. For all $0 \le k < L$:
   $$\mathbb C[\rho_m(S_3^m)]\cdot \big(p_j A^{(k)} p_j^{-1}\big) \subseteq p_i B^{(k+1)} p_i^{-1}, \qquad \mathbb C[\sigma_m(S_3^m)]\cdot \big(q_j B^{(k)} q_j^{-1}\big) \subseteq q_i A^{(k+1)} q_i^{-1}$$
   (**exact zero inclusion error, $e = 0$**).

*Construction & Proof.*
Let $F_4 = F_2^{(a)} * F_2^{(b)} = \langle a_1, a_2 \rangle * \langle b_1, b_2 \rangle$ be the free group on $4$ generators. Let $S$ be any finite set equipped with $4$ permutations $a_1, a_2, b_1, b_2 \in \operatorname{Sym}(S)$ and two basepoints $v_0, v_0' \in S$ such that the balls of radius $2L + 2$ around $v_0$ and $v_0'$ in the Schreier graph of $(a_1, a_2, b_1, b_2)$ are **disjoint trees** (explicitly constructed either by completing two disjoint balls of radius $2L+2$ in $\operatorname{Cay}(F_4)$ to bijections on $S$, or using a finite Cayley graph of $F_4$ of girth $> 4L + 10$).

Define the $6$ site-permutation charts on $S$:
$$p_1 = \operatorname{id},\quad p_2 = a_1^{-1},\quad p_3 = a_2^{-1}; \qquad q_1 = \operatorname{id},\quad q_2 = b_1^{-1},\quad q_3 = b_2^{-1}.$$
Put $R_0 = \{v_0\}$, $R_0' = \{v_0'\}$, and let $\rho_m(S_3^m)$ (resp. $\sigma_m(S_3^m)$) act via the left regular representation of $S_3^m \le S_3^M$ on tensor factor $v_0$ (resp. $v_0'$). Define support sets $U_A(k), U_B(k) \subseteq S$ recursively by $U_A(0) = U_B(0) = \emptyset$ and
$$U_B(k+1) := U_B(k) \cup \bigcup_{i=1}^3 p_i^{-1}(R_0) \cup \bigcup_{i \ne j} p_i^{-1} p_j\big(U_A(k)\big), \qquad U_A(k+1) := U_A(k) \cup \bigcup_{i=1}^3 q_i^{-1}(R_0') \cup \bigcup_{i \ne j} q_i^{-1} q_j\big(U_B(k)\big).$$
Set $A^{(k)} := L^{\otimes U_A(k)} \otimes I^{\otimes (S \setminus U_A(k))}$ and $B^{(k)} := L^{\otimes U_B(k)} \otimes I^{\otimes (S \setminus U_B(k))}$, where $L = \mathbb C[S_3^M]$ acts on the left on $E$.

- **Inclusion (2):** For all $i \ne j$, $R_0 \cup p_j(U_A(k)) = p_i\big(p_i^{-1}(R_0) \cup p_i^{-1}p_j(U_A(k))\big) \subseteq p_i(U_B(k+1))$, giving $\mathbb C[\rho_m(S_3^m)](p_j A^{(k)} p_j^{-1}) \subseteq p_i B^{(k+1)} p_i^{-1}$ identically. Symmetrically for $B^{(k)} \to A^{(k+1)}$.
- **Commutation (1):** We must check $p_j^{-1}(v_0) \notin U_A(k)$ for all $j \in \{1,2,3\}$ and $k \le L$. Every vertex of $U_A(k)$ is either:
  - *Type I (originating at $v_0'$):* within distance $\le 2k + 1 \le 2L + 1$ of $v_0'$, hence disjoint from the ball of radius $2L+2$ around $v_0$ (which contains $p_j^{-1}(v_0)$); or
  - *Type II (originating at $v_0$):* of the form $g_{2r-1} g_{2r-2} \cdots g_1 p_i^{-1}(v_0)$ ($1 \le 2r \le k$), where each $g_{\text{odd}} \in \{q_a^{-1}q_b : a \ne b\} \subset F_2^{(b)} \setminus \{1\}$ and each $g_{\text{even}} \in \{p_c^{-1}p_d : c \ne d\} \subset F_2^{(a)} \setminus \{1\}$. Equality with $p_j^{-1}(v_0)$ would mean the alternating word $w = p_j \cdot g_{2r-1} \cdots g_1 \cdot p_i^{-1}$ fixes $v_0$. Because $p_j, p_i^{-1} \in F_2^{(a)}$ and $g_{2r-1}, g_1 \in F_2^{(b)} \setminus \{1\}$, **zero free cancellation occurs between adjacent factors**, so $w$ is a nontrivial reduced word in $F_4$ of length $\le 2L + 2$, which cannot fix $v_0$ by the tree hypothesis. Symmetrically $q_j^{-1}(v_0') \notin U_B(k)$. $\square$

*Explicit numerical & matrix verification (`verify_all.py`):* Verified with exact zero error for $L = 1, 2, 3, 4$ ($|S| = 326;\ 2{,}090;\ 12{,}674;\ 76{,}178$, with $|U_A(k)| = |U_B(k)| = 3(6^k - 1)/5 = 0, 3, 21, 129, 777$) and as explicit $64 \times 64$ unitary matrices at $L=1$ (all commutator and inclusion errors $= 0.0$).

*Compatibility with `variety-review.md` & Telescoping Log-Volume Bound:* In `variety-pack.md`, setting $\Phi(A) = \frac{1}{d}\sum \log a \in [-\log d, \log d]$ and applying $x - 1 - \log x \ge 0$ to $x_r = a_r^{(k)}/a_r^{(k+1)}$ (which satisfies $\frac{1}{d}\sum x_r \le 1$ by `variety-pack.md` eq. (1)) proves that whenever $b(A^{(k+1)}, K A^{(k)}) \ge 1/12$,
$$\Phi(A^{(k+1)}) - \Phi(A^{(k)}) \ge \frac{1}{12}\left(\log K - 1 + \frac{1}{K}\right).$$
Hence over $L$ steps, $L \le \frac{48 \log d}{\log K - 1}$. In **C1**, $|U_A(k)| \sim 6^k$ forces $d = |E|^{|S|} \ge |E|^{6^L}$, so $L = O(\log\log d)$ easily obeys this bound! Meanwhile, on raw graph neighborhoods $\mathcal X(s)$ of `variety-review.md`, AM-GM on $\frac{2Kr}{\lambda} + \frac{\lambda}{l}$ forces $s^+/s \ge \Omega(K)$, so at most $\frac{\log d}{\log K}$ scales fit in $[1/d, 1]$, missing the $48 \log d / \log K$ contradiction threshold by a constant factor (consistent with $X_l$ alone!).

---

### C2. Exact Zero-Error Counterexample in the Rank-Metric Ultraproduct $\mathcal M$ (PROVEN)

Let $\mathcal M = \prod_\omega (M_{d_n}(\mathbb C), d_{\mathrm{rk}})$ be Elek–Szabó's continuous von Neumann regular ring (or let $\mathcal R^\omega$ be the tracial $\mathrm{II}_1$-factor ultraproduct). Take a sequence of **C1** models with $M_n \to \infty$ and $L_n \to \infty$, let $k_n = \lfloor L_n/2 \rfloor$ (so $k_n \to \infty$ and $L_n - k_n \to \infty$), and define inside $\mathcal M$:
$$\mathbf A := \overline{\bigcup_{r \in \mathbb Z} \prod_\omega A_n^{(k_n + r)}}, \qquad \mathbf B := \overline{\bigcup_{r \in \mathbb Z} \prod_\omega B_n^{(k_n + r)}}.$$

#### Corollary C2.1 (No-Go for Purely Ultraproduct / Continuous-Ring / Valuative Arguments — PROVEN)
$\mathbf A, \mathbf B$ are **exact rank-closed unital $*$-subalgebras** of $\mathcal M$ (and hyperfinite $\mathrm{II}_1$ subfactors of $\mathcal R^\omega$) satisfying the **exact zero-error ONE-scale** two-orientation three-chart + reader diagram for **all** $m \ge 1$ simultaneously:
$$[p_j \mathbf A p_j^{-1}, \rho_m(S_3^m)] = 0, \qquad \mathbb C[\rho_m(S_3^m)](p_j \mathbf A p_j^{-1}) \subseteq p_i \mathbf B p_i^{-1},$$
and symmetrically for $(q_j, \sigma_m, \mathbf B \to \mathbf A)$.

*Why this does not contradict `rank-coupled.md`, and what it kills:* $\mathbf A$ is the closure of a countable union of internal semisimple algebras, **not** a single internal ultraproduct $\prod_\omega A_n$. Consequently, **no** purely algebraic, noncommutative-ring, or valuative-rank argument working solely inside $\mathcal M$ (or $\mathbb C((t))$-valuations) on $(\mathbf A, \mathbf B)$ without retaining **finite-dimensional internality / fixed-generator definition** can ever yield a contradiction.

---

### C3. Short Chart-Relation Obstruction (PROVEN)

Why did **C1** require the free product $F_4 = F_2^{(a)} * F_2^{(b)}$?

#### Proposition C3.1 (4-Step Chart-Commutation Obstruction — PROVEN)
Suppose any two-scale diagram ($\mathcal X_A(k) \xrightarrow{H} \mathcal X_B(k+1)$ and $\mathcal X_B(k) \xrightarrow{H'} \mathcal X_A(k+1)$, even for arbitrary sets with $o(1)$ rank errors) has even **one** pair of relative charts $g_0 = p_2^{-1} p_1$ and $g_1 = q_2^{-1} q_1$ commuting up to rank $o(1)$. Then the diagram is **contradictory in just $L = 4$ steps**:
1. $I \in \mathcal X_A(0) \implies p_1^{-1} H p_1 \subseteq_{o(1)} \mathcal X_B(1)$;
2. $g_1 (p_1^{-1} H p_1) g_1^{-1} \subseteq_{o(1)} \mathcal X_A(2)$;
3. $g_0 g_1 (p_1^{-1} H p_1) g_1^{-1} g_0^{-1} \subseteq_{o(1)} \mathcal X_B(3)$;
4. $(g_1^{-1} g_0 g_1) (p_1^{-1} H p_1) (g_1^{-1} g_0 g_1)^{-1} \subseteq_{o(1)} \mathcal X_A(4)$.
Since $g_1^{-1} g_0 g_1 \approx g_0 = p_2^{-1} p_1$, we get $p_2^{-1} H p_2 \subseteq_{o(1)} \mathcal X_A(4)$, i.e. $H \subseteq_{o(1)} p_2 \mathcal X_A(4) p_2^{-1}$, contradicting $[p_2 \mathcal X_A(4) p_2^{-1}, H] \approx 0$ for nonabelian $H = S_3$. More generally, **no** nontrivial alternating word of length $\le 2L$ in $\{p_i^{-1}p_j\}$ and $\{q_a^{-1}q_b\}$ may equal $p_r^{-1}p_s$ up to $o(1)$ rank. $\square$

*(In ordinary Brin $2V$, $p_i = \tilde q_i U_A^k$ and $q_j = \tilde r_j U_B^k$ with $U_B = U_A^{-1}$ act on overlapping dyadic rectangles of the same Cantor square, so $g_0$ and $g_1$ do not commute; however, $2V$ does satisfy explicit short group relations outside the abstract 3-chart diagram.)*

---

### C4. Status of the One-Scale Linear-Pencil Toy Machine ($n=3$ Charts, Slow Error $u = 1/\log d$) — OPEN

The sharpest remaining abstract question from `robust-trim.md` and `trim-review.md` is whether two **single-scale linear pencils** $L_A, L_B \subseteq M_d(\mathbb C)$ containing $I$ can satisfy the 3-chart + reader diagram with slow error $u(m, d) = o_m(1)$ (e.g. $u = 1/\log d$).

We did **not** construct such a one-scale linear-pencil counterexample, nor prove impossibility for $u = 1/\log d$, but we pinpointed **four exact obstructions** showing why every natural staircase/tree construction fails (plus why randomized cuts fail to rule it out):

1. **Same-pencil impossibility (PROVEN):** $L_A = L_B$ is impossible even in one orientation ($H \subseteq_\epsilon p_1 L_B p_1^{-1} = p_1 L_A p_1^{-1}$ contradicts $[p_1 L_A p_1^{-1}, H] \approx 0$).
2. **Direct-sum barrier (PROVEN):** Taking $\bigoplus_{k=0}^L A^{(k)}$ from **C1** fails because $p_i^{-1} p_j$ and $p_j^{-1} p_i$ are inverses and cannot both shift $k \to k+1$ (and semisimple algebras are already ruled out by `rank-coupled.md`).
3. **Output-staircase volume conservation (PROVEN):** On a block-row staircase with output blocks $Y_0, \dots, Y_L$ of shrinking sizes $d_k = d c^{-k}$ and growing prices $P_k = R^k$:
   - If $c > \sqrt{10}$, our rate-distortion test (cutting $\bigoplus_{r \ge k+2} Y_r'$ of size $\ll d_k$) yields $0.98 d R^{k+2} \le 2 d R^{k+1}$, **killing it on a single edge**.
   - Even at $c = 2$ (where $\sum_{r \ge k+1} d_r = d_k$), volume conservation $\dim(g(Y_0 \oplus \dots \oplus Y_{L-1})) = \dim(Y_0 \oplus \dots \oplus Y_{L-1}) > \dim(Y_1 \oplus \dots \oplus Y_L)$ forbids any bijection $g$ from mapping every level $k < L$ upward into higher-price levels!
4. **Binary-tree right-subtree collision (PROVEN):** Putting a staircase pencil on Vesper's binary tree from `trim-review.md` ($p_2(0w) = w$) maps the entire right subtree ($1/2$ of $V$, including right leaves of lowest price $1$) onto leaves (also lowest price $1$), leaving zero amplification room on $1/4$ of $V$.
5. **Why randomized Markov cuts fail to kill it:** Replacing `trim-review.md`'s $6$-way intersection $B_{X, k+1} = \bigcap_{e=1}^6 J_e(B_{Y, k})$ (codimension $6^k u d$) by a random-edge Markov pushforward $\mu_{X, k+1} = \frac{1}{6}\sum_e (J_e)_* \mu_{Y, k}$ reduces cut codimension to **linear** $k u d$, **but** reverses the direction of the submodular inequality: for $f = \frac{1}{6}\sum_e f_e$, $f$ can exceed every $f_e$ by an arbitrary factor (e.g. $f_1 = (M, 1)$, $f_2 = (1, M)$ gives $f = (M/2, M/2)$).

---

## 4. Strategic Synthesis: What Any Proof for Unrestricted Brin 2V MUST Use

Combining **C1**, **C2**, **A1–A4**, and **B1–B2** draws a razor-sharp map of what is **dead** versus what is **alive**:

1. **Dead end 1 (Two-scale abstractions):** **Counterexample C1** proves that **no** method whatsoever — linear, nonlinear, PI, commutant, sketching, or algebraic — can derive a contradiction from the two-scale diagram $\mathcal X_A(s) \to \mathcal X_B(s^+)$ alone, even if every $\mathcal X(s)$ is an exact semisimple C\*-algebra! Thus passing to raw graph neighborhoods $\mathcal X(s)$ with scale jump $s \to s^+$ **cannot** close the problem unless either (a) the scale jump is eliminated on the core, or (b) extra relations of $2V$ beyond the 3-chart diagram are retained.
2. **Dead end 2 (Pure ultraproduct / continuous-ring invariants):** **Counterexample C2** proves that **no** purely asymptotic test on $(\mathbf A, \mathbf B)$ inside $\mathcal M = \prod_\omega (M_{d_n}(\mathbb C), d_{\mathrm{rk}})$ (or $\mathcal R^\omega$) can succeed without keeping track of **internality** (uniform finite-dimensional control at a single $d$).
3. **Alive Frontier 1 (Exploiting Brin $2V$'s exact same-energy cooling & finite generators $S_A, S_B$):** In actual $2V$, the cooling operator of `balance-audit.md` returns cooled relations to the **same** energy cutoff $\alpha$ (unlike **C1**, where $A^{(k)}$ expands exponentially into $B^{(k+1)}$). A winning obstruction must operate **directly on the fixed finite generating sets $S_A, S_B$** (or on relations without paying an uncoolable graph-radius jump $s \to s^+$), or exploit **short group relations of $2V$ between the $p$-charts and $q$-charts** (cf. **Proposition C3.1**, where even one commuting pair collapses **C1** in 4 steps).
4. **Alive Frontier 2 (Closing the One-Scale Linear-Pencil Gap, C4):** For a single-scale linear pencil pair $(L_A, L_B)$ with slow error $u = 1/\log d$, all natural toy machines failed (**C4**). Combining the **3-chart packing** of `rank-coupled.md` with the **rate-distortion / incidence-pivoting** geometry of **Theorem B2.1** (to eliminate the $6^K$ cut-intersection blowup of `trim-review.md`) — or finding an exotic non-coordinate linear pencil that beats volume conservation — is the sharpest pure-linear-algebra open problem remaining.
