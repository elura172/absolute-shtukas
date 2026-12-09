# Candidate Definitions of Absolute Shtukas over $\operatorname{Spec}\mathbb{Z}$ and $\operatorname{Spec}\mathcal{O}_K$

## 1. The Six Desiderata for an Absolute Shtuka Theory

Any candidate mathematical object claiming to realize **absolute shtukas** ("shtukas over $\operatorname{Spec}\mathbb{Z}$ / $\operatorname{Spec}\mathcal{O}_K$") must satisfy six structural criteria:

1. **D1 (Global Arithmetic Base):** Defined over $\operatorname{Spec}\mathbb{Z}$ or $\operatorname{Spec}\mathcal{O}_K$ for a number field $K/\mathbb{Q}$ without singling out a preferred prime $p$.
2. **D2 (Universal Frobenius Specialization):** Equipped with a scaling semi-flow $\Lambda$ (such as $(\mathbb{Q}_{\ge 1}, \cdot)$ or $(\mathbb{R}_{\ge 1}, \cdot)$, additive Deninger time $\tau = \log t \ge 0$) such that for *every* nonzero prime ideal $\mathfrak{p} \subset \mathcal{O}_K$ of norm $q_{\mathfrak{p}} = N_{K/\mathbb{Q}}(\mathfrak{p}) = p^f$, evaluating the flow at $t = q_{\mathfrak{p}}$ modulo $\mathfrak{p}$ canonically recovers the $q_{\mathfrak{p}}$-power Frobenius endomorphism $\operatorname{Frob}_{\mathfrak{p}}$.
3. **D3 (Non-Collapsing Arithmetic Moving Legs):** Supports vector bundles of rank $r \ge 1$ with genuinely non-trivial meromorphic modifications (non-zero Beauville–Laszlo coweights) anchored to arithmetic primes or algebraic integers $\alpha \in \mathcal{O}_K \setminus \{0\}$, satisfying the 1-cocycle identity $\alpha_{st} = \alpha_t \circ \rho_t^*(\alpha_s)$ away from orbit-incidence divisors without collapsing under the Divisible-Flow No-Go Theorem.
4. **D4 (Archimedean Twistor Coupling):** Couples at every archimedean place $v \mid \infty$ to Peter Scholze's **twistor projective line** $\mathbb{P}^1_{\mathrm{tw}} = [(\mathbb{P}^1_{\mathbb{C}})^{\mathrm{an}} / \langle \sigma \rangle]$ ($\sigma(z) = -1/\bar{z}$ for $v$ real; $\mathbb{P}^1_{\mathbb{C}}$ for $v$ complex) via the punctured radial cone $[(\mathbb{C}^2 \setminus \{0\})^{\mathrm{an}} / \operatorname{Pin}_-(2)] \simeq \mathbb{P}^1_{\mathrm{tw}} \times \mathbb{R}_{>0}$.
5. **D5 (Global Arakelov–Twistor Degree Balance & Tate Separation):** Satisfies a global slope/degree balance law across $M_K = M_K^0 \cup M_K^\infty$ grounded in the Artin–Whapples product formula, cleanly separating the diagonal Tate twist $\mathcal{O}(w)$ from finite Arakelov degree.
6. **D6 (Spectral & Diophantine Observables):** Reproduces local Euler and archimedean $\Gamma$-factors of global $L$-functions along periodic orbits, while leg-collision discriminants detect both archimedean logarithmic proximity and non-archimedean radical divisibility.

---

## 2. Taxonomy of Four Candidate Architectures

### Candidate I: Borger $\Lambda$-Ring Fixed-Base Shtukas
* **Setup:** View a $\Lambda$-ring $(R, \{\psi_p\}_{p \text{ prime}})$ as a space over $\mathbb{F}_1$, and attempt to define shtukas on $\operatorname{Spec}\mathbb{Z} \times_{\mathbb{F}_1} \operatorname{Spec} R$ with modifications along arithmetic primes $V(p)$.
* **Failure Mode:** Because $\mathbb{Z}$ carries a unique $\Lambda$-structure ($\psi_p = \mathrm{id}_{\mathbb{Z}}$), $\mathbb{Z} \otimes_{\mathbb{F}_1} \mathbb{Z} \cong \mathbb{Z}$ collapses the arithmetic surface to dimension $1$. Moreover, if $\{\psi_p\}$ is interpolated by any divisible $\mathbb{Z}$-algebra flow $\theta_t : R \to R$, $\theta_t(p) = p$ fixes $V(p)$, forcing determinant modification order $0$ (**Vertical-Leg No-Go Theorem**).

### Candidate II: Joyal–Buium $\delta_p$-Jet Shtukas
* **Setup:** Fix a prime $p$ and use the $p$-derivation $\delta_p(x) = \frac{\psi_p(x) - x^p}{p}$ (on $\mathbb{Z}$, $\delta_p(n) = \frac{n - n^p}{p}$) to form $p$-jet spaces $J^n_p(X)$ and arithmetic Wronskians $W_p(a, b) = a^p \delta_p(b) - b^p \delta_p(a) = \frac{ab(a^{p-1} - b^{p-1})}{p}$.
* **Failure Mode:** Violates D1, D4, and D5. Each prime $p$ requires a separate non-commuting operator of algebraic degree $p$ ($\log|W_p(a,b)|_\infty \sim (p+1)\log c$), blowing up global archimedean height sums across primes and providing no archimedean $\delta_\infty$.

### Candidate III: External Clocked Shtukas (Chojecki, Sept 2026)
* **Setup:** On the polynomial clock curve $X_k = \operatorname{Spec} k[\mathbb{Q}_{\ge 0}][Y]$ with $\theta_t(Q^\lambda) = Q^{t\lambda}, \theta_t(Y) = Y$ and moving graph legs $Z_a = V(Y - Q^a)$, define $\operatorname{Sht}^{\Lambda}(X_k, Z) = \operatorname{Perf}(X_k) \times_{\operatorname{Perf}(U_0)} \operatorname{Tot}_{[n]} \operatorname{Perf}(U_n)$.
* **Assessment:** Solves D2 (at $k = \mathbb{F}_p, t = p$) and D3 geometrically, but legs live on an external indeterminate $Y$ completely decoupled from arithmetic primes $\mathfrak{p} \subset \mathcal{O}_K$, radicals $\operatorname{rad}(abc)$, and $\mathbb{P}^1_{\mathrm{tw}}$.

---

## 3. Candidate IV (The Unified Construction): Arithmetic Clocked-Twistor Shtukas $\operatorname{Sht}_{\mathrm{abs}}(K)$

Let $K/\mathbb{Q}$ be a number field with ring of integers $\mathcal{O}_K$, exponent cone $\Gamma = \mathbb{Q}_{\ge 0}$, and scaling group $\Lambda = (\mathbb{Q}_{>0}, \cdot)$ (with semi-flow $\Lambda_{\ge 1} = \mathbb{Q}_{\ge 1}$).

### 3.1 The Arithmetic Clock Space & Intrinsic Arithmetic Moving Legs
Define the **Arithmetic Clock Ring** $\mathcal{A}_K := \mathcal{O}_K[\Gamma] = \bigoplus_{\lambda \in \mathbb{Q}_{\ge 0}} \mathcal{O}_K \cdot Q^\lambda$ and $\mathcal{X}_K^{\mathrm{fin}} := \operatorname{Spec} \mathcal{A}_K$, equipped with the $\mathcal{O}_K$-algebra scaling endomorphisms:
$$\Theta_t : \mathcal{A}_K \longrightarrow \mathcal{A}_K, \qquad \Theta_t\!\left(\sum_{\lambda} c_\lambda Q^\lambda\right) = \sum_{\lambda} c_\lambda Q^{t\lambda} \qquad (t \in \Lambda).$$

For any nonzero arithmetic element $\alpha \in \mathcal{O}_K \setminus \{0\}$ and clock phase $a \in \mathbb{Q}_{>0}$, define the **intrinsic arithmetic leg divisor**:
$$Z_{\alpha, a} \;:=\; V(Q^a - \alpha) \;\subset\; \mathcal{X}_K^{\mathrm{fin}}$$
(or homogeneously $V(\beta Q_1^a - \alpha Q_0^a)$ for $[\alpha : \beta] \in \mathbb{P}^1(K)$). Under $\rho_t = \operatorname{Spec}\Theta_t$:
$$\rho_t^*(Z_{\alpha, a}) \;=\; V(Q^{ta} - \alpha) \;=\; Z_{\alpha, ta}.$$

### 3.2 Action Nerve, Orbit-Incidence Divisors, and Finite Modification Category
For a composite leg divisor $Z = \sum_{i=1}^m Z_{\alpha_i, a_i}$ cut out by $P(Q) = \prod_{i=1}^m (Q^{a_i} - \alpha_i) \in \mathcal{A}_K$:
* On the $n$-simplex $X_n = \Lambda^n \times \mathcal{X}_K^{\mathrm{fin}}$, the $n$-th orbit-incidence divisor $D_n(Z) = \bigcup_{j=0}^n p_j^{-1}(Z)$ is cut out by:
  $$\mathcal{P}_n(Q; t_1, \dots, t_n) = \prod_{i=1}^m \prod_{j=0}^n \left(Q^{a_i t_1 \cdots t_j} - \alpha_i\right) \qquad (t_1 \cdots t_0 := 1).$$
* Set $U_n := X_n \setminus D_n(Z)$. A **finite clocked bundle with arithmetic moving legs** of rank $r$ is a triple $(\mathcal{E}, \mathcal{F}_\bullet, \eta)$ in the fiber product
  $$\operatorname{Sht}^{\Lambda}_{\mathrm{fin}}(\mathcal{X}_K^{\mathrm{fin}}, Z) \;:=\; \operatorname{Vect}_r(\mathcal{X}_K^{\mathrm{fin}}) \;\times_{\operatorname{Vect}_r(U_0)}\; \operatorname{Tot}_{[n] \in \Delta} \operatorname{Vect}_r(U_n),$$
  inducing the coherent meromorphic 1-cocycle $\alpha_t = \eta^{-1} \circ \psi_t \circ \Theta_t^*(\eta) : \Theta_t^*\mathcal{E}|_{U_1} \xrightarrow{\sim} \mathcal{E}|_{U_1}$ ($\alpha_{st} = \alpha_t \circ \Theta_t^*(\alpha_s)$ on $U_2$), together with vertex $\mathcal{O}_K$-lattice $E_0 := \operatorname{ev}_{Q=0}^*(\mathcal{E})$ along $\operatorname{ev}_{Q=0} : \mathcal{A}_K \twoheadrightarrow \mathcal{O}_K$ ($Q^\lambda \mapsto 0$ for $\lambda > 0$).

### 3.3 Archimedean Twistor Coupling & Global Compatibility
For each archimedean place $v \in M_K^\infty$ ($d_v = [K_v : \mathbb{R}] \in \{1, 2\}$):
* If $v$ is real ($d_v = 1$), let $\mathcal{T}_v = \mathbb{P}^1_{\mathrm{tw}} = [(\mathbb{P}^1_{\mathbb{C}})^{\mathrm{an}} / \langle \sigma \rangle]$ with $\sigma([u:v]) = [-\bar{v} : \bar{u}]$ ($\sigma(z) = -1/\bar{z}$) and punctured radial cone $\mathcal{C}_v = [(\mathbb{C}^2 \setminus \{0\})^{\mathrm{an}} / \operatorname{Pin}_-(2)] \simeq \mathbb{P}^1_{\mathrm{tw}} \times \mathbb{R}_{>0}$.
* If $v$ is complex ($d_v = 2$), let $\mathcal{T}_v = (\mathbb{P}^1_{\mathbb{C}})^{\mathrm{an}}$ and $\mathcal{C}_v = (\mathbb{P}^1_{\mathbb{C}})^{\mathrm{an}} \times \mathbb{R}_{>0}$.
* Along the radial clock evaluation $|Q^\lambda|_v = e^{\tau_v \lambda}$ ($\tau_v \in \mathbb{R}$), each arithmetic leg $Z_{\alpha_i, a_i}$ determines the exact archimedean radial intercept:
  $$\tau_v(\alpha_i, a_i) \;=\; \frac{\log |\alpha_i|_v}{a_i}, \qquad \tau_v(\alpha_i, t a_i) = t^{-1} \tau_v(\alpha_i, a_i).$$

**Definition (Absolute Shtuka over $K$):** An **Absolute Shtuka** $\mathcal{S} \in \operatorname{Sht}_{\mathrm{abs}, r}(K)$ of rank $r$ consists of:
1. Finite clocked arithmetic shtuka data $(\mathcal{E}, \mathcal{F}_\bullet, \eta)$ over $\mathcal{X}_K^{\mathrm{fin}}$ with arithmetic leg divisor $Z = \sum_{i=1}^m Z_{\alpha_i, a_i}$ and Beauville–Laszlo coweights $\mu^{(i)} \in \mathbb{Z}^r$ ($|\mu^{(i)}| = \sum_{l=1}^r \mu^{(i)}_l =: k_i$);
2. Archimedean twistor bundles $\{\mathcal{E}_{v, \mathrm{tw}}\}_{v \in M_K^\infty}$ of rank $r$ on $\mathcal{T}_v$ (with Simpson slopes $\lambda_{v, 1}, \dots, \lambda_{v, r} \in \frac{1}{2}\mathbb{Z}$ for $v$ real, $\mathbb{Z}$ for $v$ complex) equipped with Hermitian-twistor identification on $E_0 \otimes_{\mathcal{O}_K} K_v$ shifted at radial intercepts $\tau_v(\alpha_i, a_i)$ by weight $k_i a_i \tau_v(\alpha_i, a_i) = k_i \log|\alpha_i|_v$;
3. Satisfying the **Global Arakelov–Twistor Degree Identity**:
   $$\widehat{\deg}_{\mathrm{abs}}(\mathcal{S}) \;:=\; \widehat{\deg}_{\mathrm{fin}}(E_0, \eta|_{Q=0}) \;-\; \sum_{v \in M_K^\infty} d_v \left( \sum_{l=1}^r \lambda_{v, l} + \sum_{i=1}^m k_i a_i \tau_v(\alpha_i, a_i) \right),$$
   under which principal dipole modifications $(\eta \mapsto (Q^a - \alpha)^k \eta)$ leave $\widehat{\deg}_{\mathrm{abs}}(\mathcal{S})$ **strictly invariant** by the Artin–Whapples product formula $\sum_{\mathfrak{p}} v_{\mathfrak{p}}(\alpha)\log N(\mathfrak{p}) - \sum_{v \mid \infty} d_v \log|\alpha|_v = 0$, and the diagonal **Tate object** $\mathbf{1}(w)$ (Frobenius eigenvalue $q_{\mathfrak{p}}^{-w/2}$, twistor slope $\lambda_v = -w/2$ or $+w/2$ under dual normalization) is canonically separated from finite leg degree.
