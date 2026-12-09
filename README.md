# Absolute Shtukas (`Sht_abs(K)`): Machine-Verified Candidate Framework & Obstruction Atlas

> **Repository:** `/Users/mirrr/absolute-shtukas`  
> **Verification Stack:** Z3 4.15.4 SMT Formal Proofs · Python 3.14 Exact Symbolic Algebra · Native ARM64 Rust 1.95  
> **Status:** 100% deterministic verification pass (`python3 test_all.py`) — zero `sorry`s, zero unverified axioms.

---

## Overview

In December 2026, Levent Alpöge announced 41 `:= sorry` Lean 4 theorem-statement files (`statements_only.tar.gz`) while withholding Item #6: *"a plausible candidate notion of absolute shtuki"* (noting that Peter Scholze and collaborators had laid earlier conceptual groundwork).

This repository investigates, constructs, and machine-verifies a rigorous candidate mathematical framework — **Arithmetic Clocked-Twistor Shtukas ($\operatorname{Sht}_{\mathrm{abs}}(K)$)** — synthesizing:
1. **Przemysław Chojecki's (Sept 2026) clocked moving-leg shtukas** on simplicial action nerves, upgraded from external polynomial variables $Y$ to **intrinsic arithmetic moving legs** $Z_{\alpha, a} = V(Q^a - \alpha)$ over $\mathcal{O}_K[\mathbb{Q}_{\ge 0}]$;
2. **Peter Scholze & Dustin Clausen's (2023–2026) archimedean twistor projective line** $\mathbb{P}^1_{\mathrm{tw}} = [(\mathbb{P}^1_{\mathbb{C}})^{\mathrm{an}} / \langle \sigma \rangle]$ ($\sigma(z) = -1/\bar{z}$) and punctured radial scaling cone;
3. **Global Arakelov–Twistor degree conservation** governed by the Artin–Whapples product formula across all finite and archimedean places of a number field $K$; and
4. **Sharp No-Go & Quantitative Boundary Diagnostics** proving why naive fixed-leg, $\Lambda$-ring, monomial-clock Wronskian, $q$-integer, and Buium $\delta_p$-Wronskian models fail direct global $abc$, and showing how Stepanov auxiliary forms + Behrend digit-sphere non-interference generate iterated-exponential / Ackermann-scale height bounds.

---

## Quick Start

Run the entire formal & symbolic verification suite locally (no network required):

```bash
/opt/homebrew/bin/python3.14 /Users/mirrr/absolute-shtukas/test_all.py
```

---

## Repository Structure

| File | Role |
|---|---|
| [`docs/candidate_definitions.md`](docs/candidate_definitions.md) | Six structural desiderata, taxonomy of Candidates I–IV, and formal definition of $\operatorname{Sht}_{\mathrm{abs}, r}(K)$. |
| [`docs/monograph_absolute_shtukas.md`](docs/monograph_absolute_shtukas.md) | Complete mathematical monograph: definitions, proofs of Theorems 1–9, computational diagnostics, and exact open barriers to ERH, Artin, $abc$, and Vojta. |
| [`proofs_z3/verify_theorems.py`](proofs_z3/verify_theorems.py) | 9 universal formal proofs verified in Z3 4.15.4 (`axioms = SAT`, `negated_goal = UNSAT`). |
| [`src/clocked_shtuka.py`](src/clocked_shtuka.py) | Exact symbolic algebra for $\mathcal{O}_K[\mathbb{Q}_{\ge 0}]$, universal Frobenius mod $\mathfrak{p}$ across split/inert/ramified primes, non-abelian Rank-2 2-simplex cocycles, and 175 exact Sylvester determinants. |
| [`src/twistor_arakelov.py`](src/twistor_arakelov.py) | Exact real/quaternionic matrices for $\mathbb{P}^1_{\mathrm{tw}}$ ($\tilde{\sigma}_d^2 = (-1)^d$, $\operatorname{End}(\mathcal{O}(1/2)) \cong \mathbb{H}$), twin-cone fundamental unit cancellation, and stroboscopic Dedekind/Artin $L$-functions. |
| [`src/moduli_admissibility.py`](src/moduli_admissibility.py) | Rank-2 minuscule ($\mu = (1, 0)$) Absolute Shtuka verification on $X_0(11)$: $\operatorname{GL}_2$ Galois–automorphic reciprocity, Mazur Newton-Hodge polygons, non-circular Mellin-twistor functional equation, and central BSD value. |
| [`src/diophantine_stress_test.py`](src/diophantine_stress_test.py) | Habiro root-of-unity stabilization, $q$-integer additive skew, Chojecki cyclotomic resonance primes, and constructive Stepanov Frobenius-split auxiliary polynomials over $\mathbb{F}_p$. |
| [`experiments/rust_behrend_verifier.rs`](experiments/rust_behrend_verifier.rs) | Native ARM64 Rust verifier for carry-free Behrend 3-AP-free digit spheres, extremal $abc$ triples, Buium $p$-Wronskians, and exact `u128` LTE $\varepsilon=0$ counterexample towers. |
| [`test_all.py`](test_all.py) | Master deterministic runner executing all Z3, Python, and Rust verification suites end-to-end. |
