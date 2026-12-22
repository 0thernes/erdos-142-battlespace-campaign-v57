# Erdős #142 Battlespace Campaign v57 (`erdos-142-battlespace-campaign-v57`)

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art` · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, WA, USA  
**Toolchain:** Zero-Mathlib Lean `4.36.0` (`autoImplicit = false`, `relaxedAutoImplicit = false`, `warningAsError = true`)  
**Scope:** 11 core Lean modules · **277 machine-checked theorems** · **8,087 lines** · **0 `sorry`** · **0 `admit`** · **0 `native_decide`** · **0 custom axioms** · independently verified by `lake env leanchecker --fresh Campaign` + 12-trap `OP-20` Autonomous Falsifier (`scripts/autonomous_falsifier_loop.py`).

## Headline Machine-Checked Results

| Front / ID | Module | Class | Key Machine-Checked Result |
|---|---|---|---|
| **B01** | `Campaign/B01CompositeTorsion.lean` | **A (Unconditional)** | Unconditional exponential decay on $(\mathbb{Z}/6\mathbb{Z})^n$ for proper 4-, 5-, and 6-AP-free sets (`|A| ≤ 3^n + √3 · 5.75^n`); universal $(\mathbb{Z}/(3m)\mathbb{Z})^n$ 3-AP exponential decay; exact $(\mathbb{Z}/4\mathbb{Z})^n \to (\mathbb{Z}/8\mathbb{Z})^n$ proper 4-AP coset transfer (importing Karam Dec 2026 `arXiv:2612.27199`). |
| **M03** | `Campaign/M03AllPrimeCore.lean` | **A + C** | All-prime $p \ge 3$ paired-grid merge, bilinear shear interpolation, sign-detector margin, $K=64$ fourth-power potential drop, endpoint slice partition, exact quadratic 3rd-difference forced-closure obstruction, and guarded non-vacuous Round-2+ conditional reduction (`REDUCTION_ONLY`). |
| **B12** | `Campaign/B12ExtremalDesert.lean` | **B (Exact Pure-Kernel)** | **Exact $r_4(\mathbb{F}_5^2) = 11$** (`AGL(2,5)` + 1,484-node pure-kernel cert); **Exact $r_3(\mathrm{Heis}_3(\mathbb{F}_3)) = 9$** (`Aut(Heis_3(F_3))` + 1,811-node cert); verified lower witnesses $r_4^{\text{proper}}((\mathbb{Z}/6\mathbb{Z})^2) \ge 17$ (exact $=17$ via exhaustive Python BnB, 56,989 nodes), $r_4^{\text{proper}}((\mathbb{Z}/8\mathbb{Z})^2) \ge 28$, $r_5(\mathbb{F}_7^2) \ge 22$, $r_4(\mathbb{F}_5^3) \ge 42$, $r_4(\mathrm{Heis}_3(\mathbb{F}_5)) \ge 42$, $r_5(\mathbb{F}_7^3) \ge 107$. |
| **B19 / OP-14B** | `Campaign/B19TensorRankF7.lean` | **A (Unconditional)** | Exact $\mathbb{F}_7$ cubic depolarization, order-3 $\operatorname{prank} = \operatorname{srank}$, exact all-prime diagonal 3-tensor bias $(2p-1)^r / p^{2r}$, $\operatorname{arank}/\operatorname{prank} < 7/10$ over $\mathbb{F}_7^r$, and $\mathbb{F}_5$ vs $\mathbb{F}_7$ cubic Gauss sum dichotomy. |
| **B03 / B07 / OP-15B** | `Campaign/B03B07NilBohrWrap.lean` | **A (Unconditional)** | Sharp universal no-wrap threshold $P \ge 2N-1$ (infinite sharpness family at $P = 2N-3$), 2-step nil-Bohr carry cocycle & safe-interior zero-wrap theorem, Bohr boundary-wrap bound $\le 3s$, and wrap-absorbed density halting. |
| **B11 / OP-06** | `Campaign/B11OAI26RateSeparation.lean` | **A + D** | Universal asymptotic double-log vs single-log quasipolynomial rate separation (`(C · (log₂ log₂ N)^E)^q < log₂ N`), exact `[OAI26]` $\beta \in (1/4,1) \implies \eta \in (0,3)$ bounds, paired with 5-point AST-safe audit of `[OAI26]` Family 159 (`4,774` files, `4,136` in `Conclusions.lean` cone, `39/39` `FixedDensity/` in cone, `0` forbidden tokens, `55` double-log / `0` single-log hits). |
| **B04 / B06 / B16 / B17 / B20 / B21** | `Campaign/B04B16B17B20B21Bounds.lean` | **A + B** | Exact asymmetric 4-set `L²`-anchor decoupling (`>2.6×` witness), Behrend deg-2 & Rankin deg-4 shell AP-freeness, actively coupled Varnavides halting, `‖ν‖_∞`-free `L²`-majorant transference + unbounded-spike family, Host–Kra $Z_1 \subsetneq Z_2 \subsetneq Z_3$ separation, Rényi-2 collision inequality & $\mathbb{F}_5$ Legendre $U^2$-entropy blindness. |
| **13 Retargeted Modules** | `Campaign/Retarget13Modules.lean` | **A + B** | Sharpened, non-vacuous retargetings of ALL 13 previously refuted Iteration 1–136 modules (`M023`, `M031`, `M033`, `M044`, `M049` [5-prime Ruzsa $k=5$ family `{23,29,31,37,41}`], `M065–M067`, `M074`, `M082` [**EXACT Erdős #160 $h(12)=3$ and non-packing obstruction $h(13)=4$** via 117-node pure-kernel refutation + 4-colorings $N=13..22$], `M086`, `M087`, `M099`). |
| **OP-10 / OP-11 / OP-12 / B05** | `Campaign/OP10to12EffectiveReductions.lean` | **A + C** | Unconditional effective Meshulam–Roth halting (explicit $n_0$), explicit `B05`-tracked `REDUCTION_ONLY` reductions for Gowers 98 (`OP-10`), Gowers 01 (`OP-11`), and Green–Tao 17 (`OP-12`), plus unconditional single-log vs double-log crossover. |
| **S1–S5 / OP-21** | `Campaign/S1toS5AndOP21Horizon.lean` | **A + B** | 3D-corner-to-4-AP lift & CFL 4-NOF bound, **exact $c_3(\mathbb{Z}/2\mathbb{Z}) = 6$**, Integer PFR torsion separation, PET quadratic differencing & **exact $r_{\mathrm{sq}}(\mathbb{Z}/5\mathbb{Z}) = 2$**, Behrend–KM exponent duality, and **unconditional all-$s$ Gowers $U^s \le U^{s+1}$ monotonicity tower** for every $s \ge 1$! |

## Honest Boundaries (What Is NOT Claimed)

See [`LIMITATIONS.md`](LIMITATIONS.md) and [`CLAIMS.md`](CLAIMS.md). **Erdős Problem #142 (\$10,000)**, unconditional integer quasipolynomial $r_4(N)$ beating Green–Tao (2017), unconditional $r_k(N)$ ($k \ge 5$) beating Leng–Sah–Sawhney (2024), Round-2+ unconditional $r_4(\mathbb{F}_p^n)$, unconditional polynomial $U^4$ inverse, and full Integer PFR remain **explicitly OPEN**.

## Quick Verification

```bash
python3 scripts/autonomous_falsifier_loop.py
```

This runs all 12 independent mathematical traps, AST-safe hygiene checks, `lake build Campaign`, `lake env lean VerifyAxioms.lean` (verifying strictly `[propext, Classical.choice, Quot.sound]`), `lake env leanchecker --fresh Campaign`, and a live negative tamper control.

## Frozen Paper & Preprint Package

- Frozen PDF: [`dist/Donahue_2026_erdos142_battlespace_campaign_v57.pdf`](dist/Donahue_2026_erdos142_battlespace_campaign_v57.pdf)
- Clean-room arXiv tarball: [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- SHA-256 manifest: [`SHA256SUMS`](SHA256SUMS)
