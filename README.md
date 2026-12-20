# Order-Free Accumulator Contracts, Lowered 16-Point Circle-FFT Kernels, and Bucket-Exact Bridges in Pure Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25443876.svg)](https://doi.org/10.5281/zenodo.25443876)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-1B3B6F.svg)](lean-toolchain)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.0.0` (December 20, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25443876`](https://doi.org/10.5281/zenodo.25443876) (Concept DOI: [`10.5281/zenodo.25443875`](https://doi.org/10.5281/zenodo.25443875))  
**Paper:** [`paper/main.pdf`](paper/main.pdf)  
**Companion Circle-FFT Base:** [`parametric-circle-ntt-fft-lean4`](https://doi.org/10.5281/zenodo.25440585)  
**Scope & Non-Claims:** Self-contained pure-`Init` `Lean 4.37.0` formalization (`29` library modules + `100%`-coverage `Audit.lean`, zero `Mathlib`, zero `sorry`, zero `native_decide`, dual-ISA `x86_64` + `aarch64` `leanchecker --fresh` + `7/7` mutant-audited per layer). Strictly scoped to the lab-defined lowered kernel, lab-defined circle FFT, and lab-defined accumulator model — **no claim is made about vendor FP4/IMMA/tensor-core hardware behaviour, hardware throughput, Circle-STARK/FRI protocols, Stwo, or any external library**. **Priority is unassessed.**

---

## Certified Layers (Dual-ISA `x86_64 == aarch64`, `0` Nonstandard Axioms)

1. **Lowered 16-Point Circle-FFT Layer (`pp.all` freeze `f8a6e4a4…`, `7/7` mutants):** For every $n \le 29$, computing every circle-FFT fold through the lowered 16-point limb kernel equals the gated circle FFT on canonical inputs (`cFFTL_eq`, `fftStdL_inv`, `fftStdL_left`) with load-bearing range bounds (`circle_kernel_ranges`).
2. **Order-Free Accumulator Contract Layer (`pp.all` freeze `193b90ba…`, `7/7` mutants):** Any binary summation tree whose every node applies its own rounding function that is the identity on $[-B, B]$ evaluates the leaf sum exactly whenever every leaf lies in $[-M, M]$ and $M \cdot L \le B$ (`acc_exact`), transferring directly to the lowered 16-point kernel (`lowered_acc_eq_base`, `lowered_acc_exact`) with sharp counterexample `acc_spot` ($B = 2^8$ exact at $K = 16$; $B = 2^7$ fails).
3. **Bucket-Exact Bridge Layer + Unmodified `Field.lean` (`pp.all` freeze `17417a34…`, `7/7` mutants):** Replaces sequential `Exact24` accumulation in `Exact.exact_mod` / `Exact.execute` with an order-free identity window $[-10{,}616{,}832, 10{,}616{,}832]$ (`tree_raw`, `exact24_contract`, `exact_modT`, `executeT`) plus window corollaries (`r13_exact`, `r256_exact_4/_3/_1`, `crt_exact`) and sharp closed check `r13_spot` ($B = 1{,}179{,}648$ exact; $B = 1{,}179{,}647$ fails).

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
lake build
```
