# Pure-Kernel Lean 4 Proofs & `ER(13)` Polarity Puncture Analysis for Erdos Problem #552 (`n = 146, 199`)

**Author:** Bob Stolzberg  
**Toolchain:** Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, `google-deepmind/formal-conjectures` `b82068059201485513dab40429d151705e3ba299`  
**Claim Level:** Verified partial structural & obstruction results (`Erdos #552`, exact `R(C_4, K_{1,146})`, and the asymptotic question remain open).

## Overview

Erdos Problem #552 ([erdosproblems.com/552](https://www.erdosproblems.com/552); Burr, Erdos, Faudree, Rousseau, and Schelp 1989) asks for the star-$C_4$ Ramsey number $R(C_4, K_{1,n})$. Parsons (1975) proved $R(C_4, K_{1,n}) \le n + \lceil\sqrt{n}\rceil + 1$ for $n \ge 2$, with equality at $n = q^2$ and $q^2 + 1$ for prime powers $q$ via the $(q^2 + q + 1)$-vertex Erdos-Renyi polarity graph $ER(q)$ over $PG(2, q)$.

At even $m = 12$, **$n = m^2 + 2 = 146 = 13^2 - 13 - 10$** sits outside Zhang-Chen-Cheng's settled $q^2 - q - t$ ($t \le 6$) range and even-$\lfloor\sqrt{q}\rfloor$ power-of-two families. By Boza's even-$m$ parity bound ($159 \times 13 = 2067$ is odd), $R(C_4, K_{1,146}) \le 159$ (one below Parsons' general bound $160$), so determining whether $R(C_4, K_{1,146}) = 159$ reduces to deciding whether a $158$-vertex $C_4$-free graph with minimum degree $\delta(G) \ge 12$ exists.

In Lean, `controls/NegativeControls552.lean` defines `ramseyC4Star n := SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))`, so `ramseyC4Star 146` is precisely the $R(C_4, K_{1,146})$ value of `Erdos552.erdos_552.parts.i`. A $158$-vertex $C_4$-free lower-bound witness for `158 < ramseyC4Star 146` needs minimum degree at least $12$ (otherwise its complement contains a star $K_{1,146}$). **The explicit $158$-vertex punctured polarity graph in this repository has minimum degree $11$ (degree histogram $\{11: 8, 12: 128, 13: 22\}$), so it is not a lower-bound witness for $R(C_4, K_{1,146}) \ge 159$;** it records the $4$-missing-edge obstruction instead.

This repository provides pure-kernel Lean 4 theorems (`0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, module-level kernel replay via `lake env leanchecker`) plus an independent C++17 verifier isolating the projective-puncture and Abelian-lift barriers at $n = 146$ and $n = 199$:

1. **`proofs/Erdos552Er13PunctureDeficitFour.lean` (`erdos_552_n146_er13_puncture_deficit_four`, `erdos_552_surv158_degree_histogram`, `erdos_552_surv158_degree_histogram_summary`):**
   - Formalizes projective cross-product uniqueness (`unique_common_polar_neighbor`) over $PG(2, 13)$ (`ZMod 13 x ZMod 13 x ZMod 13`), proving directly against `FormalConjectures.ErdosProblems.«552»` that the $158$-vertex punctured polarity graph (`25` points removed from $ER(13)$) is **strictly $C_4$-free across all $\binom{158}{2}$ vertex pairs**, has `955` edges ($\sum d_G(u) = 1,910$), and has degree histogram **`{11: 8, 12: 128, 13: 22}`**: minimum degree `11` (not `12`), truncated deficit below degree `12` equal to `8` half-edges (`4` missing edges), and `22` vertices of degree `13` carrying a `+22` surplus that is invisible to the truncated deficit.
2. **`proofs/Erdos552Er13TangentSecantPuncture.lean` (`erdos_552_er13_tangent_secant_four_edge_deficit`):**
   - Independently certifies via pure-kernel bitmask traversal (`1`-axiom `[propext]`) that all `183` vertices (`16,653` pairs) of $ER(13)$ are $C_4$-free and verifies the `25`-vertex Conic-Tangent-Secant deletion (`a_0 \cup a_0^\perp` plus `11` points of a secant polar line $p_1^\perp$).
3. **`proofs/Erdos552CyclicNoGo.lean`** (`abelian_two_step_four_cycle`, `intra_card_le_two`, `cross_diff_eq_or_c4`, `cross_card_le_nine`, `erdos_552_two_orbit_circulant_no_min_degree_twelve`, `erdos_552_n146_and_n199_cyclic_difference_nogo`) **& `controls/NegativeControls552.lean` (`ramseyC4Star`, `ramseyC4Star_146_def`):**
   - Proves the graph-theoretic commutative obstruction: in an Abelian step graph, two distinct non-inverse step offsets `a, b` create the commutative `4`-cycle `0 - a - a+b - b - 0` (a `SimpleGraph.cycleGraph 4` copy). For a `ZMod 79`-block-circulant graph on `ZMod 79 x Fin 2` (`158` vertices), $C_4$-freeness caps the in-orbit difference set at `2` (`intra <= 2`) and forces the off-orbit difference set to satisfy `m * (m - 1) <= 78` (a Sidon difference budget, so `m <= 9`). Therefore no such graph is both $C_4$-free and of minimum degree `>= 12` (degree `<= 2 + 9 = 11`). The pure arithmetic `n = 199` (`3 * 71 = 213` vertices, `intra + 2m < 14`) version is stated as the second conjunct of `erdos_552_n146_and_n199_cyclic_difference_nogo`.
4. **`cpp/erdos552_er13_dichotomy_verifier.cpp`:**
   - **Conic-Tangent-Secant** (`4` missing edges = `8` half-edges): exhaustively enumerates all `66 x 105 = 6,930` canonical padding matchings on the fixed `(a0, p1)` geometry (with `1,575` valid 4-edge paddings passing the degree filter) and reports an exact minimum unstripped value of **`c4_pairs = 64`** (`32` $C_4$s). The value after `greedy_strip_surplus_over12` is **`48`**; this stripped number comes from a deterministic greedy surplus-edge peeling and is **not a proven minimum**.
   - **Secant-Secant** (`2` missing edges = `4` half-edges): exhaustively scans all qualifying Secant-Secant puncture configurations and their `2`-edge pairings (`9,828` matchings), reporting an exact minimum unstripped value of **`c4_pairs = 32`** (`16` $C_4$s) and a greedy-peeled value of **`28`** (greedy heuristic, **not a proven minimum**).

## One-Command Verification

```bash
chmod +x scripts/setup_and_verify.sh
./scripts/setup_and_verify.sh
```

`setup_and_verify.sh` verifies `SHA256SUMS.txt`, compiles and runs `erdos552_er13_dichotomy_verifier --self-test` (including 4 planted negative controls), scans `proofs/*.lean` for `0` `sorry` / `0` `native_decide`, builds all 4 Lean modules sequentially against pinned `google-deepmind/formal-conjectures` (`b8206805`), audits `#print axioms`, runs a module-level kernel replay with `lake env leanchecker` (fails closed on error; `--fresh` is intentionally not used because it replays the full transitive Mathlib closure), and confirms a planted false Lean theorem is rejected by the kernel.
