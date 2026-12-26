# Pure-Kernel Lean 4 Proofs & `ER(13)` Polarity Puncture Dichotomy for Erdos Problem #552 (`n = 146, 199`)

**Author:** Bob Stolzberg  
**Toolchain:** Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, `google-deepmind/formal-conjectures` `b82068059201485513dab40429d151705e3ba299`  
**Claim Level:** Verified partial structural & obstruction results (`Erdos #552` and exact $R(C_4, K_{1,146})$ remain open).

## Overview

Erdos Problem #552 ([erdosproblems.com/552](https://www.erdosproblems.com/552); Burr, Erdos, Faudree, Rousseau, and Schelp 1989) asks for the star-$C_4$ Ramsey number $R(C_4, K_{1,n})$. Parsons (1975) proved $R(C_4, K_{1,n}) \le n + \lceil\sqrt{n}\rceil + 1$ for $n \ge 2$, with equality at $n = q^2$ and $q^2 + 1$ for prime powers $q$ via the $(q^2 + q + 1)$-vertex Erdos-Renyi polarity graph $ER(q)$ over $PG(2, q)$.

At even $m = 12$, **$n = m^2 + 2 = 146 = 13^2 - 13 - 10$** sits outside Zhang-Chen-Cheng's settled $q^2 - q - t$ ($t \le 6$) range and even-$\lfloor\sqrt{q}\rfloor$ power-of-two families. By Boza's even-$m$ parity bound ($159 \times 13 = 2067$ is odd), $R(C_4, K_{1,146}) \le 159$ (one below Parsons' general bound $160$), so determining whether $R(C_4, K_{1,146}) = 159$ reduces to deciding whether a $158$-vertex $C_4$-free graph with minimum degree $\delta(G) \ge 12$ exists.

This repository provides three pure-kernel Lean 4 theorems (`0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, second-kernel verified in `leanchecker --fresh` and Rust `Nanoda 0.4.33`) plus an independent C++17 exhaustive verifier isolating the exact projective-puncture and Abelian-lift barriers at $n = 146$ and $n = 199$:

1. **`proofs/Erdos552Er13PunctureDeficitFour.lean` (`erdos_552_n146_er13_puncture_deficit_four`):**
   - Formalizes projective cross-product uniqueness (`unique_common_polar_neighbor`) over $PG(2, 13)$ (`ZMod 13 x ZMod 13 x ZMod 13`), proving directly against `FormalConjectures.ErdosProblems.«552»` that the $158$-vertex punctured polarity graph (`25` points removed from $ER(13)$) is **strictly $C_4$-free across all $\binom{158}{2}$ vertex pairs**, has `955` edges ($\sum d_G(u) = 1,910$), minimum degree $\ge 11$, and total degree-12 deficit equal to `8` half-edges (`4` missing edges).
2. **`proofs/Erdos552Er13TangentSecantPuncture.lean` (`erdos_552_er13_tangent_secant_four_edge_deficit`):**
   - Independently certifies via pure-kernel bitmask traversal (`1`-axiom `[propext]`) that all `183` vertices (`16,653` pairs) of $ER(13)$ are $C_4$-free and verifies the `25`-vertex Conic-Tangent-Secant deletion (`a_0 \cup a_0^\perp` plus `11` points of a secant polar line $p_1^\perp$).
3. **`proofs/Erdos552CyclicNoGo.lean` (`erdos_552_n146_and_n199_cyclic_difference_nogo`) & `controls/NegativeControls552.lean`:**
   - Proves why 2-orbit ($\mathbb{Z}_{79}$, $V = 158$) and 3-orbit ($\mathbb{Z}_{71}$, $V = 213$, $n = 199$) Abelian block-circulant graphs cannot reach required minimum degree $\delta = 12$ (resp. $\delta = 14$) without creating automatic commutative 4-cycles (`(x + a) + b = (x + b) + a` caps intra-orbit symmetric degree at `intra <= 2`, leaving `intra + m < 12` when $m(m-1) \le 78$, and `intra + 2m < 14` when $3m(m-1) \le 70$).
4. **`cpp/erdos552_er13_dichotomy_verifier.cpp` (`28` vs. `48` $C_4$-Pair Projective Basin Dichotomy):**
   - Exhaustively proves from scratch why **Conic-Tangent-Secant** punctures (`4` missing edges = `8` half-edges) have an unbreakable global floor of **`c4_pairs = 64` unstripped / `48` `(>12, >12)`-stripped (`24` $C_4$s)** across all `6,930` canonical padding matchings (`1,261,260` orbit states), whereas **Secant-Secant** punctures (`2` missing edges = `4` half-edges, deleting a non-absolute secant pole $p_0 \cup L_{p_0}$ plus `10` zero-conic-cost points on $M_q$) halve the missing-edge burden and drop the floor to **`c4_pairs = 32` unstripped / `28` stripped (`14` $C_4$s)**.

## One-Command Verification

```bash
chmod +x scripts/setup_and_verify.sh
./scripts/setup_and_verify.sh
```

`setup_and_verify.sh` verifies `SHA256SUMS.txt`, compiles and runs `erdos552_er13_dichotomy_verifier --self-test` (including 4 planted negative controls), scans `proofs/*.lean` for `0` `sorry` / `0` `native_decide`, compiles all 4 Lean modules sequentially against pinned `google-deepmind/formal-conjectures` (`b8206805`), audits `#print axioms`, runs `lake exe leanchecker --fresh`, and confirms a planted false Lean theorem is rejected by the kernel.
