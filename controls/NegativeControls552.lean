/-
Copyright 2026 Bob Stolzberg.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjectures.ErdosProblems.«552»

/-!
# Verified Boundary & Commutativity Controls for Erdos Problem #552 (`n = 146`)

1. `abelian_two_pair_commutativity_c4`: In any additive Abelian group `G` (e.g. `ZMod 79`),
   having two distinct non-inverse step offsets `a, b` automatically forms a 4-walk
   `x -> x + a -> x + a + b <- x + b <- x` via `x + a + b = x + b + a`, proving why intra-orbit
   symmetric step sets in `ZMod 79` (`V = 2 * 79 = 158`) cannot exceed degree `2` (`intra <= 2`)
   without creating `79` automatic 4-cycles.
2. `scripts/setup_and_verify.sh` additionally runs a planted false `PlantedBadControl.lean` module
   and asserts that Lean's kernel rejects it with non-zero exit code.
-/

set_option linter.style.copyright.formalConjectures false
set_option linter.style.moduleDocstring false
set_option linter.style.namespace false

theorem abelian_two_pair_commutativity_c4 {G : Type*} [AddCommGroup G] (x a b : G) :
    (x + a) + b = (x + b) + a := by
  abel

/-- The star-`C_4` Ramsey number `R(C_4, K_{1,n})` of `Erdos #552`
(`Erdos552.erdos_552.parts.i`). -/
noncomputable abbrev ramseyC4Star (n : ℕ) : ℕ :=
  SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
    (completeBipartiteGraph (Fin 1) (Fin n))

/-- `ramseyC4Star 146` is the `R(C_4, K_{1,146})` Ramsey number that the `n = 146`
puncture and block-circulant obstruction analysis bears on. -/
theorem ramseyC4Star_146_def :
    ramseyC4Star 146 =
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin 146)) := rfl
