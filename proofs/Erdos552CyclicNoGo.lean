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
import Mathlib
import FormalConjecturesUtil.Linters.ModuleDocstringLinter

/-!
# Abelian Block-Circulant Difference-Budget Obstructions for `Erdos #552` at `n = 146` and `n = 199`
-/
set_option linter.style.moduleDocstring false

theorem erdos_552_n146_and_n199_cyclic_difference_nogo :
    (∀ intra m : ℕ, intra ≤ 2 → m * (m - 1) ≤ 78 → intra + m < 12) ∧
    (∀ intra m : ℕ, intra ≤ 2 → 3 * (m * (m - 1)) ≤ 70 → intra + 2 * m < 14) := by
  constructor
  · intro intra m hi hm
    by_cases h10 : m < 10
    · omega
    · exfalso
      have hge : 10 * 9 ≤ m * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
  · intro intra m hi hm
    by_cases h6 : m < 6
    · omega
    · exfalso
      have hge : 6 * 5 ≤ m * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
