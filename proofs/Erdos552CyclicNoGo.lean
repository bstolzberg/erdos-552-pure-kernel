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

This file contains graph-theoretic obstruction lemmas for the two-orbit
`ZMod 79 x Fin 2` (`2 * 79 = 158` vertices, `n = 146`) Abelian block-circulant family, together
with the pure arithmetic difference-budget inequalities used for the `n = 146` and `n = 199`
(`3 * 71 = 213` vertices) degree budgets.

The main graph theorem is `erdos_552_two_orbit_circulant_no_min_degree_twelve`: no
`ZMod 79`-block-circulant graph on `158` vertices is both `C_4`-free and of minimum degree `>= 12`.
The mechanism is the commutative `4`-cycle `0 - a - a + b - b - 0`: two distinct non-inverse
in-orbit step offsets force a `cycleGraph 4` copy, and `C_4`-freeness of the off-orbit
differences forces a Sidon difference budget `m * (m - 1) <= 78`, hence `m <= 9`.
-/
set_option linter.style.moduleDocstring false

open SimpleGraph

namespace Erdos552Cyclic

/-- The translation-invariant Cayley graph on an additive abelian group whose edges are the
nonzero steps in a step set `S`, taken together with their inverses. -/
def stepGraph (A : Type*) [AddCommGroup A] (S : Set A) : SimpleGraph A :=
  SimpleGraph.fromRel (fun x y => y - x ∈ S)

theorem stepGraph_adj {A : Type*} [AddCommGroup A] (S : Set A) (x y : A) :
    (stepGraph A S).Adj x y ↔ x ≠ y ∧ (y - x ∈ S ∨ x - y ∈ S) := Iff.rfl

/-- Two distinct non-inverse step offsets `a, b` in an Abelian step graph automatically form the
commutative 4-cycle `0 - a - a+b - b - 0`, i.e. a copy of `SimpleGraph.cycleGraph 4`. -/
theorem abelian_two_step_four_cycle {A : Type*} [AddCommGroup A] (S : Set A) (a b : A)
    (haS : a ∈ S) (hbS : b ∈ S) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (hsum : a + b ≠ 0) :
    (SimpleGraph.cycleGraph 4) ⊑ stepGraph A S := by
  let f : Fin 4 → A := ![0, a, a + b, b]
  have h0a : (0 : A) ≠ a := Ne.symm ha0
  have h0ab : (0 : A) ≠ a + b := Ne.symm hsum
  have h0b : (0 : A) ≠ b := Ne.symm hb0
  have haab : a ≠ a + b := by
    intro h
    have h2 : a + 0 = a + b := by rw [add_zero]; exact h
    exact hb0 (add_left_cancel h2).symm
  have hbab : b ≠ a + b := by
    intro h
    have h2 : b + 0 = b + a := by rw [add_zero, add_comm]; exact h
    exact ha0 (add_left_cancel h2).symm
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij ha0
      | exact absurd hij hb0
      | exact absurd hij hsum
      | exact absurd hij hab
      | exact absurd hij.symm ha0
      | exact absurd hij.symm hb0
      | exact absurd hij.symm hsum
      | exact absurd hij.symm hab
  have hadj : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
      (stepGraph A S).Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, SimpleGraph.cycleGraph] at hij ⊢
    all_goals try (exfalso; exact absurd hij (by decide))
    · exact ⟨h0a, Or.inl (by simpa using haS)⟩
    · exact ⟨h0b, Or.inl (by simpa using hbS)⟩
    · exact ⟨ha0, Or.inr (by simpa using haS)⟩
    · exact ⟨haab, Or.inl (by simpa using hbS)⟩
    · exact ⟨haab.symm, Or.inr (by simpa using hbS)⟩
    · exact ⟨hbab.symm, Or.inr (by simpa using haS)⟩
    · exact ⟨hb0, Or.inr (by simpa using hbS)⟩
    · exact ⟨hbab, Or.inl (by simpa using haS)⟩
  exact ⟨⟨⟨f, fun {i j} h => hadj i j h⟩, hinj⟩⟩

/-! ## Two-orbit block-circulant obstruction on `ZMod 79 × Fin 2` (`158` vertices) -/

/-- A graph on `ZMod 79 × Fin 2` is block-translation-invariant (block-circulant) if
translations in the cyclic coordinate preserve adjacency. -/
def IsBlockCirculant2 (G : SimpleGraph (ZMod 79 × Fin 2)) : Prop :=
  ∀ (t x y : ZMod 79) (i j : Fin 2), G.Adj (x + t, i) (y + t, j) ↔ G.Adj (x, i) (y, j)

/-- The difference set `diffSet G i j`: cyclic offsets `d` for which `(0, i)` is adjacent to
`(d, j)` in `G`. -/
noncomputable def diffSet (G : SimpleGraph (ZMod 79 × Fin 2)) (i j : Fin 2) :
    Finset (ZMod 79) := by
  classical
  exact Finset.univ.filter (fun d => G.Adj (0, i) (d, j))

lemma mem_diffSet {G : SimpleGraph (ZMod 79 × Fin 2)} {i j : Fin 2} {d : ZMod 79} :
    d ∈ diffSet G i j ↔ G.Adj (0, i) (d, j) := by
  classical
  simp [diffSet]

lemma adj_iff_diff {G : SimpleGraph (ZMod 79 × Fin 2)} (ht : IsBlockCirculant2 G)
    {x y : ZMod 79} {i j : Fin 2} :
    G.Adj (x, i) (y, j) ↔ y - x ∈ diffSet G i j := by
  rw [mem_diffSet]
  have h := ht (-x) x y i j
  have hx : x + -x = 0 := by abel
  have hy : y + -x = y - x := by abel
  rw [hx, hy] at h
  exact h.symm

lemma diffSet_symm {G : SimpleGraph (ZMod 79 × Fin 2)} (ht : IsBlockCirculant2 G)
    {i j : Fin 2} {d : ZMod 79} (hd : d ∈ diffSet G i j) : -d ∈ diffSet G j i := by
  rw [mem_diffSet] at hd ⊢
  have h2 : G.Adj (d, j) (0, i) := hd.symm
  have h := (ht (-d) d 0 j i).mpr h2
  have h1 : d + -d = 0 := by abel
  have h3 : (0 : ZMod 79) + -d = -d := by abel
  rw [h1, h3] at h
  exact h

lemma zero_not_mem_diffSet {G : SimpleGraph (ZMod 79 × Fin 2)} (i : Fin 2) :
    (0 : ZMod 79) ∉ diffSet G i i := by
  rw [mem_diffSet]
  exact G.loopless.irrefl (0, i)

lemma mem_diffSet_ne_zero {G : SimpleGraph (ZMod 79 × Fin 2)} {i : Fin 2} {d : ZMod 79}
    (hd : d ∈ diffSet G i i) : d ≠ 0 := by
  intro h
  rw [h] at hd
  exact zero_not_mem_diffSet i hd

lemma neg_ne_self_zmod79 {a : ZMod 79} (ha : a ≠ 0) : a ≠ -a := by
  intro h
  have h2 : a + a = 0 := by nth_rewrite 1 [h]; abel
  have h3 : (2 : ZMod 79) * a = 0 := by rw [two_mul]; exact h2
  have : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have h2ne : (2 : ZMod 79) ≠ 0 := by
    intro h20
    have hv : (2 : ZMod 79).val = (0 : ZMod 79).val := congrArg ZMod.val h20
    simp [ZMod.val_ofNat, ZMod.val_zero] at hv
  rcases mul_eq_zero.mp h3 with h20 | ha0
  · exact h2ne h20
  · exact ha ha0

/-- Two distinct non-inverse in-orbit step offsets in a block-circulant graph create a copy of
`SimpleGraph.cycleGraph 4`. -/
lemma intra_two_step_c4 {G : SimpleGraph (ZMod 79 × Fin 2)} (ht : IsBlockCirculant2 G)
    (i : Fin 2) {a b : ZMod 79} (ha : a ∈ diffSet G i i) (hb : b ∈ diffSet G i i)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (hsum : a + b ≠ 0) :
    (SimpleGraph.cycleGraph 4) ⊑ G := by
  let f : Fin 4 → ZMod 79 × Fin 2 := ![(0, i), (a, i), (a + b, i), (b, i)]
  have h0a : (0 : ZMod 79) ≠ a := Ne.symm ha0
  have h0ab : (0 : ZMod 79) ≠ a + b := Ne.symm hsum
  have h0b : (0 : ZMod 79) ≠ b := Ne.symm hb0
  have haab : a ≠ a + b := by
    intro h
    have h2 : a + 0 = a + b := by rw [add_zero]; exact h
    exact hb0 (add_left_cancel h2).symm
  have hbab : b ≠ a + b := by
    intro h
    have h2 : b + 0 = b + a := by rw [add_zero, add_comm]; exact h
    exact ha0 (add_left_cancel h2).symm
  have hinj : Function.Injective f := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp [f] at hpq ⊢
    all_goals first
      | exact absurd hpq ha0
      | exact absurd hpq hb0
      | exact absurd hpq hsum
      | exact absurd hpq hab
      | exact absurd hpq.symm ha0
      | exact absurd hpq.symm hb0
      | exact absurd hpq.symm hsum
      | exact absurd hpq.symm hab
  have hadj : ∀ p q : Fin 4, (SimpleGraph.cycleGraph 4).Adj p q → G.Adj (f p) (f q) := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp [f, SimpleGraph.cycleGraph] at hpq ⊢
    all_goals try (exfalso; exact absurd hpq (by decide))
    · rw [adj_iff_diff ht]; simpa using ha
    · rw [adj_iff_diff ht]; simpa using hb
    · rw [adj_iff_diff ht]; simpa using diffSet_symm ht ha
    · rw [adj_iff_diff ht]; simpa using hb
    · rw [adj_iff_diff ht]; simpa using diffSet_symm ht hb
    · rw [adj_iff_diff ht]; simpa using diffSet_symm ht ha
    · rw [adj_iff_diff ht]; simpa using diffSet_symm ht hb
    · rw [adj_iff_diff ht]; simpa using ha
  exact ⟨⟨⟨f, fun {p q} h => hadj p q h⟩, hinj⟩⟩

/-- A `C_4`-free block-circulant graph has at most `2` in-orbit step offsets (the two inverse
steps `±a`), formalizing the `intra <= 2` degree cap. -/
lemma intra_card_le_two {G : SimpleGraph (ZMod 79 × Fin 2)} (ht : IsBlockCirculant2 G)
    (i : Fin 2) (hc4 : ¬ (SimpleGraph.cycleGraph 4) ⊑ G) :
    (diffSet G i i).card ≤ 2 := by
  by_cases hne : (diffSet G i i).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have ha0 : a ≠ 0 := mem_diffSet_ne_zero ha
    have hane : a ≠ -a := neg_ne_self_zmod79 ha0
    have hsub : diffSet G i i ⊆ ({a, -a} : Finset (ZMod 79)) := by
      intro b hb
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      obtain ⟨hba, hbnega⟩ := hmem
      have hb0 : b ≠ 0 := mem_diffSet_ne_zero hb
      have hsum : a + b ≠ 0 := by
        intro h
        apply hbnega
        exact eq_neg_of_add_eq_zero_right h
      exact hc4 (intra_two_step_c4 ht i ha hb ha0 hb0 (Ne.symm hba) hsum)
    calc (diffSet G i i).card ≤ ({a, -a} : Finset (ZMod 79)).card := Finset.card_le_card hsub
      _ = 2 := Finset.card_pair hane
  · have hempty : diffSet G i i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- If two ordered pairs of distinct off-orbit offsets `(t, s)` and `(t', s')` have the same
difference `t - s = t' - s'`, then either the pairs agree or their four offsets create a copy of
`SimpleGraph.cycleGraph 4` in `G`. -/
lemma cross_diff_eq_or_c4 {G : SimpleGraph (ZMod 79 × Fin 2)} (ht : IsBlockCirculant2 G)
    (hc4 : ¬ (SimpleGraph.cycleGraph 4) ⊑ G) {t₁ s₁ t₂ s₂ : ZMod 79}
    (ht₁ : t₁ ∈ diffSet G 0 1) (hs₁ : s₁ ∈ diffSet G 0 1)
    (ht₂ : t₂ ∈ diffSet G 0 1) (hs₂ : s₂ ∈ diffSet G 0 1)
    (h1 : t₁ ≠ s₁) (heq : t₁ - s₁ = t₂ - s₂) :
    t₁ = t₂ ∧ s₁ = s₂ := by
  by_cases h12 : t₁ = t₂
  · refine ⟨h12, ?_⟩
    rw [h12] at heq
    exact sub_right_inj.mp heq
  · exfalso
    let f : Fin 4 → ZMod 79 × Fin 2 := ![(0, 0), (t₁, 1), (t₁ - s₁, 0), (t₂, 1)]
    have hsub_ne : t₁ - s₁ ≠ 0 := sub_ne_zero.mpr h1
    have hinj : Function.Injective f := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp [f] at hpq ⊢
      all_goals first
        | exact absurd hpq h12
        | exact absurd hpq.symm h12
        | exact absurd hpq hsub_ne
        | exact absurd hpq.symm hsub_ne
    have hstep : t₂ - (t₁ - s₁) = s₂ := by
      rw [heq]; abel
    have hstep2 : (t₁ - s₁) - t₂ = -s₂ := by
      rw [heq]; abel
    have hadj : ∀ p q : Fin 4, (SimpleGraph.cycleGraph 4).Adj p q → G.Adj (f p) (f q) := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp [f, SimpleGraph.cycleGraph] at hpq ⊢
      all_goals try (exfalso; exact absurd hpq (by decide))
      · rw [adj_iff_diff ht]; simpa using ht₁
      · rw [adj_iff_diff ht]; simpa using ht₂
      · rw [adj_iff_diff ht]; simpa using diffSet_symm ht ht₁
      · rw [adj_iff_diff ht]; simpa using diffSet_symm ht hs₁
      · rw [adj_iff_diff ht]; simpa using hs₁
      · rw [adj_iff_diff ht, hstep]; exact hs₂
      · rw [adj_iff_diff ht]; simpa using diffSet_symm ht ht₂
      · rw [adj_iff_diff ht, hstep2]; exact diffSet_symm ht hs₂
    exact hc4 ⟨⟨⟨f, fun {p q} h => hadj p q h⟩, hinj⟩⟩

/-- The off-orbit difference set of a `C_4`-free block-circulant graph is Sidon-like: the 78
nonzero cyclic offsets bound `m * (m - 1) <= 78`, hence `m <= 9`. -/
lemma cross_card_le_nine {G : SimpleGraph (ZMod 79 × Fin 2)} (ht : IsBlockCirculant2 G)
    (hc4 : ¬ (SimpleGraph.cycleGraph 4) ⊑ G) :
    (diffSet G 0 1).card ≤ 9 := by
  set T := diffSet G 0 1 with hT
  have hmaps : Set.MapsTo (fun q : ZMod 79 × ZMod 79 => q.1 - q.2)
      (T.offDiag : Set (ZMod 79 × ZMod 79)) ((Finset.univ.erase (0 : ZMod 79) : Finset (ZMod 79)) : Set (ZMod 79)) := by
    intro q hq
    rw [Finset.mem_coe, Finset.mem_offDiag] at hq
    obtain ⟨_, _, hne⟩ := hq
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact sub_ne_zero.mpr hne
  have hinj : Set.InjOn (fun q : ZMod 79 × ZMod 79 => q.1 - q.2)
      (T.offDiag : Set (ZMod 79 × ZMod 79)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe, Finset.mem_offDiag] at hq₁ hq₂
    obtain ⟨htq₁, hsq₁, hne₁⟩ := hq₁
    obtain ⟨htq₂, hsq₂, hne₂⟩ := hq₂
    have h := cross_diff_eq_or_c4 ht hc4 htq₁ hsq₁ htq₂ hsq₂ hne₁ heq
    exact Prod.ext h.1 h.2
  have hle : T.offDiag.card ≤ 78 := by
    calc T.offDiag.card ≤ (Finset.univ.erase (0 : ZMod 79)).card :=
          Finset.card_le_card_of_injOn (fun q : ZMod 79 × ZMod 79 => q.1 - q.2) hmaps hinj
      _ = 78 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 79)), Finset.card_univ]
          simp [ZMod.card]
  have hcard : T.offDiag.card = T.card * T.card - T.card := Finset.offDiag_card T
  by_contra hgt
  have hge : 10 ≤ T.card := by omega
  have hmul : T.card * (T.card - 1) ≤ 78 := by
    have h1 : T.card * (T.card - 1) = T.card * T.card - T.card := by
      rw [Nat.mul_sub_left_distrib]
      simp
    omega
  have h2 : 10 * 9 ≤ T.card * (T.card - 1) := Nat.mul_le_mul hge (by omega)
  omega

/-- **Two-orbit block-circulant obstruction (`n = 146`, `V = 158`).**
No `ZMod 79`-block-circulant graph on `ZMod 79 x Fin 2` (`158` vertices) can be both `C_4`-free
and of minimum degree at least `12`: the in-orbit degree is at most `2` and the off-orbit
difference budget is at most `2 + 9 = 11`. -/
theorem erdos_552_two_orbit_circulant_no_min_degree_twelve
    (G : SimpleGraph (ZMod 79 × Fin 2)) [DecidableRel G.Adj] (ht : IsBlockCirculant2 G)
    (hc4 : ¬ (SimpleGraph.cycleGraph 4) ⊑ G) :
    ¬ ∀ v, 12 ≤ G.degree v := by
  intro hmin
  have hv : 12 ≤ (G.neighborFinset (0, 0)).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hmin (0, 0)
  let s0 : Finset (ZMod 79 × Fin 2) := (diffSet G 0 0).image (fun d => (d, (0 : Fin 2)))
  let s1 : Finset (ZMod 79 × Fin 2) := (diffSet G 0 1).image (fun d => (d, (1 : Fin 2)))
  have hset : G.neighborFinset (0, 0) = s0 ∪ s1 := by
    ext ⟨d, i⟩
    rw [Finset.mem_union, mem_neighborFinset]
    fin_cases i
    · simp only [s0, s1, Finset.mem_image]
      constructor
      · intro h
        left
        refine ⟨d, ?_, rfl⟩
        have h' := (adj_iff_diff ht).mp h
        simpa using h'
      · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
        · have had : a = d := by simpa using congrArg Prod.fst h
          subst had
          simpa using (adj_iff_diff ht).mpr (by simpa using ha)
        · exact absurd h (by simp)
    · simp only [s0, s1, Finset.mem_image]
      constructor
      · intro h
        right
        refine ⟨d, ?_, rfl⟩
        have h' := (adj_iff_diff ht).mp h
        simpa using h'
      · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
        · exact absurd h (by simp)
        · have had : a = d := by simpa using congrArg Prod.fst h
          subst had
          simpa using (adj_iff_diff ht).mpr (by simpa using ha)
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [s0, s1, Finset.mem_image] at hx0 hx1
    obtain ⟨a, _, rfl⟩ := hx0
    obtain ⟨b, _, hb⟩ := hx1
    exact absurd hb (by simp)
  have hs0card : s0.card = (diffSet G 0 0).card := by
    refine Finset.card_image_of_injOn ?_
    intro a _ b _ h
    exact (Prod.mk.inj h).1
  have hs1card : s1.card = (diffSet G 0 1).card := by
    refine Finset.card_image_of_injOn ?_
    intro a _ b _ h
    exact (Prod.mk.inj h).1
  rw [hset, Finset.card_union_of_disjoint hdisj, hs0card, hs1card] at hv
  have h0 := intra_card_le_two ht 0 hc4
  have h1 := cross_card_le_nine ht hc4
  omega

end Erdos552Cyclic

/-- The pure arithmetic difference-budget inequalities underlying the `n = 146` (`2 * 79 = 158`
vertices, `intra + m < 12`) and `n = 199` (`3 * 71 = 213` vertices, `intra + 2m < 14`)
two-orbit and three-orbit Abelian block-circulant degree caps. -/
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
