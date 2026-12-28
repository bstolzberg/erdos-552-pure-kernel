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
# Projective `PG(2, 13)` Cross-Product Uniqueness & `158`-Vertex `ER(13)` Polarity Puncture (`n = 146`)
-/

set_option linter.style.copyright.formalConjectures false
set_option linter.style.moduleDocstring false
set_option linter.style.namespace false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

def surv158Nat : Array (ℕ × ℕ × ℕ) := #[(0, 0, 1), (0, 1, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 5), (1, 0, 6), (1, 0, 7), (1, 0, 8), (1, 0, 9), (1, 0, 10), (1, 0, 11), (1, 0, 12), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 6), (1, 1, 7), (1, 1, 8), (1, 1, 9), (1, 1, 10), (1, 1, 11), (1, 1, 12), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 2, 9), (1, 2, 11), (1, 2, 12), (1, 3, 0), (1, 3, 1), (1, 3, 3), (1, 3, 4), (1, 3, 5), (1, 3, 6), (1, 3, 7), (1, 3, 8), (1, 3, 9), (1, 3, 10), (1, 3, 11), (1, 3, 12), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 5), (1, 4, 6), (1, 4, 8), (1, 4, 9), (1, 4, 10), (1, 4, 11), (1, 4, 12), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 5, 7), (1, 5, 8), (1, 5, 9), (1, 5, 10), (1, 5, 11), (1, 6, 0), (1, 6, 1), (1, 6, 2), (1, 6, 3), (1, 6, 5), (1, 6, 6), (1, 6, 7), (1, 6, 8), (1, 6, 9), (1, 6, 10), (1, 6, 11), (1, 6, 12), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 5), (1, 7, 6), (1, 7, 7), (1, 7, 8), (1, 7, 10), (1, 7, 11), (1, 7, 12), (1, 8, 0), (1, 8, 2), (1, 8, 3), (1, 8, 4), (1, 8, 5), (1, 8, 6), (1, 8, 7), (1, 8, 8), (1, 8, 9), (1, 8, 10), (1, 8, 11), (1, 8, 12), (1, 9, 0), (1, 9, 1), (1, 9, 2), (1, 9, 3), (1, 9, 4), (1, 9, 5), (1, 9, 7), (1, 9, 8), (1, 9, 9), (1, 9, 10), (1, 9, 11), (1, 9, 12), (1, 10, 0), (1, 10, 1), (1, 10, 2), (1, 10, 3), (1, 10, 4), (1, 10, 5), (1, 10, 6), (1, 10, 7), (1, 10, 8), (1, 10, 9), (1, 10, 10), (1, 10, 12), (1, 11, 0), (1, 11, 1), (1, 11, 2), (1, 11, 4), (1, 11, 5), (1, 11, 6), (1, 11, 7), (1, 11, 8), (1, 11, 9), (1, 11, 10), (1, 11, 11), (1, 11, 12), (1, 12, 0), (1, 12, 1), (1, 12, 2), (1, 12, 3), (1, 12, 4), (1, 12, 5), (1, 12, 6), (1, 12, 7), (1, 12, 9), (1, 12, 10), (1, 12, 11), (1, 12, 12)]

def surv158AdjNat (i j : ℕ) : Bool :=
  !Nat.beq i j &&
  let p := surv158Nat.getD i (0, 0, 0)
  let q := surv158Nat.getD j (0, 0, 0)
  Nat.beq ((p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2) % 13) 0

def surv158AdjBool (u v : Fin 158) : Bool := surv158AdjNat u.val v.val

/-- Exact degree histogram check for the 158-vertex punctured polarity graph:
`8` vertices of degree `11`, `128` of degree `12`, and `22` of degree `13`
(minimum degree `11`, not `12`; the truncated deficit below `12` is `8` half-edges
while `22` vertices carry a `+1` surplus). -/
def surv158DegreeHistogram : Bool :=
  let degs := (List.range 158).map (fun i => ((List.range 158).filter (fun j => surv158AdjNat i j)).length)
  Nat.beq (degs.filter (fun d => Nat.beq d 11)).length 8 &&
  Nat.beq (degs.filter (fun d => Nat.beq d 12)).length 128 &&
  Nat.beq (degs.filter (fun d => Nat.beq d 13)).length 22

def surv158FastSummary : Bool :=
  (List.range 158).all (fun i =>
    let p := surv158Nat.getD i (0, 0, 0)
    let normOk := (Nat.beq p.1 1 || (Nat.beq p.1 0 && Nat.beq p.2.1 1) || (Nat.beq p.1 0 && Nat.beq p.2.1 0 && Nat.beq p.2.2 1))
    let boundsOk := Nat.blt p.1 13 && Nat.blt p.2.1 13 && Nat.blt p.2.2 13
    let injOk := (List.range i).all (fun j => !decide (p = surv158Nat.getD j (0, 0, 0)))
    normOk && boundsOk && injOk) &&
  let degs := (List.range 158).map (fun i => ((List.range 158).filter (fun j => surv158AdjNat i j)).length)
  degs.all (fun d => Nat.ble 11 d) &&
  Nat.beq (degs.foldl (fun acc d => acc + (12 - d)) 0) 8 &&
  Nat.beq (degs.foldl (fun acc d => acc + d) 0) 1910

instance : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev Pt13 := ZMod 13 × ZMod 13 × ZMod 13

abbrev isNormPt13 (p : Pt13) : Prop :=
  p.1 = 1 ∨ (p.1 = 0 ∧ p.2.1 = 1) ∨ (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 1)

def dot13 (p q : Pt13) : ZMod 13 :=
  p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

def cross13 (p q : Pt13) : Pt13 :=
  (p.2.1 * q.2.2 - p.2.2 * q.2.1,
   p.2.2 * q.1 - p.1 * q.2.2,
   p.1 * q.2.1 - p.2.1 * q.1)

lemma normPt13_eq_of_scale (a b : Pt13) (ha : isNormPt13 a) (hb : isNormPt13 b)
    (k : ZMod 13) (hk : b = (k * a.1, k * a.2.1, k * a.2.2)) : a = b := by
  have hb1 : b.1 = k * a.1 := congrArg Prod.fst hk
  have hb2 : b.2.1 = k * a.2.1 := congrArg (fun x => x.2.1) hk
  have hb3 : b.2.2 = k * a.2.2 := congrArg (fun x => x.2.2) hk
  rcases ha with ha1 | ⟨ha1, ha2⟩ | ⟨ha1, ha2, ha3⟩ <;>
    rcases hb with hb1' | ⟨hb1', hb2'⟩ | ⟨hb1', hb2', hb3'⟩
  · have : k = 1 := by rw [ha1, hb1'] at hb1; simpa using hb1.symm
    subst this; ext <;> simp [hb1, hb2, hb3]
  · rw [ha1, hb1'] at hb1; simp at hb1; subst hb1; rw [hb2'] at hb2; simp at hb2
  · rw [ha1, hb1'] at hb1; simp at hb1; subst hb1; rw [hb3'] at hb3; simp at hb3
  · rw [ha1, hb1'] at hb1; simp at hb1
  · have : k = 1 := by rw [ha2, hb2'] at hb2; simpa using hb2.symm
    subst this; ext <;> simp [hb1, hb2, hb3]
  · rw [ha2, hb2'] at hb2; simp at hb2; subst hb2; rw [hb3'] at hb3; simp at hb3
  · rw [ha1, hb1'] at hb1; simp at hb1
  · rw [ha2, hb2'] at hb2; simp at hb2
  · have : k = 1 := by rw [ha3, hb3'] at hb3; simpa using hb3.symm
    subst this; ext <;> simp [hb1, hb2, hb3]

lemma cross13_nonzero_of_distinct_norm (p q : Pt13) (hp : isNormPt13 p) (hq : isNormPt13 q)
    (hpq : p ≠ q) : cross13 p q ≠ (0, 0, 0) := by
  intro hc
  have hc1 : p.2.1 * q.2.2 - p.2.2 * q.2.1 = 0 := congrArg Prod.fst hc
  have hc2 : p.2.2 * q.1 - p.1 * q.2.2 = 0 := congrArg (fun x => x.2.1) hc
  have hc3 : p.1 * q.2.1 - p.2.1 * q.1 = 0 := congrArg (fun x => x.2.2) hc
  apply hpq
  rcases hp with hp1 | ⟨hp1, hp2⟩ | ⟨hp1, hp2, hp3⟩
  · simp only [hp1] at hc2 hc3
    refine normPt13_eq_of_scale p q (Or.inl hp1) hq q.1 ?_
    ext
    · simp [hp1]
    · dsimp; linear_combination hc3
    · dsimp; linear_combination -hc2
  · simp only [hp1, hp2] at hc1 hc2 hc3
    refine normPt13_eq_of_scale p q (Or.inr (Or.inl ⟨hp1, hp2⟩)) hq q.2.1 ?_
    ext
    · dsimp; simp only [hp1]; linear_combination -hc3
    · simp [hp2]
    · dsimp; linear_combination hc1
  · simp only [hp1, hp2, hp3] at hc1 hc2 hc3
    refine normPt13_eq_of_scale p q (Or.inr (Or.inr ⟨hp1, hp2, hp3⟩)) hq q.2.2 ?_
    ext
    · dsimp; simp only [hp1]; linear_combination hc2
    · dsimp; simp only [hp2]; linear_combination -hc1
    · simp [hp3]

lemma unique_common_polar_neighbor (p q a b : Pt13)
    (hp : isNormPt13 p) (hq : isNormPt13 q) (ha : isNormPt13 a) (hb : isNormPt13 b)
    (hpq : p ≠ q)
    (hpa : dot13 p a = 0) (hqa : dot13 q a = 0)
    (hpb : dot13 p b = 0) (hqb : dot13 q b = 0) : a = b := by
  let c := cross13 p q
  have hc_ne : c ≠ (0, 0, 0) := cross13_nonzero_of_distinct_norm p q hp hq hpq
  have prop_c : ∀ w : Pt13, dot13 p w = 0 → dot13 q w = 0 →
      c.2.2 * w.1 = c.1 * w.2.2 ∧ c.2.2 * w.2.1 = c.2.1 * w.2.2 ∧ c.2.1 * w.1 = c.1 * w.2.1 := by
    intro w hpw hqw
    dsimp [c, cross13, dot13] at *
    refine ⟨?_, ?_, ?_⟩
    · linear_combination q.2.1 * hpw - p.2.1 * hqw
    · linear_combination -q.1 * hpw + p.1 * hqw
    · linear_combination -q.2.2 * hpw + p.2.2 * hqw
  obtain ⟨ha1, ha2, ha3⟩ := prop_c a hpa hqa
  obtain ⟨hb1, hb2, hb3⟩ := prop_c b hpb hqb
  by_cases hc1 : c.1 ≠ 0
  · have ha2_c : a.2.1 = a.1 * c.1⁻¹ * c.2.1 := by field_simp [hc1]; linear_combination -ha3
    have ha3_c : a.2.2 = a.1 * c.1⁻¹ * c.2.2 := by field_simp [hc1]; linear_combination -ha1
    have hb2_c : b.2.1 = b.1 * c.1⁻¹ * c.2.1 := by field_simp [hc1]; linear_combination -hb3
    have hb3_c : b.2.2 = b.1 * c.1⁻¹ * c.2.2 := by field_simp [hc1]; linear_combination -hb1
    have ha1_ne : a.1 ≠ 0 := by
      intro h0
      have h20 : a.2.1 = 0 := by rw [ha2_c, h0]; simp
      have h30 : a.2.2 = 0 := by rw [ha3_c, h0]; simp
      have : a = (0, 0, 0) := by ext <;> simp [h0, h20, h30]
      rcases ha with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [this] at h; exact absurd h (by decide))
    refine normPt13_eq_of_scale a b ha hb ((b.1 * c.1⁻¹) * (a.1 * c.1⁻¹)⁻¹) ?_
    ext
    · dsimp; field_simp [hc1, ha1_ne]
    · dsimp; rw [hb2_c, ha2_c]; field_simp [hc1, ha1_ne]
    · dsimp; rw [hb3_c, ha3_c]; field_simp [hc1, ha1_ne]
  · have hc10 : c.1 = 0 := not_ne_iff.mp hc1
    by_cases hc2 : c.2.1 ≠ 0
    · have ha1_0 : a.1 = 0 := by
        have hza : c.2.1 * a.1 = 0 := by rw [ha3, hc10, zero_mul]
        exact (mul_eq_zero.mp hza).resolve_left hc2
      have hb1_0 : b.1 = 0 := by
        have hzb : c.2.1 * b.1 = 0 := by rw [hb3, hc10, zero_mul]
        exact (mul_eq_zero.mp hzb).resolve_left hc2
      have ha3_eq : a.2.2 = a.2.1 * c.2.1⁻¹ * c.2.2 := by
        field_simp [hc2]; linear_combination -ha2
      have hb3_eq : b.2.2 = b.2.1 * c.2.1⁻¹ * c.2.2 := by
        field_simp [hc2]; linear_combination -hb2
      have ha2_ne : a.2.1 ≠ 0 := by
        intro h0
        have h30 : a.2.2 = 0 := by rw [ha3_eq, h0]; simp
        have : a = (0, 0, 0) := by ext <;> simp [ha1_0, h0, h30]
        rcases ha with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [this] at h; exact absurd h (by decide))
      refine normPt13_eq_of_scale a b ha hb ((b.2.1 * c.2.1⁻¹) * (a.2.1 * c.2.1⁻¹)⁻¹) ?_
      ext
      · dsimp; rw [hb1_0, ha1_0, mul_zero]
      · dsimp; field_simp [hc2, ha2_ne]
      · dsimp; rw [hb3_eq, ha3_eq]; field_simp [hc2, ha2_ne]
    · have hc20 : c.2.1 = 0 := not_ne_iff.mp hc2
      have hc3 : c.2.2 ≠ 0 := by
        intro h3; apply hc_ne; ext <;> simp [hc10, hc20, h3]
      have ha_00 : a.1 = 0 ∧ a.2.1 = 0 := by
        have h1 : c.2.2 * a.1 = 0 := by rw [ha1, hc10, zero_mul]
        have h2 : c.2.2 * a.2.1 = 0 := by rw [ha2, hc20, zero_mul]
        exact ⟨(mul_eq_zero.mp h1).resolve_left hc3, (mul_eq_zero.mp h2).resolve_left hc3⟩
      have hb_00 : b.1 = 0 ∧ b.2.1 = 0 := by
        have h1 : c.2.2 * b.1 = 0 := by rw [hb1, hc10, zero_mul]
        have h2 : c.2.2 * b.2.1 = 0 := by rw [hb2, hc20, zero_mul]
        exact ⟨(mul_eq_zero.mp h1).resolve_left hc3, (mul_eq_zero.mp h2).resolve_left hc3⟩
      rcases ha with h | ⟨_, h⟩ | ⟨_, _, ha3'⟩
      · rw [ha_00.1] at h; exact absurd h (by decide)
      · rw [ha_00.2] at h; exact absurd h (by decide)
      · rcases hb with h | ⟨_, h⟩ | ⟨_, _, hb3'⟩
        · rw [hb_00.1] at h; exact absurd h (by decide)
        · rw [hb_00.2] at h; exact absurd h (by decide)
        · ext <;> simp [ha_00.1, ha_00.2, ha3', hb_00.1, hb_00.2, hb3']

def toPt13 (t : ℕ × ℕ × ℕ) : Pt13 := ((t.1 : ZMod 13), (t.2.1 : ZMod 13), (t.2.2 : ZMod 13))

def surv158Pts (u : Fin 158) : Pt13 := toPt13 (surv158Nat.getD u.val (0, 0, 0))

theorem erdos_552_n146_er13_puncture_deficit_four :
    surv158FastSummary = true ∧
    (∀ u v a b : Fin 158, u ≠ v → a ≠ b →
      ¬(surv158AdjBool u a = true ∧ surv158AdjBool v a = true ∧
        surv158AdjBool u b = true ∧ surv158AdjBool v b = true)) := by
  have hfast : surv158FastSummary = true := by decide
  refine ⟨hfast, ?_⟩
  rcases Bool.and_eq_true_iff.mp hfast with ⟨hpts_ok, _⟩
  have hrow : ∀ u : Fin 158,
      let p := surv158Nat.getD u.val (0, 0, 0)
      isNormPt13 (surv158Pts u) ∧ p.1 < 13 ∧ p.2.1 < 13 ∧ p.2.2 < 13 ∧
      (∀ j < u.val, p ≠ surv158Nat.getD j (0, 0, 0)) := by
    intro u
    have hu := (List.all_eq_true.mp hpts_ok) u.val (List.mem_range.mpr u.isLt)
    dsimp at hu
    rcases Bool.and_eq_true_iff.mp hu with ⟨hnb, hinj⟩
    rcases Bool.and_eq_true_iff.mp hnb with ⟨hn, hb⟩
    rcases Bool.and_eq_true_iff.mp hb with ⟨hb12, hb3⟩
    rcases Bool.and_eq_true_iff.mp hb12 with ⟨hb1, hb2⟩
    have p1_lt : (surv158Nat.getD u.val (0, 0, 0)).1 < 13 := Nat.blt_eq.mp hb1
    have p2_lt : (surv158Nat.getD u.val (0, 0, 0)).2.1 < 13 := Nat.blt_eq.mp hb2
    have p3_lt : (surv158Nat.getD u.val (0, 0, 0)).2.2 < 13 := Nat.blt_eq.mp hb3
    have hnorm : isNormPt13 (surv158Pts u) := by
      dsimp [isNormPt13, surv158Pts, toPt13]
      rcases Bool.or_eq_true_iff.mp hn with h12 | h3
      · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · left; rw [Nat.beq_eq.mp h1]; rfl
        · right; left
          rcases Bool.and_eq_true_iff.mp h2 with ⟨h2a, h2b⟩
          rw [Nat.beq_eq.mp h2a, Nat.beq_eq.mp h2b]; exact ⟨rfl, rfl⟩
      · right; right
        rcases Bool.and_eq_true_iff.mp h3 with ⟨h3ab, h3c⟩
        rcases Bool.and_eq_true_iff.mp h3ab with ⟨h3a, h3b⟩
        rw [Nat.beq_eq.mp h3a, Nat.beq_eq.mp h3b, Nat.beq_eq.mp h3c]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨hnorm, p1_lt, p2_lt, p3_lt, ?_⟩
    intro j hj
    have hj_ok := (List.all_eq_true.mp hinj) j (List.mem_range.mpr hj)
    simpa using hj_ok
  have hinj : Function.Injective surv158Pts := by
    intro u v huv
    by_contra hne
    have hval_ne : u.val ≠ v.val := fun h => hne (Fin.ext h)
    have eq_nat : ∀ (i j : Fin 158), surv158Pts i = surv158Pts j →
        surv158Nat.getD i.val (0,0,0) = surv158Nat.getD j.val (0,0,0) := by
      intro i j hij
      obtain ⟨_, i1, i2, i3, _⟩ := hrow i
      obtain ⟨_, j1, j2, j3, _⟩ := hrow j
      have e1 : ((surv158Nat.getD i.val (0,0,0)).1 : ZMod 13) = ((surv158Nat.getD j.val (0,0,0)).1 : ZMod 13) :=
        congrArg Prod.fst hij
      have e2 : ((surv158Nat.getD i.val (0,0,0)).2.1 : ZMod 13) = ((surv158Nat.getD j.val (0,0,0)).2.1 : ZMod 13) :=
        congrArg (fun x => x.2.1) hij
      have e3 : ((surv158Nat.getD i.val (0,0,0)).2.2 : ZMod 13) = ((surv158Nat.getD j.val (0,0,0)).2.2 : ZMod 13) :=
        congrArg (fun x => x.2.2) hij
      have n1 : (surv158Nat.getD i.val (0,0,0)).1 = (surv158Nat.getD j.val (0,0,0)).1 := by
        have hv := congrArg ZMod.val e1
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i1, Nat.mod_eq_of_lt j1] at hv
        exact hv
      have n2 : (surv158Nat.getD i.val (0,0,0)).2.1 = (surv158Nat.getD j.val (0,0,0)).2.1 := by
        have hv := congrArg ZMod.val e2
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i2, Nat.mod_eq_of_lt j2] at hv
        exact hv
      have n3 : (surv158Nat.getD i.val (0,0,0)).2.2 = (surv158Nat.getD j.val (0,0,0)).2.2 := by
        have hv := congrArg ZMod.val e3
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i3, Nat.mod_eq_of_lt j3] at hv
        exact hv
      ext <;> assumption
    have hnat := eq_nat u v huv
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact (hrow v).2.2.2.2 u.val hlt hnat.symm
    · exact hval_ne heq
    · exact (hrow u).2.2.2.2 v.val hgt hnat
  intro u v a b huv hab ⟨hua, hva, hub, hvb⟩
  have hdot : ∀ x y : Fin 158, surv158AdjBool x y = true → dot13 (surv158Pts x) (surv158Pts y) = 0 := by
    intro x y hxy
    unfold surv158AdjBool surv158AdjNat at hxy
    rcases Bool.and_eq_true_iff.mp hxy with ⟨_, hd⟩
    have hm0 := Nat.beq_eq.mp hd
    dsimp [dot13, surv158Pts, toPt13]
    have hcast : ((( (surv158Nat.getD x.val (0,0,0)).1 * (surv158Nat.getD y.val (0,0,0)).1 +
        (surv158Nat.getD x.val (0,0,0)).2.1 * (surv158Nat.getD y.val (0,0,0)).2.1 +
        (surv158Nat.getD x.val (0,0,0)).2.2 * (surv158Nat.getD y.val (0,0,0)).2.2 ) : ℕ) : ZMod 13) = 0 := by
      rw [← ZMod.natCast_mod, hm0]; rfl
    push_cast at hcast
    exact hcast
  have hab_eq := unique_common_polar_neighbor
    (surv158Pts u) (surv158Pts v) (surv158Pts a) (surv158Pts b)
    (hrow u).1 (hrow v).1 (hrow a).1 (hrow b).1 (fun h => huv (hinj h))
    (hdot u a hua) (hdot v a hva) (hdot u b hub) (hdot v b hvb)
  exact hab (hinj hab_eq)

/-- The 158-vertex punctured polarity graph of `ER(13)` has degree histogram
`{11: 8, 12: 128, 13: 22}`: its minimum degree is `11`, below the `12` required for a
`158`-vertex `C_4`-free lower-bound witness to `R(C_4, K_{1,146})`. -/
theorem erdos_552_surv158_degree_histogram :
    surv158DegreeHistogram = true ∧
    ∃ u : Fin 158,
      ((List.range 158).filter (fun j => surv158AdjNat u.val j)).length ≤ 11 := by
  constructor
  · decide
  · decide

/-- The `158`-vertex punctured polarity graph is `C_4`-free and has minimum degree `11`
(histogram `{11: 8, 12: 128, 13: 22}`), so it does not witness
`158 < R(C_4, K_{1,146})` (which needs minimum degree at least `12`). -/
theorem erdos_552_surv158_degree_histogram_summary :
    surv158FastSummary = true ∧
    (∀ u v a b : Fin 158, u ≠ v → a ≠ b →
      ¬(surv158AdjBool u a = true ∧ surv158AdjBool v a = true ∧
        surv158AdjBool u b = true ∧ surv158AdjBool v b = true)) ∧
    surv158DegreeHistogram = true ∧
    ∃ u : Fin 158,
      ((List.range 158).filter (fun j => surv158AdjNat u.val j)).length ≤ 11 := by
  obtain ⟨hhist, hex⟩ := erdos_552_surv158_degree_histogram
  exact ⟨erdos_552_n146_er13_puncture_deficit_four.1,
    erdos_552_n146_er13_puncture_deficit_four.2, hhist, hex⟩
