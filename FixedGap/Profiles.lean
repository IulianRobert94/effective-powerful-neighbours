/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Joint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Six explicit primitive signatures, for arbitrary signs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

open Real
set_option exponentiation.threshold 6200
variable {X Y Z : ℤ}

theorem primitive_of_coprime (ha : X ≠ 0) (hb : Y ≠ 0) (hc : Z ≠ 0) (hs : X+Y=Z)
    (cop : X.natAbs.Coprime Z.natAbs) : Data X Y Z := by
  refine ⟨ha,hb,hc,hs,?_⟩
  intro p
  by_cases v : p.val ∣ X.natAbs
  · have u : ¬ p.val ∣ Z.natAbs := by
      intro e
      have t := Nat.dvd_gcd v e
      rw [cop] at t
      exact p.property.not_dvd_one t
    exact .inr (by simp [ν,Nat.factorization_eq_zero_of_not_dvd u])
  · exact .inl (by simp [ν,Nat.factorization_eq_zero_of_not_dvd v])

theorem region13 : Region (5/312) 6173 5914 := by
  intro a b h t
  push_cast
  rcases h with h|h <;> rcases t with t|t <;> constructor <;>
    linarith only [h,t,log_two_gt_d9,log_two_lt_d9]

theorem signature13 (ha : X ≠ 0) (hb : Y ≠ 0) (hc : Z ≠ 0) (hs : X+Y=Z)
    (cop : X.natAbs.Coprime Z.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 13 Z.natAbs) :
    max (max X.natAbs Y.natAbs) Z.natAbs < 2^6174 := by
  have s := primitive_of_coprime ha hb hc hs cop
  exact combined s (triple_bounds s fx fy fz (by decide)
    (by norm_num) (by norm_num) region13) (by decide)

theorem region14 : Region (4/336) 2480 2385 := by
  intro a b h t
  push_cast
  rcases h with h|h <;> rcases t with t|t <;> constructor <;>
    linarith only [h,t,log_two_gt_d9,log_two_lt_d9]

theorem signature14 (ha : X ≠ 0) (hb : Y ≠ 0) (hc : Z ≠ 0) (hs : X+Y=Z)
    (cop : X.natAbs.Coprime Z.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 14 Z.natAbs) :
    max (max X.natAbs Y.natAbs) Z.natAbs < 2^2481 := by
  have s := primitive_of_coprime ha hb hc hs cop
  exact combined s (triple_bounds s fx fy fz (by decide)
    (by norm_num) (by norm_num) region14) (by decide)

theorem region15 : Region (3/360) 1797 1732 := by
  intro a b h t
  push_cast
  rcases h with h|h <;> rcases t with t|t <;> constructor <;>
    linarith only [h,t,log_two_gt_d9,log_two_lt_d9]

theorem signature15 (ha : X ≠ 0) (hb : Y ≠ 0) (hc : Z ≠ 0) (hs : X+Y=Z)
    (cop : X.natAbs.Coprime Z.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 15 Z.natAbs) :
    max (max X.natAbs Y.natAbs) Z.natAbs < 2^1798 := by
  have s := primitive_of_coprime ha hb hc hs cop
  exact combined s (triple_bounds s fx fy fz (by decide)
    (by norm_num) (by norm_num) region15) (by decide)

theorem region16 : Region (2/384) 1447 1398 := by
  intro a b h t
  push_cast
  rcases h with h|h <;> rcases t with t|t <;> constructor <;>
    linarith only [h,t,log_two_gt_d9,log_two_lt_d9]

theorem signature16 (ha : X ≠ 0) (hb : Y ≠ 0) (hc : Z ≠ 0) (hs : X+Y=Z)
    (cop : X.natAbs.Coprime Z.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 16 Z.natAbs) :
    max (max X.natAbs Y.natAbs) Z.natAbs < 2^1448 := by
  have s := primitive_of_coprime ha hb hc hs cop
  exact combined s (triple_bounds s fx fy fz (by decide)
    (by norm_num) (by norm_num) region16) (by decide)

theorem region17 : Region (1/408) 1234 1194 := by
  intro a b h t
  push_cast
  rcases h with h|h <;> rcases t with t|t <;> constructor <;>
    linarith only [h,t,log_two_gt_d9,log_two_lt_d9]

theorem signature17 (ha : X ≠ 0) (hb : Y ≠ 0) (hc : Z ≠ 0) (hs : X+Y=Z)
    (cop : X.natAbs.Coprime Z.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 17 Z.natAbs) :
    max (max X.natAbs Y.natAbs) Z.natAbs < 2^1235 := by
  have s := primitive_of_coprime ha hb hc hs cop
  exact combined s (triple_bounds s fx fy fz (by decide)
    (by norm_num) (by norm_num) region17) (by decide)

theorem region18 : Region (0/432) 1141 1117 := by
  intro a b h t
  push_cast
  rcases h with h|h <;> rcases t with t|t <;> constructor <;>
    linarith only [h,t,log_two_gt_d9,log_two_lt_d9]

theorem signature18 (ha : X ≠ 0) (hb : Y ≠ 0) (hc : Z ≠ 0) (hs : X+Y=Z)
    (cop : X.natAbs.Coprime Z.natAbs)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) (fz : IsKFull 18 Z.natAbs) :
    max (max X.natAbs Y.natAbs) Z.natAbs < 2^1142 := by
  have s := primitive_of_coprime ha hb hc hs cop
  exact combined s (triple_bounds s fx fy fz (by decide)
    (by norm_num) (by norm_num) region18) (by decide)
end FixedGap
