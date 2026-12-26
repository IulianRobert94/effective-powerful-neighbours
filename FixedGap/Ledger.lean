/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Pairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Explicit compensation for the two possible pole slopes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

/-- The gap between the finite slope and the infinite slope. -/
def margin : ℝ := 0.100065 - 1/12

/-- A pole of order 18 or greater has zero cost. -/
def poleCost (z : ℝ) : ℝ := (max (6-z) 0 + max (18-z) 0)/24

def slope (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z ≤ 6 then 1/6 else if z ≤ 18 then (3/2-z/12)/z else 0

def penalty (j z : ℝ) : ℝ :=
  if z = 0 then (if j = 0 then 0 else 2/3) else poleCost z - margin*z

def pad (c : ℝ) : ℝ := min (c/6) (-c/2)

/-- The term proportional to c will be summed by Vieta's formula. -/
def demand (p : Nat.Primes) (j z c b e : ℝ) : ℝ :=
  0.40026*(b+e) - (0.60039+slope z)*c - (1.517-3*(0.60039+slope z)/4)*γ p -
  1.66039*δ p - penalty j z - pad c

variable {z c b e j : ℝ} {p : Nat.Primes}

@[simp] theorem slope_zero : slope 0 = 0 := by simp [slope]

theorem slope_bounds (z : ℝ) : 0 ≤ slope z ∧ slope z ≤ 1/6 := by
  unfold slope
  split_ifs with h k m
  · norm_num
  · norm_num
  · have u : 0 < z := by linarith
    rw [le_div_iff₀ u,div_le_iff₀ u]
    constructor <;> linarith
  · norm_num

theorem pole_left (hz : 0 < z) :
    poleCost z = max (1-z/6) 0 + slope z * z / 2 := by
  unfold poleCost slope
  rw [ite_eq_right hz.not_ge]
  split_ifs with h k
  · rw [max_eq_left (by linarith : 0 ≤ 6-z), max_eq_left (by linarith : 0 ≤ 18-z),
      max_eq_left (by linarith : 0 ≤ 1-z/6)]
    ring
  · rw [max_eq_right (by linarith : 6-z ≤ 0),max_eq_left (by linarith : 0 ≤ 18-z),
      max_eq_right (by linarith : 1-z/6 ≤ 0),div_mul_cancel₀ _ hz.ne']
    ring
  · rw [max_eq_right (by linarith : 6-z ≤ 0),max_eq_right (by linarith : 18-z ≤ 0),
      max_eq_right (by linarith : 1-z/6 ≤ 0)]
    ring

theorem pole_right (hz : 0 < z) :
    poleCost z = max (1-z/18) 0 - slope z * z / 6 := by
  unfold poleCost slope
  rw [ite_eq_right hz.not_ge]
  split_ifs with h k
  · rw [max_eq_left (by linarith : 0 ≤ 6-z),max_eq_left (by linarith : 0 ≤ 18-z),
      max_eq_left (by linarith : 0 ≤ 1-z/18)]
    ring
  · rw [max_eq_right (by linarith : 6-z ≤ 0),max_eq_left (by linarith : 0 ≤ 18-z),
      max_eq_left (by linarith : 0 ≤ 1-z/18),div_mul_cancel₀ _ hz.ne']
    ring
  · rw [max_eq_right (by linarith : 6-z ≤ 0),max_eq_right (by linarith : 18-z ≤ 0),
      max_eq_right (by linarith : 1-z/18 ≤ 0)]
    ring

theorem pad_nonpos (c : ℝ) : pad c ≤ 0 := by
  unfold pad
  exact min_le_iff.mpr (by rcases le_total c 0 with l|l; left; linarith; right; linarith)

theorem demand_flip (p : Nat.Primes) (j z c b e : ℝ) :
    demand p j z c b e = demand p j z c e b := by
  unfold demand
  rw [add_comm b e]

theorem penalty_zero_nonneg (j : ℝ) : 0 ≤ penalty j 0 := by
  simp only [penalty, ↓reduceIte]
  split <;> norm_num

theorem demand_odd (hp : δ p = 0) (hc : 0 ≤ c) :
    demand p j 0 c b e =
      0.40026*(b+e)-0.10039*c-1.0667075*γ p-penalty j 0 := by
  unfold demand pad
  rw [slope_zero,hp,min_eq_right (by linarith)]
  ring

theorem demand_even (hp : δ p = 1) :
    demand p j z 0 b e = 0.40026*(b+e)-1.66039-penalty j z := by
  have two' : p.val = 2 := by simpa [δ] using hp
  norm_num [demand,γ,pad,two',hp]
end FixedGap
