/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.DualHeight
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Intersect the two height inequalities and record the full primitive signature (2,3,13). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

open Real TwoPoints
variable {X Y Z : ℤ} {β : ℝ} {a b k : ℕ}

theorem first_bounds (s : Data X Y Z) (h : ∀ p : Nat.Primes, cost X Y Z p ≤ β*ν p Z) :
    margin*log X.natAbs ≤ 5.895+β*log Z.natAbs ∨
    0.100065*log X.natAbs ≤ 12.5*log 2+5.895+(1/12+β)*log Z.natAbs := by
  have x : (0:ℝ) < X.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have ps := (HasPrimeSum.factorization Z.natAbs).const_mul β
  have cmp : 0 < (X.natAbs:ℝ)/Z.natAbs := by positivity
  rcases le_total (((2:ℝ)^75)^2) ((X.natAbs:ℝ)/Z.natAbs) with big|small
  · have u := height s ps h (Real.le_sqrt_of_sq_le big) (Real.sq_sqrt cmp.le).ge
    rw [log_sqrt cmp.le,log_div x.ne' z.ne'] at u
    left
    unfold margin
    linarith only [u]
  · have u := height s ps h (le_refl ((2:ℝ)^75)) small
    rw [log_pow,Nat.cast_ofNat] at u
    right
    linarith only [u]

theorem second_bounds (s : Data X Y Z) (o : Orders X Y Z) :
    0.01548*log Z.natAbs ≤ (log X.natAbs-log Z.natAbs)/3+3.666 ∨
    0.01548*log Z.natAbs ≤ 12*log 2+3.666 := by
  have x : (0:ℝ) < X.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have cmp : 0 < (X.natAbs:ℝ)/Z.natAbs := by positivity
  rcases le_total (((2:ℝ)^18)^2) ((X.natAbs:ℝ)/Z.natAbs) with big|small
  · have u := complementary s o (Real.le_sqrt_of_sq_le big) (Real.sq_sqrt cmp.le).ge
    rw [log_sqrt cmp.le,log_div x.ne' z.ne'] at u
    left
    linarith only [u]
  · have u := complementary s o (le_refl ((2:ℝ)^18)) small
    rw [log_pow,Nat.cast_ofNat] at u
    right
    linarith only [u]

def Region (β : ℝ) (a b : ℕ) : Prop :=
  ∀ x z : ℝ,
    ((0.100065-1/12)*x ≤ 5.895+β*z ∨
       0.100065*x ≤ 12.5*log 2+5.895+(1/12+β)*z) →
    (0.01548*z ≤ (x-z)/3+3.666 ∨ 0.01548*z ≤ 12*log 2+3.666) →
    x < a*log 2 ∧ z < b*log 2

theorem cost_ratio (o : Orders X Y Z) (hb : 0 ≤ β)
    (hk : ∀ p : Nat.Primes, ν p Z = 0 ∨ 18 ≤ (1+24*β)*ν p Z) (p : Nat.Primes) :
    cost X Y Z p ≤ β*ν p Z := by
  rcases o.z p with n|n
  · have v := tag_zero.mpr (show Clean p X Y Z from ⟨n,o.x p,o.y p⟩)
    simp [cost,n,v]
  have v := (hk p).resolve_left (by linarith)
  have nz : ν p Z ≠ 0 := by linarith
  rw [cost,ite_eq_right nz,poleCost,max_eq_right (by linarith : 6-ν p Z ≤ 0)]
  have l : 18 - ν p Z ≤ 24*(β*ν p Z) := by linarith only [v]
  have u := max_le l (by have := nonneg p Z; positivity)
  linarith only [u]

theorem log_to_int {m n : ℕ} (hm : 0 < m) (h : log m < n * log 2) : m < 2^n := by
  rw [← log_pow] at h
  exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp h

theorem triple_bounds (s : Data X Y Z) (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs)
    (fz : IsKFull k Z.natAbs) (hk : 13 ≤ k)
    (hb : 0 ≤ β) (hc : 18 ≤ (1+24*β)*k) (reg : Region β a b) :
    X.natAbs < 2^a ∧ Z.natAbs < 2^b := by
  have oz (p : Nat.Primes) : ν p Z = 0 ∨ (k:ℝ) ≤ ν p Z := order s.hz fz p
  have o : Orders X Y Z := ⟨fun p => by simpa only [Nat.cast_ofNat] using order s.hx fx p,
    fun p => by simpa only [Nat.cast_ofNat] using order s.hy fy p,
    fun p => (oz p).imp_right (le_trans (by exact_mod_cast hk : (13:ℝ) ≤ k))⟩
  have co := cost_ratio o hb (fun p => (oz p).imp_right
    (fun h => hc.trans (mul_le_mul_of_nonneg_left h (by positivity))))
  obtain ⟨u,v⟩ := reg _ _ (first_bounds s co) (second_bounds s o)
  exact ⟨log_to_int (Int.natAbs_pos.mpr s.hx) u,log_to_int (Int.natAbs_pos.mpr s.hz) v⟩

theorem combined (s : Data X Y Z) (bd : X.natAbs < 2^a ∧ Z.natAbs < 2^b)
    (h : b ≤ a) : max (max X.natAbs Y.natAbs) Z.natAbs < 2^(a+1) := by
  have y : Y.natAbs ≤ Z.natAbs+X.natAbs := by
    rw [show Y = Z-X by linarith [s.sum]]
    exact Int.natAbs_sub_le ..
  have v := bd.2.trans_le (Nat.pow_le_pow_right (by decide) h)
  rw [pow_succ]
  omega

end FixedGap
