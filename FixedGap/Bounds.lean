/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Height
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A two-region integer bound. A single integer can record every exceptional prime. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

open Real
set_option exponentiation.threshold 4096
variable {X Y Z : ℤ} {R : ℕ}

theorem cutoff (s : Data X Y Z) (hr : 0 < R)
    (cover : ∀ p : Nat.Primes, cost X Y Z p ≤ (R.factorization p.val : ℝ)/60) :
    X.natAbs < 2^509*R ∨ X.natAbs^6 < 2^1260*Z.natAbs^5*R := by
  have x : (0:ℝ) < X.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hx
  have z : (0:ℝ) < Z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr s.hz
  have r : (0:ℝ) < R := by exact_mod_cast hr
  have rx := log_nonneg (by exact_mod_cast hr : (1:ℝ) ≤ R)
  have ps := (HasPrimeSum.factorization R).div_const 60
  have cmp : 0 < (X.natAbs:ℝ)/Z.natAbs := by positivity
  rcases le_total (((2:ℝ)^75)^2) ((X.natAbs:ℝ)/Z.natAbs) with big|small
  · have h := height s ps cover (Real.le_sqrt_of_sq_le big) (Real.sq_sqrt cmp.le).ge
    rw [log_sqrt cmp.le,log_div x.ne' z.ne'] at h
    left
    have d : log X.natAbs < log ((2:ℝ)^509*R) := by
      rw [log_mul (by positivity) r.ne',log_pow,Nat.cast_ofNat]
      linarith only [log_two_gt_d9,h,rx]
    exact_mod_cast (log_lt_log_iff x (by positivity)).mp d
  · have h := height s ps cover (le_refl ((2:ℝ)^75)) small
    rw [log_pow,Nat.cast_ofNat] at h
    right
    have d : log ((X.natAbs:ℝ)^6) < log ((2:ℝ)^1260*(Z.natAbs:ℝ)^5*R) := by
      rw [log_mul (by positivity) r.ne',log_mul (by positivity) (by positivity)]
      simp only [log_pow,Nat.cast_ofNat]
      have zz := log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr s.hz : (1:ℝ) ≤ Z.natAbs)
      linarith only [log_two_gt_d9,h,zz,rx]
    exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp d

theorem upper (s : Data X Y Z) (hr : Z.natAbs ≤ R)
    (cover : ∀ p : Nat.Primes, cost X Y Z p ≤ (R.factorization p.val : ℝ)/60) :
    X.natAbs < 2^509*R := by
  have pos := Int.natAbs_pos.mpr s.hz
  rcases cutoff s (pos.trans_le hr) cover with v|v
  · exact v
  by_contra! h
  have hh : (2^509*R)^6 ≤ X.natAbs^6 := Nat.pow_le_pow_left h 6
  apply v.not_ge
  calc
    _ ≤ 2^1260*R^5*R := by gcongr
    _ = 2^1260*R^6 := by ring
    _ ≤ (2^509*R)^6 := by
      rw [mul_pow,← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))
    _ ≤ _ := hh

theorem unit_gap (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z.natAbs = 1) (hs : X+Y=Z)
    (fx : IsKFull 3 X.natAbs) (fy : IsKFull 2 Y.natAbs) :
    X.natAbs < 2^509 := by
  have h0 (p : Nat.Primes) : ν p Z = 0 := by simp [ν,hz]
  have s : Data X Y Z := ⟨hx,hy,by omega,hs,fun p => .inr (h0 p)⟩
  suffices X.natAbs < 2^509*1 by simpa using this
  apply upper s hz.le
  intro p
  have v : tag p X Y Z = 0 := tag_zero.mpr ⟨h0 p,
    by simpa only [Nat.cast_ofNat] using order hx fx p,
    by simpa only [Nat.cast_ofNat] using order hy fy p⟩
  simp [cost,h0 p,v]

theorem erdos_366_upper {n : ℕ} (hn : 0 < n) (hn₂ : IsKFull 2 n)
    (hn₃ : IsKFull 3 (n+1)) : n+1 < 2^509 := by
  have h := unit_gap (X:=(↑(n+1:ℕ):ℤ)) (Y:=-(n:ℤ)) (Z:=1)
    (by omega) (by omega) (by decide) (by omega)
    (by simpa only [Int.natAbs_natCast]) (by simpa only [Int.natAbs_neg,Int.natAbs_natCast])
  simpa only [Int.natAbs_natCast] using h

theorem reverse_upper {n : ℕ} (hn : 0 < n) (hn₃ : IsKFull 3 n)
    (hn₂ : IsKFull 2 (n+1)) : n < 2^509 := by
  have h := unit_gap (X:=(n:ℤ)) (Y:=-(↑(n+1:ℕ):ℤ)) (Z:=-1)
    (by omega) (by omega) (by decide) (by omega)
    (by simpa only [Int.natAbs_natCast]) (by simpa only [Int.natAbs_neg,Int.natAbs_natCast])
  simpa only [Int.natAbs_natCast] using h

end FixedGap
