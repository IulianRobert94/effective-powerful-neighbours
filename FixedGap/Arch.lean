/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Arch.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Packet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The archimedean estimate depends on the ratio, not the larger of the inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

open Real


variable {r x : ℂ} {B : ℂ} {M y : ℝ}

private theorem root_large (h : Fiber B r) (hx : ‖B‖ ≤ 8*M+16) (hr : 1 ≤ ‖r‖) :
    ‖r‖ ≤ 8*M+16 + 53 := by
  have eq : r^4 = B*r^3-8*r^3-18*r^2+27 := by
    unfold Fiber at h
    linear_combination h
  have a : 1 ≤ ‖r‖^3 := one_le_pow₀ hr
  have b := pow_le_pow_right₀ hr (show 2 ≤ 3 by decide)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ‖r‖^3)
  calc
    _ = ‖r^4‖ := by rw [norm_pow]; ring
    _ ≤ ‖B*r^3‖+‖(8:ℂ)*r^3‖+‖(18:ℂ)*r^2‖+‖(27:ℂ)‖ := by
      rw [eq]
      exact (norm_add_le ..).trans (add_le_add_left
        ((norm_sub_le ..).trans (add_le_add_left (norm_sub_le ..) _)) _)
    _ ≤ (8*M+16 + 53)*‖r‖^3 := by
      simp only [norm_mul,norm_pow]
      norm_num at hx ⊢
      nlinarith only [a,b,mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ‖r‖^3)]

private theorem root_small (h : Fiber B r) (hx : ‖B‖ ≤ 8*M+16) (hr : ‖r‖ ≤ 1) :
    ‖r‖⁻¹^3 ≤ 8*M+16 + 53 := by
  have eq : (27:ℂ) = r^4+8*r^3+18*r^2-B*r^3 := by
    unfold Fiber at h
    linear_combination -h
  have bd : ‖(27:ℂ)‖ ≤ ‖r^4‖ + ‖(8:ℂ)*r^3‖ + ‖(18:ℂ)*r^2‖ + ‖B*r^3‖ := by
    conv_lhs => rw [eq]
    exact (norm_sub_le ..).trans (add_le_add_left
      ((norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)) _)
  simp only [norm_mul,norm_pow] at bd
  norm_num at bd hx
  have a : ‖r‖^4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
  have b : ‖r‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
  have pos := norm_pos_iff.mpr h.nonzero
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith only [a,b,bd,show 0 ≤ ‖r‖^3 by positivity,
    mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ‖r‖^3)]

private theorem root_upper (hM : 2^75 ≤ M) (hy : 0 ≤ y) (h : y ≤ 8*M+16+53) :
    y^((1:ℝ)/6) + 1 ≤ 1.415*M^((1:ℝ)/6) := by
  have mp : 0 < M := by linarith
  have rt := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3000^6)
    (show (3000:ℝ)^6 ≤ M by linarith) (by norm_num : (0:ℝ) ≤ 1/6)
  rw [← rpow_natCast_mul (by norm_num),show ((6:ℕ):ℝ)*(1/6) = 1 by norm_num,
    rpow_one] at rt
  have b := Real.rpow_le_rpow hy (show y ≤ 1.4145^6*M by linarith)
    (by norm_num : (0:ℝ) ≤ 1/6)
  rw [Real.mul_rpow (by norm_num) mp.le,← rpow_natCast_mul (by norm_num),
    show ((6:ℕ):ℝ)*(1/6) = 1 by norm_num,rpow_one] at b
  linarith

private theorem fourth (y : ℂ) :
    ‖y‖^((2:ℝ)/Shape.hex.n) = ‖y^4‖^((1:ℝ)/6) := by
  rw [norm_pow,← rpow_natCast_mul (norm_nonneg _)]
  norm_num [Shape.n]

theorem archimedean (h : Fiber B r) (hx : ‖B‖ ≤ 8*M+16) (le : 2^75 ≤ M) (e : x^4 = r) :
    log (‖x‖^((2:ℝ)/Shape.hex.n)+‖x/r‖^((2:ℝ)/Shape.hex.n)) ≤
        log 1.415 + log M/6 := by
  have nr := h.nonzero
  have mp : 0 < M := by linarith
  have power : (x/r)^4 = r⁻¹^3 := by
    rw [div_pow,e]
    field_simp
  have z := norm_pos_iff.mpr nr
  rw [fourth,fourth,power,e,norm_pow,norm_inv]
  have ub : ‖r‖^((1:ℝ)/6)+(‖r‖⁻¹^3)^((1:ℝ)/6) ≤ 1.415*M^((1:ℝ)/6) := by
    rcases le_total 1 ‖r‖ with hi|sm
    · have l : ‖r‖⁻¹^3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hi)
      exact (add_le_add le_rfl (rpow_le_one (by positivity) l (by norm_num))).trans
        (root_upper le z.le (root_large h hx hi))
    · rw [add_comm]
      exact (add_le_add le_rfl (rpow_le_one z.le sm (by norm_num))).trans
        (root_upper le (by positivity) (root_small h hx sm))
  have g := log_le_log (by positivity) ub
  rw [log_mul (by norm_num) (by positivity),log_rpow mp] at g
  linarith


variable {X Y Z : ℤ} {u : ℂ}

theorem Lift.arch_coeff (h : Lift X Y Z u) (big : 2^75 ≤ M)
    (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) : ‖coeff u‖ ≤ 8*M+16 := by
  have eq : u^2 = 1 + (-(X:ℂ)/Z) := by linear_combination h.second
  have rb : ‖u‖^2 ≤ 1 + (X.natAbs:ℝ)/Z.natAbs := by
    rw [← norm_pow,eq]
    simpa [norm_div] using norm_add_le (1:ℂ) (-(X:ℂ)/Z)
  have size : ‖u‖ ≤ M+1 := by nlinarith
  unfold coeff
  rw [norm_mul,norm_pow]
  norm_num
  have v := norm_sub_le (1:ℂ) u
  rw [norm_one] at v
  linarith

theorem bound_signed {v : Qbar} {r : Fin 4 → Qbar} {a : Idx → Qbar}
    (h : Lift X Y Z v) (f : Four (coeff v) r) (ha : ∀ i, a i^4 = signed r i)
    (big : 2^75 ≤ M) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2)
    (i : Idx) (σ : Qbar →+* ℂ) :
    log (‖σ (a i)‖^((2:ℝ)/hex.n)+‖σ (a i/signed r i)‖^((2:ℝ)/hex.n)) ≤
        log 1.415 + log M/6 := by
  rw [map_div₀]
  have z : σ (a i)^4 = σ (signed r i) := by rw [← map_pow,ha]
  have u := (f.fiber i.2).map σ
  have w := ((f.flip (coeff_sum v)).fiber i.2).map σ
  rw [map_coeff] at u w
  unfold signed at z ⊢
  split_ifs at z ⊢
  · exact archimedean u ((h.map σ).arch_coeff big hx) big z
  · exact archimedean w ((h.flip.map σ).arch_coeff big hx) big z

end FixedGap
