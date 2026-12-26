/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Dual
import Brocard.Large
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An independent two-point cyclic comparison controlling the height of the gap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

namespace TwoPoints
open Real
variable {X Y Z : ℤ} {p : Nat.Primes} {M : ℝ}

theorem distinct {K : Type*} [Field K] [CharZero K] {u : K} (d : Data X Y Z)
    (h : Lift X Y Z u) : 1-u ≠ 0 ∧ 1+u ≠ 0 := by
  refine ⟨(mul_ne_zero_iff.mp (h.valid d)).2,?_⟩
  rw [← sub_neg_eq_add]
  exact (mul_ne_zero_iff.mp (h.flip.valid d)).2

theorem branch {u : PadicAlgCl p.val} (s : Data X Y Z) (h : Lift X Y Z u)
    (o : Orders X Y Z) :
    ∃ g, hex.Local p level ((1+u)/(u-1)) g ∧
      hex.padMin (1+u) (u-1) ≤ δ p ∧ pay Z p ≤ g+hex.padMin (1+u) (u-1) := by
  obtain ⟨a,b⟩ := distinct s h
  have ht := vExact_padVal a
  have hs := vExact_padVal b
  have eq : padVal (u-1) = padVal (1-u) := by rw [← neg_sub,ht.neg.padVal]
  have dp := (depth_control h s ht hs).1
  have v : ∃ g, hex.Local p level ((1+u)/(u-1)) g ∧
      pay Z p ≤ g+2/3*min (padVal (1+u)) (padVal (1-u)) := by
    rcases o.z p with n|n
    · rcases o.x p with m|m
      · exact unit_side h s o ht hs n m
      · exact cube_side h s ht hs n m
    · exact major_gap h s ht hs n
  obtain ⟨g,bg,cg⟩ := v
  refine ⟨g,bg,?_,?_⟩ <;> norm_num only [padMin,n,Nat.cast_ofNat,eq]
  · rw [min_comm]
    linarith [(marks p).1]
  · exact cg

def ratio {K : Type*} [Field K] (u : K) := (1+u)/(u-1)

theorem inv_ratio (u : Qbar) : (ratio u)⁻¹ = ratio (-u) := by
  unfold ratio
  rw [inv_div,show 1+ -u = -(u-1) by ring, show -u-1 = -(1+u) by ring,neg_div_neg_eq]

theorem safe {u : Qbar} (s : Data X Y Z) (h : Lift X Y Z u) :
    ratio u ≠ 0 ∧ ratio u ≠ 1 ∧ ratio u ≠ -1 := by
  have hu : u ≠ 0 := by
    have d := h.first
    have nz : (Y:Qbar)/Z ≠ 0 := div_ne_zero (by exact_mod_cast s.hy) (by exact_mod_cast s.hz)
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at d
    exact nz d.symm
  obtain ⟨t,a⟩ := distinct s h
  have v : u-1 ≠ 0 := by rwa [← neg_sub,neg_ne_zero]
  unfold ratio
  refine ⟨div_ne_zero a v,fun e => ?_,fun e => ?_⟩
  · have d := (div_eq_iff v).mp e
    have w : (2:Qbar) = 0 := by linear_combination d
    norm_num at w
  · have d := (div_eq_iff v).mp e
    apply hu
    linear_combination d/2

theorem pair {u : Qbar} (s : Data X Y Z) (h : Lift X Y Z u) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 2 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ ratio u ∈ R := by
  classical
  let R : Finset Qbar := {ratio u,ratio (-u)}
  have mem (z : Qbar) : z ∈ R ↔ z = ratio u ∨ z = ratio (-u) := by simp [R]
  have inv (z : Qbar) (hz : z ∈ R) : z⁻¹ ∈ R := by
    rw [mem] at hz ⊢
    rcases hz with h'|h' <;> simp [h',inv_ratio]
  have stab (σ : Qbar →+* Qbar) : σ (ratio u) ∈ R := by
    have e : (σ u)^2 = u^2 := by rw [(h.map σ).first,h.first]
    rw [mem]
    simp only [ratio,map_div₀,map_add,map_one,map_sub]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with v|v
    · exact .inl (by rw [v])
    · exact .inr (by rw [v])
  refine ⟨R,?_,?_,?_,(mem _).mpr (.inl rfl)⟩
  · exact (Finset.card_insert_le ..).trans (by simp)
  · intro t ht σ
    have closed : σ t ∈ R := by
      rcases (mem _).mp ht with d|d
      · rw [d]; exact stab σ
      · rw [d,← inv_ratio,map_inv₀]; exact inv _ (stab σ)
    exact ⟨fun _ => closed,fun _ => inv _ closed⟩
  · intro t ht
    rcases (mem _).mp ht with d|d
    · rw [d]; exact safe s h
    · rw [d]; exact safe s h.flip

theorem arch_term {u : ℂ} (s : Data X Y Z) (h : Lift X Y Z u) (big : 2^18 ≤ M)
    (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    log (‖1+u‖^((2:ℝ)/hex.n)+‖u-1‖^((2:ℝ)/hex.n)) ≤ log 4 + 2/3*log M := by
  have mp : 0 < M := by linarith
  have eq : u^2 = 1 + (-(X:ℂ)/Z) := by linear_combination h.second
  have rb : ‖u‖^2 ≤ 1 + (X.natAbs:ℝ)/Z.natAbs := by
    rw [← norm_pow,eq]
    simpa [norm_div] using norm_add_le (1:ℂ) (-(X:ℂ)/Z)
  have size : ‖u‖ ≤ M+1 := by nlinarith
  have term {z : ℂ} (hz : ‖z‖ ≤ 2*M) : ‖z‖^((2:ℝ)/hex.n) ≤ 2*M^((2:ℝ)/3) := by
    norm_num only [n,Nat.cast_ofNat]
    have v := rpow_le_rpow (norm_nonneg _) hz (by norm_num : (0:ℝ) ≤ 2/3)
    rw [Real.mul_rpow (by norm_num) mp.le] at v
    exact v.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))
  have a := norm_add_le (1:ℂ) u
  have b := norm_sub_le u 1
  rw [norm_one] at a b
  have v := term (by linarith : ‖1+u‖ ≤ 2*M)
  have w := term (by linarith : ‖u-1‖ ≤ 2*M)
  have lt : 0 < ‖1+u‖^((2:ℝ)/hex.n)+‖u-1‖^((2:ℝ)/hex.n) := by
    have p' := norm_pos_iff.mpr (distinct s h).2
    positivity
  have conclusion := log_le_log lt ((add_le_add v w).trans_eq
    (by ring : _ = 4*M^((2:ℝ)/3)))
  rwa [log_mul (by norm_num) (by positivity),log_rpow mp] at conclusion
end TwoPoints
end FixedGap
