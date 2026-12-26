/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.DualPlace
import Brocard.Large
import OAI.NumberTheory.Beal.Cyclic.Shape
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The second inequality prevents the gap from dominating the two summands. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

namespace TwoPoints
open Real
variable {X Y Z : ℤ} {M : ℝ}

theorem pay_sum : HasPrimeSum (pay Z)
    (0.01548*log Z.natAbs - log 2 - log 3/2) :=
  (((HasPrimeSum.factorization Z.natAbs).const_mul 0.01548).sub HasPrimeSum.two).sub
    (HasPrimeSum.three.div_const 2)

theorem expense :
    log 4 + hex.delta + max 0 (log 3 + budget level) + log 2 + log 3/2 ≤ 3.666 := by
  unfold delta budget level
  rw [max_def]
  split_ifs <;> norm_num [Shape.e] <;> beal_num

theorem complementary (s : Data X Y Z) (o : Orders X Y Z)
    (big : 2^18 ≤ M) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    0.01548*log Z.natAbs ≤ 2/3*log M + 3.666 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((Y:Qbar)/Z) (by decide : 0 < 2)
  have h := s.lift hv
  obtain ⟨u,hu⟩ := hex.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := pair s h u
  have cap : HasPrimeSum δ (log 2) := HasPrimeSum.two
  have ge := Brocard.spectral_input hex u R (fun _ : Unit => 1+v) (fun _ => v-1)
    level (log 4 + 2/3*log M) (pay Z) δ
    hu stable avoid (fun _ => mem) (by norm_num [level]) pay_sum.fin cap.fin
    (by
      intro _ σ
      rw [map_add,map_sub,map_one]
      exact arch_term s (h.map σ) big hx) (by
      intro p σ
      obtain ⟨g,b,c,d⟩ := branch (p:=p) s (h.map σ) o
      refine ⟨fun _ => g,?_,?_⟩
      · intro _
        rw [map_add,map_sub,map_one]
        exact ⟨b,c⟩
      · simpa [map_add,map_sub] using d) (by
      rw [cap.eq]
      have m := log_le_log (by norm_num) big
      rw [log_pow,Nat.cast_ofNat] at m
      have l : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
      linarith only [m,log_two_gt_d9,l])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem⟩
  have frame : log ((hex.n:ℝ)*R.card/2) ≤ log 3 := by
    apply log_le_log
    · have hp := hex.n_pos
      positivity
    · have bound : (R.card:ℝ) ≤ 2 := by exact_mod_cast hcard
      norm_num [Shape.n]
      linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left frame (budget level))
  rw [pay_sum.eq] at ge
  linarith only [ge,cmp,expense]
end TwoPoints
end FixedGap
