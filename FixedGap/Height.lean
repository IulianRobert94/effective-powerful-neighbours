/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Height.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Arch
import OAI.NumberTheory.Beal.Cyclic.Shape
import Brocard.Large
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An effective inequality over all primitive signed triples, with a pointwise upper budget for the exceptional primes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

open Real
variable {X Y Z : ℤ} {M t : ℝ} {w : Nat.Primes → ℝ}

def revenue (X Z : ℤ) (w : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ :=
  0.100065*ν p X-1/12*ν p Z - w p - 1.06*δ p - 1.517*γ p

theorem revenue_sum (h : HasPrimeSum w t) :
    HasPrimeSum (revenue X Z w)
      (0.100065*log X.natAbs-1/12*log Z.natAbs - t - 1.06*log 2 - 1.517*log 3) :=
  (((((HasPrimeSum.factorization X.natAbs).const_mul 0.100065).sub
    ((HasPrimeSum.factorization Z.natAbs).const_mul (1/12))).sub h).sub
    (HasPrimeSum.two.const_mul 1.06)).sub (HasPrimeSum.three.const_mul 1.517)

theorem expense :
    log 1.415 + hex.delta + max 0 (log 24 + budget q) +
      1.06*log 2 + 1.517*log 3 ≤ 5.895 := by
  unfold delta budget q
  rw [max_def]
  split_ifs <;> norm_num [Shape.e] <;> beal_num

theorem height (s : Data X Y Z) (hw : HasPrimeSum w t)
    (cover : ∀ p, cost X Y Z p ≤ w p)
    (big : 2^75 ≤ M) (hx : (X.natAbs:ℝ)/Z.natAbs ≤ M^2) :
    0.100065*log X.natAbs - 1/12*log Z.natAbs ≤ log M/6 + 5.895 + t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((Y:Qbar)/Z) (by decide : 0 < 2)
  have h := s.lift hv
  obtain ⟨r,f⟩ := four_exist (coeff v)
  obtain ⟨u,hu⟩ := hex.exists_root Qbar
  obtain ⟨R,hcard,stable,avoid,mem⟩ := envelope s h f u
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (signed r i) (by decide : 0 < 4)
  have inside (i) : a i/(a i/signed r i) ∈ R := by
    rw [ratio (ha i) (f.signed_ne i)]
    exact mem i
  have sg := revenue_sum (X:=X) (Z:=Z) hw
  have ge := Brocard.spectral_input hex u R a (fun i => a i/signed r i)
    q (log 1.415 + log M/6) (revenue X Z w) (fun _ => 0)
    hu stable avoid inside (by norm_num [q]) sg.fin HasPrimeSum.zero.fin
    (bound_signed h f ha big hx) (by
      intro p σ
      obtain ⟨D,uD,dD⟩ := place s h f ha p σ
      refine ⟨D,uD,le_trans ?_ dD⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold revenue localGain
      linarith only [cover p]) (by
      rw [HasPrimeSum.zero.eq]
      have m := log_le_log (by norm_num) big
      rw [log_pow,Nat.cast_ofNat] at m
      have l : 0.345 ≤ log 1.415 := by beal_num
      linarith only [m,log_two_gt_d9,l])
  have rc : 0 < R.card := Finset.card_pos.mpr ⟨_,mem (true,0)⟩
  have frame : log ((hex.n:ℝ)*R.card/2) ≤ log 24 := by
    apply log_le_log
    · have hp := hex.n_pos
      positivity
    · have bound : (R.card:ℝ) ≤ 16 := by exact_mod_cast hcard
      norm_num [Shape.n]
      linarith
  have cmp := max_le_max (le_refl (0:ℝ)) (add_le_add_left frame (budget q))
  rw [sg.eq] at ge
  linarith only [ge,cmp,expense]

end FixedGap
