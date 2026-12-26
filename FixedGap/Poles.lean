/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The two pole types and their common charge at primes of the gap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

variable {p : Nat.Primes} {z j m c : ℝ}

private theorem lower_slope (hz : 6 < z) : 3-z/6 ≤ 1.56 + 3*slope z := by
  by_cases e : z ≤ 18
  · have eq : slope z * z = 3/2 - z/12 := by
      unfold slope
      rw [ite_eq_right (by linarith : ¬ z ≤ 0),ite_eq_right hz.not_ge,ite_eq_left e,
        div_mul_cancel₀ _ (by linarith)]
    apply le_of_mul_le_mul_right _ (by linarith : 0 < z)
    nlinarith only [eq,hz,sq_nonneg (z-6)]
  · linarith [(slope_bounds z).1]

private theorem left_amount (hc : c < 0) (e : z = 6*δ p-2*c) :
    demand p j z c c c ≤ -γ p/2 ∧
    demand p j z c c c ≤ -γ p/2-(1+δ p)+|c|/3 := by
  have hd := (marks p).1
  have hg := (marks p).2.1
  have hp : 0 < z := by linarith
  have tax : γ p/2 ≤ (1.517-3*(0.60039+slope z)/4)*γ p :=
    by nlinarith only [hg,mul_le_mul_of_nonneg_right (slope_bounds z).2 hg]
  have bal := congrArg (slope z * ·) e
  have le := le_max_left (1-z/6) (0:ℝ)
  have hi := le_max_right (1-z/6) (0:ℝ)
  unfold demand pad penalty margin
  rw [min_eq_left (by linarith : c/6 ≤ -c/2),ite_eq_right hp.ne',pole_left hp,abs_of_neg hc]
  rcases delta_cases p with v|v
  · rw [v] at e bal ⊢
    constructor <;> linarith only [e,bal,le,hi,tax]
  · rw [v] at e bal ⊢
    have hu := lower_slope (by linarith : 6 < z)
    constructor <;> linarith only [e,bal,le,hi,tax,hu,(slope_bounds z).1]

private theorem right_amount (hc : γ p < c) (e : z = 6*δ p+6*(c-γ p)) :
    demand p j z c 0 0 ≤ -γ p/2 ∧
    demand p j z c 0 0 ≤ -γ p/2-(1+δ p+γ p)+|c|/3 := by
  have hd := (marks p).1
  have hg := (marks p).2.1
  have hp : 0 < z := by linarith
  have tax := mul_nonneg (slope_bounds z).1 hg
  have cost := mul_le_mul_of_nonneg_right (slope_bounds z).2 hd
  have bal := congrArg (slope z * ·) e
  have le := le_max_left (1-z/18) (0:ℝ)
  have hi := le_max_right (1-z/18) (0:ℝ)
  unfold demand pad penalty margin
  rw [min_eq_right (by linarith : -c/2 ≤ c/6),ite_eq_right hp.ne',pole_right hp,
    abs_of_pos (by linarith : 0 < c)]
  constructor <;> linarith only [e,bal,le,hi,tax,cost,hd,hg]

namespace Side
variable {B E r : PadicAlgCl p.val} {x y l k a b d e : ℝ}
variable (h : Side p B r j x l c a b d)
    (w : Side p E (-r) j y k c d e a)
    (mass : x+y = 6*δ p + m - z)
    (cop : m=0 ∨ z=0)
    (hm : 0 ≤ m)
include h w mass cop hm

theorem left_paid (hc : c < 0) : Paid p r (demand p j z c b e) := by
  obtain ⟨ha,hb,hd,hx⟩ := h.leftPole hc
  obtain ⟨_,he,_,hy⟩ := w.leftPole hc
  have hp := (marks p).1
  have hg := (marks p).2.1
  have hh := h.rule.pole (by linarith)
  have bound : JExact r c (c-(1+δ p)) := by
    apply h.direct <;> first | rw [min_eq_left hc.le]; linarith | linarith
  have eq : z = 6*δ p-2*c := by rcases cop with v|v <;> linarith
  rw [hb,he]
  exact idle_pair bound (by linarith) (left_amount hc eq).1 (left_amount hc eq).2

theorem right_paid (hc : γ p < c) : Paid p r (demand p j z c b e) := by
  obtain ⟨ha,hb,hd,hx⟩ := h.rightPole hc
  obtain ⟨_,he,_,hy⟩ := w.rightPole hc
  have hp := (marks p).1
  have hg := (marks p).2.1
  have hh := h.rule.pole (by linarith)
  have bound : JExact r c (c-(1+δ p+γ p)) := by
    apply h.direct <;> first | rw [min_eq_right (by linarith : 0 ≤ c)]; linarith | linarith
  have eq : z = 6*δ p+6*(c-γ p) := by rcases cop with v|v <;> linarith
  rw [hb,he]
  exact idle_pair bound (by linarith) (right_amount hc eq).1 (right_amount hc eq).2

end Side
end FixedGap
