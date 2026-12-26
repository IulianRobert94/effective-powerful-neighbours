/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Poles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Integral roots at odd primes, with an explicit tax for shallow contacts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

theorem integer_cases (p : Nat.Primes) (X : ℤ) :
    ν p X = 0 ∨ ν p X = 1 ∨ ν p X = 2 ∨ 3 ≤ ν p X := by
  unfold ν
  norm_cast
  omega

namespace Side
variable {p : Nat.Primes} {B E r : PadicAlgCl p.val} {j x y l k a b c d e : ℝ} {X Y Z : ℤ}
variable (h : Side p B r j x l c a b d)
    (w : Side p E (-r) j y k c d e a)
    (hp : δ p = 0) (hm : x+y = ν p X)
    (ok : j = 0 → ν p X = 0 ∨ 3 ≤ ν p X)

include h w hp hm ok

private theorem odd_marked (hb : 0 < b) : Paid p r (demand p j 0 c b e) := by
  obtain ⟨ha,hc,hd,hx⟩ := h.near (by linarith)
  have he := w.vb.unique (h.opposite (by linarith))
  have hy : y = 0 := by linarith [w.mass]
  have eg : b = ν p X := by linarith
  have hg := (marks p).2.1
  have hm' := h.rule.odd hp
  have J : JExact (r-1) b (b-1) := by apply h.minus_jet <;> linarith
  rw [demand_odd hp hc.ge,hc,he,hp]
  by_cases large : 3 ≤ b
  · exact (triple_pair large J).mono (by linarith [penalty_zero_nonneg j])
  have hj : j ≠ 0 := fun q => by rcases ok q with v|v <;> linarith
  rw [penalty,ite_eq_left rfl,ite_eq_right hj]
  have small : b = 1 ∨ b = 2 := by
    rcases integer_cases p X with v|v|v|v <;> first | left; linarith | right; linarith
  by_cases sp : b = 2 ∧ γ p = 0
  · exact (double_pair sp.2 sp.1 J).mono (by linarith [sp.1])
  have bd := from_minus J (hc ▸ h.vr : VExact p.val r 0)
    (by rcases small with v|v <;> linarith)
  have v : JExact r 0 (0-0) := by simpa using bd
  have cut : 0.40026*(b+0)-0.10039*0-1.0667075*γ p-2/3 ≤ -γ p/2 := by
    rcases small with u|u
    · linarith
    have hh : γ p ≠ 0 := fun d => sp ⟨u,d⟩
    have hh' : γ p = 1 := by unfold γ at hh ⊢; split_ifs at * <;> simp_all
    linarith
  exact idle_pair v (by norm_num) cut (by simpa using cut)

private theorem odd_unmarked (lo : 0 ≤ c) (hi : c ≤ γ p)
    (hb : b = 0) (he : e = 0) (ord : d ≤ a) : Paid p r (demand p j 0 c b e) := by
  obtain ⟨ha,_,hd,_⟩ := h.middle lo hi
  have dd : d = c := by
    rcases hi.eq_or_lt with hh|hh
    · linarith [h.other_le ord]
    · exact h.vd.unique (h.vr.sub_of_lt (three p).bound hh)
  have hy : y = 0 := by linarith [w.mass]
  have eq : 3*a = ν p X+3*c := by linarith [h.mass]
  have cost := penalty_zero_nonneg j
  have price : l ≤ a-c+penalty j 0 := by
    by_cases hj : j = 0
    · rcases ok hj with u|u
      · linarith [h.rule.idle hp hj (by linarith)]
      · linarith [h.rule.odd hp]
    · rw [penalty,ite_eq_left rfl,ite_eq_right hj]
      rcases val_cases p X with u|u|u
      · linarith [h.rule.half hp (by linarith)]
      · linarith [h.rule.odd hp]
      · linarith [h.rule.odd hp]
  have pr : JExact r c (c-(c+penalty j 0)) := by
    apply h.jet (by linarith)
    apply h.plus_jet <;> linarith
  rw [demand_odd hp lo,hb,he]
  refine idle_pair pr (by linarith) (by linarith) ?_
  rw [abs_of_nonneg lo]
  linarith

theorem odd_paid (lo : 0 ≤ c) (hi : c ≤ γ p) : Paid p r (demand p j 0 c b e) := by
  have u := h.middle lo hi
  have v := w.middle lo hi
  have z : Side p B (- -r) j x l c a b d := by rwa [neg_neg]
  have q : y + x = ν p X := by linarith
  by_cases hb : 0 < b
  · exact h.odd_marked w hp hm ok hb
  by_cases he : 0 < e
  · rw [demand_flip]
    simpa only [neg_neg] using (w.odd_marked z hp q ok he).flip
  rcases le_total d a with da|ad
  · exact h.odd_unmarked w hp hm ok lo hi (by linarith) (by linarith) da
  rw [demand_flip]
  simpa only [neg_neg] using
    (w.odd_unmarked z hp q ok lo hi (by linarith) (by linarith) ad).flip

end Side
end FixedGap
