/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Odd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The prime 2. Separate contact of order greater than one from common shallow contact. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

namespace Side

variable {p : Nat.Primes} {B E r : PadicAlgCl p.val} {j x y l k a b d e : ℝ} {X Z : ℤ}

private theorem smaller (h : Side p B r j x l 0 a b d)
    (hp : δ p = 1) (hb : b < 2) : a = b := by
  rcases h.gap with eq|eq
  · exact eq
  · linarith [min_le_right a b]

variable (h : Side p B r j x l 0 a b d)
    (w : Side p E (-r) j y k 0 d e a)
    (hp : δ p = 1) (hm : x+y = 6+ν p X-ν p Z)
    (cop : ν p X = 0 ∨ ν p Z = 0)
    (ok : j = 0 → ν p X = 0 ∨ 3 ≤ ν p X)

include h w hp hm cop

private theorem close_two (hb : 1 < b) : Paid p r (demand p j (ν p Z) 0 b e) := by
  have two' : p.val = 2 := by simpa [δ] using hp
  have hg : γ p = 0 := by norm_num [γ,two']
  have he := w.vb.unique (h.opposite (by linarith))
  have hd := w.smaller hp (by linarith)
  have hy : y = 4 := by linarith [w.mass]
  have ha : 1 < a := by
    rcases h.gap with u|u
    · linarith
    · linarith [min_le_left a b]
  have hx : 4 < x := by linarith [h.mass]
  have hl := h.rule.even hp (.inr hx)
  have hz : ν p Z = 0 := cop.resolve_left (by linarith [nonneg p Z])
  rw [demand_even hp,hz]
  have co := penalty_zero_nonneg j
  by_cases uu : 2 < b
  · obtain ⟨aa,_,_,_⟩ := h.near (by linarith)
    have v : JExact (r-1) b (b-2) := by apply h.minus_jet <;> linarith
    exact (dyadic_pair two' uu v).mono (by linarith)
  have le : b ≤ a := by
    rcases h.gap with u|u
    · linarith
    · linarith [min_le_left a b]
  have lo : 5/4 ≤ b := by
    by_contra! hsmall
    have same := h.smaller hp (by linarith)
    rcases integer_cases p X with v|v|v|v <;> linarith [h.mass]
  have v : JExact r 0 (0-(2-b)) := by
    apply h.jet (by linarith)
    apply h.plus_jet <;> linarith
  refine idle_pair v (by linarith) (by linarith) ?_
  rw [abs_zero]
  linarith

include ok

private theorem shallow_two (hb : b ≤ 1) (he : e ≤ 1) :
    Paid p r (demand p j (ν p Z) 0 b e) := by
  have gh : γ p = 0 := by
    have two' : p.val = 2 := by simpa [δ] using hp
    norm_num [γ,two']
  have ha := h.smaller hp (by linarith)
  have hd := w.smaller hp (by linarith)
  have eq : b = e := by
    by_contra v
    have u := h.vb.sub_of_ne w.vb.neg v
    rw [show r-1 - -(-r-1) = -2 by ring] at u
    have t := u.unique (two p).neg
    apply v
    linarith [min_le_left b e,min_le_right b e]
  have hx : x = 4*b := by linarith [h.mass]
  have hy : y = 4*b := by linarith [w.mass]
  have lb : 0 ≤ b := (h.middle le_rfl gh.ge).2.1
  have pr : JExact r 0 (0-l) := by
    apply h.direct <;> norm_num <;> linarith [h.rule.floor hp]
  rw [demand_even hp]
  have amount : 0.40026*(b+e)-1.66039-penalty j (ν p Z) ≤ -l := by
    by_cases hz : ν p Z = 0
    · rw [hz]
      by_cases good : j = 0
      · have ll := h.rule.even hp (.inl good)
        rcases ok good with v|v <;> linarith [penalty_zero_nonneg j]
      · have ll := h.rule.shallow hp (by linarith [nonneg p X])
        rw [penalty,ite_eq_left rfl,ite_eq_right good]
        linarith
    · have h0 := cop.resolve_right hz
      rw [penalty,ite_eq_right hz,poleCost, max_eq_left (by linarith : 0 ≤ 6-ν p Z),
        max_eq_left (by linarith : 0 ≤ 18-ν p Z)]
      unfold margin
      linarith [h.rule.coarse]
  exact idle_pair pr h.rule.pos (by linarith [h.rule.pos]) (by rw [abs_zero]; linarith)

theorem even_paid : Paid p r (demand p j (ν p Z) 0 b e) := by
  by_cases hb : 1 < b
  · exact h.close_two w hp hm cop hb
  by_cases he : 1 < e
  · have u : Side p B (- -r) j x l 0 a b d := by rwa [neg_neg]
    rw [demand_flip]
    simpa only [neg_neg] using
      (w.close_two u hp (by rw [add_comm]; exact hm) cop he).flip
  exact h.shallow_two w hp hm cop ok (le_of_not_gt hb) (le_of_not_gt he)

end Side
end FixedGap
