/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Combine all local cases. No order restrictions on the primitive inputs are needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

variable {p : Nat.Primes} {X Y Z : ℤ}

theorem point_paid {u r : PadicAlgCl p.val} (s : Data X Y Z) (h : Lift X Y Z u)
    (f : Fiber (coeff u) r) :
    Paid p r (demand p (tag p X Y Z) (ν p Z) (padVal r) (padVal (r-1)) (padVal (r+1))) := by
  obtain ⟨x,y,l,k,mass,rx,ry,jb,je⟩ := h.controls s
  obtain ⟨a,d,b,w⟩ := sides (coeff_sum u) f rx ry jb je
  have cop := s.primitive p
  have hm := nonneg p X
  by_cases nl : padVal r < 0
  · exact b.left_paid w mass cop hm nl
  by_cases nr : γ p < padVal r
  · exact b.right_paid w mass cop hm nr
  have lo := le_of_not_gt nl
  have hi := le_of_not_gt nr
  have ok : tag p X Y Z = 0 → ν p X = 0 ∨ 3 ≤ ν p X := fun hj => (tag_zero.mp hj).2.1
  rcases delta_cases p with hp|hp
  · have hx := (b.middle lo hi).2.2.2
    have hy := (w.middle lo hi).2.2.2
    have hz : ν p Z = 0 := by rcases cop with v|v <;> linarith [nonneg p Z]
    rw [hz]
    exact b.odd_paid w hp (by linarith) ok lo hi
  · have two' : p.val = 2 := by simpa [δ] using hp
    have hg : γ p = 0 := by norm_num [γ,two']
    have c0 : padVal r = 0 := by linarith
    rw [c0] at b w ⊢
    exact b.even_paid w hp (by linarith) cop ok

def cost (X Y Z : ℤ) (p : Nat.Primes) : ℝ :=
  if ν p Z = 0 then (if tag p X Y Z = 0 then 0 else 2/3) else poleCost (ν p Z)

theorem cost_eq (X Y Z : ℤ) (p : Nat.Primes) :
    cost X Y Z p = penalty (tag p X Y Z) (ν p Z) + margin*ν p Z := by
  unfold cost penalty
  split_ifs <;> first | ring1 | simp_all

def localGain (X Y Z : ℤ) (p : Nat.Primes) : ℝ :=
  0.100065*ν p X-1/12*ν p Z - cost X Y Z p - 1.06*δ p - 1.517*γ p

theorem sum_demand (s t u : Fin 4 → ℝ)
    (cc : (∑ i, s i) = 3*γ p)
    (bb : (∑ i, t i) + (∑ i, u i) = 6*δ p+ν p X-ν p Z) :
    (∑ i, (demand p (tag p X Y Z) (ν p Z) (s i) (t i) (u i) + pad (s i))) =
      4*localGain X Y Z p := by
  simp only [demand,sub_add_cancel,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,cc,bb,localGain,cost_eq,margin]
  ring

end FixedGap
