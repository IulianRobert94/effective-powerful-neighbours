/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Gap
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Complementary estimate at the gap via the two ratios (1+u)/(u-1) and its inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

namespace TwoPoints

def level : ℝ := 15/8

def pay (Z : ℤ) (p : Nat.Primes) : ℝ :=
  0.01548*ν p Z - δ p - γ p/2

variable {p : Nat.Primes} {u : PadicAlgCl p.val} {X Y Z : ℤ} {s t : ℝ}

structure Orders (X Y Z : ℤ) : Prop where
  x (p : Nat.Primes) : ν p X = 0 ∨ 3 ≤ ν p X
  y (p : Nat.Primes) : ν p Y = 0 ∨ 2 ≤ ν p Y
  z (p : Nat.Primes) : ν p Z = 0 ∨ 13 ≤ ν p Z

theorem depth_control (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t) (hs : VExact p.val (1+u) s) :
    (min t s ≤ δ p) ∧ (t = s ∨ min t s = δ p) ∧ t+s = ν p X - ν p Z := by
  obtain ⟨eq,a⟩ := h.distances d ht hs
  have b := ht.bound.sub_min hs.neg.bound
  rw [show 1-u - -(1+u) = 2 by ring] at b
  exact ⟨(two p).bound_iff.mp b,a,eq⟩

private theorem score_short :
    0.69763 ≤ score level (hex.weightLog true) 1 (11/13) := by
  simp [level,score,weightLog]
  beal_num

theorem major_gap (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t) (hs : VExact p.val (1+u) s) (hz : 13 ≤ ν p Z) :
    ∃ g, hex.Local p level ((1+u)/(u-1)) g ∧
      pay Z p ≤ g+2/3*min s t := by
  have hp := (marks p).1
  obtain ⟨_,a,eq⟩ := depth_control h d ht hs
  have hx := (d.primitive p).resolve_right (by linarith)
  have st : t=s := by
    rcases a with v|v
    · exact v
    · linarith [min_le_left t s,min_le_right t s]
  have v := h.coarseJet d ht
  rw [min_eq_left (by linarith : t ≤ 0)] at v
  have w := (JExact.two_of (two p)).neg
  have w' : JExact (-2:PadicAlgCl p.val) (δ p) (δ p-(1+δ p)) := w.mono (by linarith)
  have e := w'.div_loss v
  rw [show -2/(1-u) = (1+u)/(u-1)-1 by
    have ne := ht.ne
    rw [show u-1 = -(1-u) by ring]
    field_simp
    ring] at e
  have le : JBound ((1+u)/(u-1)-1) (ν p Z/2) (ν p Z/2-1) :=
    e.bound.mono (by linarith) (by linarith)
  refine ⟨0.69763*(ν p Z/2)-γ p/2,?_,?_⟩
  · apply Local.scaled true (ν p Z/2-2*γ p) (11/13) 0.69763 le _ _
      (by norm_num) (by norm_num) _ _ score_short
    all_goals by_cases h3 : p.val = 3 <;> norm_num [vd,vf,depth,wild,n,γ,h3] <;> linarith
  · rw [min_eq_left st.ge]
    unfold pay
    linarith

theorem cube_side (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t) (hs : VExact p.val (1+u) s)
    (hz : ν p Z = 0) (hx : 3 ≤ ν p X) :
    ∃ g, hex.Local p level ((1+u)/(u-1)) g ∧
      pay Z p ≤ g+2/3*min s t := by
  have hp := (marks p).1
  have hi := (two p).two_le
  obtain ⟨sm,a,eq⟩ := depth_control h d ht hs
  have e : min t s = δ p := by
    rcases a with v|v
    · rw [v,min_self] at sm; linarith
    · exact v
  have vt := (h.factors d ht (by linarith) (by linarith)).neg
  rw [neg_sub] at vt
  rw [← sub_neg_eq_add] at hs
  have vs := h.flip.factors d hs (by linarith) (by linarith)
  rw [sub_neg_eq_add] at vs
  have v := vs.div_loss vt
  have diff : 3-2*δ p ≤ |s-t| := by
    rcases le_total t s with l|l
    · rw [min_eq_left l] at e
      linarith [le_abs_self (s-t)]
    · rw [min_eq_right l] at e
      linarith [neg_le_abs (s-t)]
  refine ⟨-δ p - γ p/2,?_,?_⟩
  · apply Local.inactive v (by norm_num)
    by_cases h3 : p.val = 3 <;> norm_num [vd,wild,n,γ,h3] <;> constructor <;> linarith
  · rw [min_comm,e,pay,hz]
    linarith

theorem unit_side (h : Lift X Y Z u) (d : Data X Y Z) (o : Orders X Y Z)
    (ht : VExact p.val (1-u) t) (hs : VExact p.val (1+u) s)
    (hz : ν p Z = 0) (hx : ν p X = 0) :
    ∃ g, hex.Local p level ((1+u)/(u-1)) g ∧
      pay Z p ≤ g+2/3*min s t := by
  have hp := (marks p).1
  obtain ⟨_,a,eq⟩ := depth_control h d ht hs
  have z : t=0 ∧ s=0 := by
    have h₁ := min_le_left t s
    have h₂ := min_le_right t s
    rcases a with e|e <;> constructor <;> linarith
  have w := h.unitJet d hz
  have clean := tag_zero.mpr (show Clean p X Y Z from ⟨hz,o.x p,o.y p⟩)
  rw [toll_free clean,sub_zero] at w
  have vt : JExact (u-1) t (t-δ p) := by
    rw [show u-1 = -(1-u) by ring]
    exact ((JExact.one.bound.sub_min w).exact ht).neg.mono (le_min (by linarith) (by linarith))
  have vs : JExact (1+u) s (s-δ p) :=
    ((JExact.one.bound.add_min w).exact hs).mono (le_min (by linarith) (by linarith))
  refine ⟨-δ p - γ p/2,?_,?_⟩
  · apply Local.inactive (vs.div_loss vt) hp
    by_cases h3 : p.val = 3 <;> norm_num [vd,wild,n,γ,h3,z.1,z.2] <;> first | linarith | constructor <;> linarith
  · rw [pay,hz,z.1,z.2,min_self]; linarith

end TwoPoints
end FixedGap
