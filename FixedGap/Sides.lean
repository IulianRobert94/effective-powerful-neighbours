/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Branch.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Coefficients
public import FixedGap.Fibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Local coordinates on both fibres. The root may be nonintegral at a prime of the gap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

structure Side (p : Nat.Primes) (B r : PadicAlgCl p.val) (z x l c a b d : ℝ) : Prop where
  over : Fiber B r
  rule : Rule p z x l
  jb : JExact B x (x-l)
  vr : VExact p.val r c
  va : VExact p.val (r+3) a
  vb : VExact p.val (r-1) b
  vd : VExact p.val (r-3) d

variable {p : Nat.Primes} {B E r : PadicAlgCl p.val} {z x y l k c a b d e : ℝ}

theorem sides (add : B+E=16) (v : Fiber B r)
    (rx : Rule p z x l) (ry : Rule p z y k) (jb : JExact B x (x-l)) (je : JExact E y (y-k)) :
    ∃ a d : ℝ, Side p B r z x l (padVal r) a (padVal (r-1)) d ∧
      Side p E (-r) z y k (padVal r) d (padVal (r+1)) a := by
  have w := v.opposite add
  obtain ⟨x₁,x₂⟩ := v.avoid jb.val.ne
  obtain ⟨y₁,y₂⟩ := w.avoid je.val.ne
  refine ⟨padVal (r+3),padVal (r-3),⟨v,rx,jb,vExact_padVal v.nonzero,
    vExact_padVal x₁,vExact_padVal x₂,vExact_padVal ?_⟩,
    ⟨w,ry,je,(vExact_padVal v.nonzero).neg,?_,?_,?_⟩⟩
  · rw [show r-3 = -(-r+3) by ring]; exact neg_ne_zero.mpr y₁
  · rw [show -r+3 = -(r-3) by ring]
    exact (vExact_padVal (by rw [show r-3 = -(-r+3) by ring]; exact neg_ne_zero.mpr y₁)).neg
  · rw [show -r-1 = -(r+1) by ring]
    exact (vExact_padVal (by rw [show r+1 = -(-r-1) by ring]; exact neg_ne_zero.mpr y₂)).neg
  · rw [show -r-3 = -(r+3) by ring]; exact (vExact_padVal x₁).neg

namespace Side

variable (h : Side p B r z x l c a b d)
include h

theorem mass : 3*a+b = x+3*c := by
  have v := h.jb.val.mul (h.vr.pow 3)
  rw [← show (r+3)^3*(r-1) = _ from h.over] at v
  simpa only [Nat.cast_ofNat] using ((h.va.pow 3).mul h.vb).unique v

theorem leftPole (hc : c < 0) : a = c ∧ b = c ∧ d = c ∧ x = c := by
  have u := h.va.unique (h.vr.add_of_lt (three p).bound (by linarith [(marks p).2.1]))
  have v := h.vb.unique (h.vr.sub_of_lt VExact.one.bound hc)
  have w := h.vd.unique (h.vr.sub_of_lt (three p).bound (by linarith [(marks p).2.1]))
  exact ⟨u,v,w,by linarith [h.mass]⟩

theorem rightPole (hc : γ p < c) : a = γ p ∧ b = 0 ∧ d = γ p ∧ x = 3*(γ p-c) := by
  have u := h.va.unique (by rw [add_comm]; exact (three p).add_of_lt h.vr.bound hc)
  have v := h.vb.unique (by rw [sub_eq_add_neg,add_comm]
                            exact VExact.one.neg.add_of_lt h.vr.bound (by linarith [(marks p).2.1]))
  have w := h.vd.unique (by rw [sub_eq_add_neg,add_comm]
                            exact (three p).neg.add_of_lt h.vr.bound hc)
  exact ⟨u,v,w,by linarith [h.mass]⟩

theorem middle (lo : 0 ≤ c) (hi : c ≤ γ p) : c ≤ a ∧ 0 ≤ b ∧ c ≤ d ∧ 0 ≤ x := by
  have va := h.va.bound_iff.mp (h.vr.bound.add ((three p).bound.mono hi))
  have vb := h.vb.bound_iff.mp ((h.vr.bound.mono lo).sub VExact.one.bound)
  have vd := h.vd.bound_iff.mp (h.vr.bound.sub ((three p).bound.mono hi))
  exact ⟨va,vb,vd,by linarith [h.mass]⟩

theorem gap : a = b ∨ min a b = 2 * δ p := by
  by_cases e : a=b
  · exact .inl e
  right
  have z := h.va.sub_of_ne h.vb e
  rw [show r+3-(r-1) = 2^2 by ring] at z
  simpa only [Nat.cast_ofNat] using z.unique ((two p).pow 2)

theorem min_le : min a b ≤ 2*δ p := by
  have v := h.va.bound.sub_min h.vb.bound
  rw [show r+3-(r-1) = 2^2 by ring] at v
  simpa only [Nat.cast_ofNat] using ((two p).pow 2).bound_iff.mp v

theorem near (hb : 2*δ p < b) :
    a = 2*δ p ∧ c = 0 ∧ d = δ p ∧ b = x - 6*δ p := by
  have hd := (marks p).1
  have hx : a = 2*δ p := by
    have v := ((two p).pow 2).add_of_lt h.vb.bound (by simpa only [Nat.cast_ofNat])
    rw [show 2^2 + (r-1) = r+3 by ring] at v
    simpa only [Nat.cast_ofNat] using h.va.unique v
  have hr := VExact.one.add_of_lt h.vb.bound (by linarith)
  rw [add_sub_cancel] at hr
  have hc := h.vr.unique hr
  have v := (two p).neg.add_of_lt h.vb.bound (by linarith)
  rw [show -2+(r-1) = r-3 by ring] at v
  exact ⟨hx,hc,h.vd.unique v,by linarith [h.mass]⟩

theorem other_le (hle : d ≤ a) : d ≤ δ p + γ p := by
  have v := (h.va.bound.mono hle).sub h.vd.bound
  rw [show r+3-(r-3) = 2*3 by ring] at v
  exact ((two p).mul (three p)).bound_iff.mp v


theorem opposite (hb : δ p < b) : VExact p.val (-r-1) (δ p) := by
  have m := ((two p).add_of_lt h.vb.bound hb).neg
  rwa [show -(2+(r-1)) = -r-1 by ring] at m

end Side
end FixedGap
