/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Jet.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Sides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Differentiate at an algebraic coefficient with a given loss. The third inequality
uses the root itself, allowing either sign of its valuation at a pole. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

variable {p : Nat.Primes} {B r : PadicAlgCl p.val} {z x l c a b d : ℝ}

section Algebra
variable {K : Type*} [Field K]
private def F (r : K) := 3*r*(r+3)^2*(r-1)
private def G (r : K) := r*(r+3)^3
private def H (r : K) := 3*(r+3)^3*(r-1)
private def C (r : K) := (r+3)^2*(r-3)^2
private theorem ident (r : K) : F r + G r - H r = C r := by
  unfold F G H C
  ring
end Algebra

namespace Side
variable (h : Side p B r z x l c a b d)
include h

private theorem shifts (j : Jet p.val) :
    VBound p.val (j.D (r+3) - j.D r) (min c 0) ∧
    VBound p.val (j.D (r-1) - j.D r) (min c 0) := by
  have u := j.proxy (h.vr.bound.mono (min_le_left c 0))
  have v : j.Proxy (3:PadicAlgCl p.val) 0 (min c 0) := by
    have k := JBound.natCast (p:=p.val) 3
    rw [Nat.cast_ofNat] at k
    exact ⟨k.val.mono (min_le_right ..),by rw [sub_zero]; exact (k.der j).mono (min_le_right ..)⟩
  have o : j.Proxy 1 0 (min c 0) := Jet.Proxy.one.mono (min_le_right ..)
  exact ⟨by simpa only [add_zero] using (u.add v).err,
    by simpa only [sub_zero] using (u.sub o).err⟩

private theorem implicit (j : Jet p.val) :
    VBound p.val
      (F (r:ℂ_[p.val]) * j.D (r+3) + G (r:ℂ_[p.val]) * j.D (r-1) -
        H (r:ℂ_[p.val]) * j.D r) (c + (3*a+b-l)) := by
  have co : j.Proxy B 0 (x-l) :=
    ⟨h.jb.bound.der_val,by rw [sub_zero]; exact h.jb.der j⟩
  have left := ((j.proxy h.va.bound).pow 3).mul (j.proxy h.vb.bound)
  have right := co.mul ((j.proxy h.vr.bound).pow 3)
  simp only [Nat.cast_ofNat] at left right
  have eql := h.mass
  have left' := left.mono (by linarith [h.rule.pos] : 3*a+b-l ≤ 3*a+b)
  have g := left'.sub (right.mono (by linarith))
  rw [show (r+3)^3 * (r-1) = _ from h.over,sub_self] at g
  have u := (g.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)
  have eq : ((r:ℂ_[p.val])+3)^3*((r:ℂ_[p.val])-1) =
      (B:ℂ_[p.val])*(r:ℂ_[p.val])^3 := by
    simpa only [PadicComplex.coe_eq,map_add,map_sub,map_pow,map_mul,map_ofNat,map_one]
      using congrArg (fun z : PadicAlgCl p.val => (z : ℂ_[p.val])) h.over
  apply (h.vr.coe.bound.mul u).congr
  unfold F G H
  simp only [PadicComplex.coe_eq,map_add,map_sub,map_pow,map_one,map_ofNat,
    show 3-1=2 by decide]
  simp only [PadicComplex.coe_eq] at eq
  linear_combination -3 * j.D r * eq

private theorem coeff :
    VExact p.val (C (r:ℂ_[p.val])) (2*a+2*d) ∧
    VExact p.val (F (r:ℂ_[p.val])) (γ p + c + 2*a + b) ∧
    VExact p.val (G (r:ℂ_[p.val])) (c + 3*a) ∧
    VExact p.val (H (r:ℂ_[p.val])) (γ p + 3*a + b) := by
  unfold C F G H
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [PadicComplex.coe_eq,map_add,map_sub,map_ofNat,Nat.cast_ofNat] using
      (h.va.coe.pow 2).mul (h.vd.coe.pow 2)
  · simpa only [PadicComplex.coe_eq,map_add,map_sub,map_ofNat,map_one,Nat.cast_ofNat] using
      ((((three p).coe.mul h.vr.coe).mul (h.va.coe.pow 2)).mul h.vb.coe)
  · simpa only [PadicComplex.coe_eq,map_add,map_ofNat,Nat.cast_ofNat] using
      h.vr.coe.mul (h.va.coe.pow 3)
  · simpa only [PadicComplex.coe_eq,map_add,map_sub,map_ofNat,map_one,Nat.cast_ofNat] using
      (((three p).coe.mul (h.va.coe.pow 3)).mul h.vb.coe)

/-- On a branch near -3 the error can be absorbed by two powers of r+3. -/
theorem plus_jet {w : ℝ} (hc : 0 ≤ c)
    (h₁ : 2*a+2*d+w ≤ c+(3*a+b-l))
    (h₂ : 2*a+2*d+w ≤ c+3*a)
    (h₃ : 2*a+2*d+w ≤ γ p+3*a+b) : JExact (r+3) a w := by
  obtain ⟨cc,_,cg,ch⟩ := h.coeff
  refine ⟨h.va,fun j => cc.cancel_left ?_⟩
  obtain ⟨xu,yu⟩ := h.shifts j
  rw [min_eq_right hc] at xu yu
  apply (((h.implicit j).mono h₁).add ((cg.bound.mul (xu.sub yu)).mono (by linarith : 2*a+2*d+w ≤ _)) |>.sub
    ((ch.bound.mul xu).mono (by linarith))).congr
  rw [← ident]
  ring

/-- On a branch near 1 we retain the derivative of r-1 itself. -/
theorem minus_jet {w : ℝ} (hc : 0 ≤ c)
    (h₁ : 2*a+2*d+w ≤ c+(3*a+b-l))
    (h₂ : 2*a+2*d+w ≤ γ p+c+2*a+b)
    (h₃ : 2*a+2*d+w ≤ γ p+3*a+b) : JExact (r-1) b w := by
  obtain ⟨cc,cf,_,ch⟩ := h.coeff
  refine ⟨h.vb,fun j => cc.cancel_left ?_⟩
  obtain ⟨xu,yu⟩ := h.shifts j
  rw [min_eq_right hc] at xu yu
  apply (((h.implicit j).mono h₁).add ((cf.bound.mul (yu.sub xu)).mono (by linarith : 2*a+2*d+w ≤ _)) |>.sub
    ((ch.bound.mul yu).mono (by linarith))).congr
  rw [← ident]
  ring

theorem jet {w : ℝ} (hw : w ≤ 0) (u : JExact (r+3) a w) : JExact r c w := by
  have k := JBound.natCast (p:=p.val) 3
  rw [Nat.cast_ofNat] at k
  have e := u.bound.sub_min (k.mono le_rfl hw)
  rw [add_sub_cancel_right,min_self] at e
  exact e.exact h.vr

theorem direct {w : ℝ}
    (h₁ : 2*a+2*d+w ≤ c+(3*a+b-l))
    (h₂ : 2*a+2*d+w ≤ γ p+c+2*a+b+min c 0)
    (h₃ : 2*a+2*d+w ≤ c+3*a+min c 0) : JExact r c w := by
  obtain ⟨cc,cf,cg,_⟩ := h.coeff
  refine ⟨h.vr,fun j => cc.cancel_left ?_⟩
  obtain ⟨xu,yu⟩ := h.shifts j
  apply (((h.implicit j).mono h₁).sub ((cf.bound.mul xu).mono h₂) |>.sub
    ((cg.bound.mul yu).mono h₃)).congr
  rw [← ident]
  ring

end Side
end FixedGap
