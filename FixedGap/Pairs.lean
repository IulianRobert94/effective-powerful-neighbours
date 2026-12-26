/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Flags.lean (local tests) by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Derivatives
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Averaging a root and its negative, including small multiplicities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

variable {p : Nat.Primes} {r : PadicAlgCl p.val} {g g' m D : ℝ}

/-- The two signs are used with equal weight. -/
def Paid (p : Nat.Primes) (r : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ f j, hex.Local p q r f ∧ hex.Local p q (-r) j ∧ g ≤ (f+j)/2

theorem Paid.flip (h : Paid p r g) : Paid p (-r) g := by
  obtain ⟨f,j,u,v,w⟩ := h
  exact ⟨j,f,v,by rwa [neg_neg],by linarith⟩

theorem Paid.mono (h : Paid p r g) (e : g' ≤ g) : Paid p r g' := by
  obtain ⟨f,j,u,v,w⟩ := h
  exact ⟨f,j,u,v,e.trans w⟩

theorem idle_pair (h : JExact r m (m-D)) (hd : 0 ≤ D)
    (lo : g ≤ -γ p/2) (hi : g ≤ -γ p/2-D+|m|/3) : Paid p r g := by
  have one {z : PadicAlgCl p.val} (v : JExact z m (m-D)) : hex.Local p q z g := by
    apply Local.inactive v hd
    by_cases h3 : p.val = 3 <;> norm_num [vd,wild,n,γ,h3] at lo hi ⊢ <;> constructor <;> linarith
  exact ⟨g,g,one h,one h.neg,by linarith⟩

theorem triple_pair (hm : 3 ≤ m) (h : JExact (r-1) m (m-1)) :
    Paid p r (0.40026*m-γ p/2) :=
  ⟨_,_,(Price.short hm).flag h,(Price.long hm).flag h,by linarith⟩

theorem dyadic_pair (hp : p.val = 2) (hm : 2 < m) (h : JExact (r-1) m (m-2)) :
    Paid p r (0.40026*(m-1)-0.575) := by
  have v := (Price.short (t:=3) le_rfl).two_flag hp hm h
  have w := (Price.long (t:=3) le_rfl).two_flag hp hm h
  refine ⟨_,_,v,w,?_⟩
  norm_num [fee]
  linarith

private theorem score_two (s : Bool) : 0.14 ≤ score q (hex.weightLog s) 2 1 := by
  cases s <;> simp [q,score,weightLog] <;> beal_num

theorem double_pair (hp : γ p = 0) (hm : m = 2) (h : JExact (r-1) m (m-1)) :
    Paid p r 0.14 := by
  have h3 : p.val ≠ 3 := by simpa [γ] using hp
  subst m
  have one (s : Bool) : hex.Local p q (orient s r) 0.14 := by
    apply Local.active s 2 1 (orient_flag h.bound s)
    all_goals norm_num [vd,wild,n,depth,vf,h3] <;> first | exact score_two s | linarith [score_two s]
  exact ⟨_,_,one true,one false,by linarith⟩

theorem from_minus (h : JExact (r-1) m (m-1)) (v : VExact p.val r 0) (hm : 1 ≤ m) :
    JExact r 0 0 := by
  have w := h.bound.add_min JExact.one.bound
  rw [sub_add_cancel] at w
  exact (w.exact v).mono (le_min (by linarith) le_rfl)

end FixedGap
