/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Branch.lean and Quartic/Roots.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Signed fibres for algebraic coefficients B and 16-B. Their union is invariant
under every rational embedding, even when the fibres are exchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

variable {K : Type*} [Field K] {B E r : K}

def Fiber (B r : K) := (r+3)^3 * (r-1) = B*r^3

theorem Fiber.opposite (h : Fiber B r) (s : B+E=16) : Fiber E (-r) := by
  unfold Fiber at *
  linear_combination h + r^3 * s

theorem Fiber.nonzero [CharZero K] (h : Fiber B r) : r ≠ 0 := by
  intro eq
  norm_num [Fiber,eq] at h

theorem Fiber.avoid [CharZero K] (h : Fiber B r) (ne : B ≠ 0) : r+3 ≠ 0 ∧ r-1 ≠ 0 := by
  have e := mul_ne_zero ne (pow_ne_zero 3 h.nonzero)
  rw [← show (r+3)^3 * (r-1) = _ from h] at e
  exact ⟨fun z => e (by rw [z,zero_pow (by decide : 3 ≠ 0),zero_mul]),(mul_ne_zero_iff.mp e).2⟩

theorem Fiber.map {L : Type*} [Field L] (h : Fiber B r) (σ : K →+* L) :
    Fiber (σ B) (σ r) := by
  unfold Fiber at *
  simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_one] using congrArg σ h

structure Four (B : Qbar) (r : Fin 4 → Qbar) : Prop where
  factor (z : Qbar) : (z+3)^3*(z-1) - B*z^3 = ∏ i, (z-r i)

theorem four_exist (v : Qbar) : ∃ r, Four v r := by
  let P : Polynomial Qbar :=
    Polynomial.X^4 + Polynomial.C (8-v)*Polynomial.X^3 +
      Polynomial.C 18*Polynomial.X^2 - Polynomial.C 27
  have m : P.Monic := by unfold P; monicity!
  have d : P.natDegree = 4 := by unfold P; compute_degree!
  have s := IsAlgClosed.splits P
  obtain ⟨a,b,c,e,h⟩ := Multiset.card_eq_four.mp (s.natDegree_eq_card_roots.symm.trans d)
  refine ⟨![a,b,c,e],⟨fun z => ?_⟩⟩
  have k := s.eval_eq_prod_roots_of_monic m z
  rw [h] at k
  simp [P] at k
  rw [Fin.prod_univ_four]
  change _ = (z-a)*(z-b)*(z-c)*(z-e)
  linear_combination k

namespace Four
open scoped Classical
variable {B E : Qbar} {r : Fin 4 → Qbar} (h : Four B r)
include h

theorem fiber (i : Fin 4) : Fiber B (r i) :=
  sub_eq_zero.mp ((h.factor (r i)).trans
    (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)))

theorem locate {z : Qbar} (hz : Fiber B z) : z ∈ Finset.univ.image r := by
  obtain ⟨i,hi,e⟩ := Finset.prod_eq_zero_iff.mp ((h.factor z).symm.trans (sub_eq_zero.mpr hz))
  exact Finset.mem_image.mpr ⟨i,hi,(sub_eq_zero.mp e).symm⟩

theorem products (hs : B+E = 16) :
    (∏ i, r i) = -3^3 ∧ (∏ i, (r i-1)) = -B ∧ (∏ i, (r i+1)) = -E := by
  have h₀ := h.factor 0
  have h₁ := h.factor 1
  have h₂ := h.factor (-1)
  simp only [Fin.prod_univ_four] at h₀ h₁ h₂ ⊢
  exact ⟨by linear_combination -h₀,by linear_combination -h₁,by linear_combination -h₂ + hs⟩

theorem flip (hs : B+E = 16) : Four E (fun i => -r i) := by
  constructor
  intro z
  have hz := h.factor (-z)
  simp only [Fin.prod_univ_four] at hz ⊢
  linear_combination hz - z^3 * hs

end Four

def signed {L : Type*} [Neg L] (r : Fin 4 → L) (i : Bool × Fin 4) :=
  if i.1 then r i.2 else -r i.2

theorem envelope {X Y Z : ℤ} {u : Qbar} {r : Fin 4 → Qbar}
    (d : Data X Y Z) (h : Lift X Y Z u) (f : Four (coeff u) r) (w : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ ∀ i, signed r i ∈ R := by
  classical
  have g := f.flip (coeff_sum u)
  let S := Finset.univ.image r ∪ Finset.univ.image (fun i => -r i)
  have spec (z : Qbar) : z ∈ S ↔ Fiber (coeff u) z ∨ Fiber (coeff (-u)) z := by
    refine Finset.mem_union.trans (or_congr ?_ ?_)
    · exact ⟨fun a => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a; exact f.fiber i, f.locate⟩
    · exact ⟨fun a => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a; exact g.fiber i, g.locate⟩
  have closed (t : Qbar) (ht : t ∈ S) (σ : Qbar →+* Qbar) : σ t ∈ S := by
    have e : (σ u)^2 = u^2 := by rw [(h.map σ).first,h.first]
    have su := sq_eq_sq_iff_eq_or_eq_neg.mp e
    rw [spec] at ht ⊢
    rcases ht with a|a
    · have b := a.map σ
      rw [map_coeff] at b
      rcases su with j|j
      · exact .inl (j ▸ b)
      · exact .inr (j ▸ b)
    · have b := a.map σ
      rw [map_coeff,map_neg] at b
      rcases su with j|j
      · right; rwa [j] at b
      · left; rwa [j,neg_neg] at b
  have safe (B E z : Qbar) (hb : B ≠ 0) (he : E ≠ 0) (add : B+E = 16)
      (hz : Fiber B z) : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
    refine ⟨hz.nonzero,sub_ne_zero.mp (hz.avoid hb).2,fun e => ?_⟩
    apply ((hz.opposite add).avoid he).2
    rw [e,neg_neg,sub_self]
  have bad (t : Qbar) (ht : t ∈ S) : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    rcases (spec _).mp ht with a|a
    · exact safe _ _ _ (h.valid d) (h.flip.valid d) (coeff_sum u) a
    · exact safe _ _ _ (h.flip.valid d) (h.valid d) (by rw [add_comm,coeff_sum]) a
  let R := S ∪ S.image Inv.inv
  have mem (t : Qbar) : t ∈ R ↔ t ∈ S ∨ t⁻¹ ∈ S := by simp [R,inv_eq_iff_eq_inv]
  have size : S.card ≤ 8 :=
    (Finset.card_union_le ..).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans (by simp))
  refine ⟨R,(Finset.card_union_le ..).trans
    ((Nat.add_le_add size (Finset.card_image_le.trans size)).trans (by decide)),?_,?_,?_⟩
  · intro t ht σ
    have a : σ t ∈ R := by
      rcases (mem _).mp ht with a|a
      · exact (mem _).mpr (.inl (closed _ a σ))
      · exact (mem _).mpr (.inr (by rw [← map_inv₀]; exact closed _ a σ))
    exact ⟨fun _ => a,fun _ => by simpa only [mem,inv_inv,or_comm] using a⟩
  · intro t ht
    rcases (mem _).mp ht with a|a
    · exact bad _ a
    · obtain ⟨ne0,ne1,ne2⟩ := bad _ a
      exact ⟨by simpa using ne0,by simpa using ne1,fun j => ne2 (by simp [j])⟩
  · intro i
    apply (mem _).mpr
    left
    rw [spec]
    unfold signed
    split
    · exact .inl (f.fiber _)
    · exact .inr (g.fiber _)

end FixedGap
