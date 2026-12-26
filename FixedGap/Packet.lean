/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Quartic/Packet.lean by Mingze Gao (2026).
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Points
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Sum over the eight conjugate ratios, at an arbitrary nonarchimedean embedding. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

abbrev Idx := Bool × Fin 4

variable {p : Nat.Primes} {X Y Z : ℤ} {u : Qbar} {r : Fin 4 → Qbar} {a : Idx → Qbar}

theorem Four.signed_ne {B : Qbar} (h : Four B r) (i : Idx) : signed r i ≠ 0 := by
  unfold signed
  split
  · exact (h.fiber _).nonzero
  · exact neg_ne_zero.mpr (h.fiber _).nonzero

private theorem val_sum {u : Fin 4 → PadicAlgCl p.val} {t : ℝ}
    (h : VExact p.val (∏ i, u i) t) : ∑ i, padVal (u i) = t := by
  have v (i : Fin 4) : VExact p.val (u i) (padVal (u i)) :=
    vExact_padVal (Finset.prod_ne_zero_iff.mp h.ne i (Finset.mem_univ _))
  rw [Fin.prod_univ_four] at h
  rw [Fin.sum_univ_four]
  exact ((((v 0).mul (v 1)).mul (v 2)).mul (v 3)).unique h

private theorem val_pad {x z : PadicAlgCl p.val} (hp : x^4 = z)
    (hz : z ≠ 0) :
    hex.padMin x (x/z) = pad (padVal z) := by
  have hk := vExact_padVal hz
  have v : VExact p.val (x^4) (padVal z) := by rw [hp]; exact hk
  have u := v.of_pow (by decide : 4 ≠ 0)
  rw [padMin,u.padVal,(u.div hk).padVal,pad]
  norm_num [n]
  simp only [min_def]
  split_ifs <;> linarith


theorem Four.totals (s : Data X Y Z) (h : Lift X Y Z u) (f : Four (coeff u) r)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∑ i, padVal (σ (r i))) = 3*γ p ∧
    (∑ i, padVal (σ (r i)-1)) + (∑ i, padVal (σ (r i)+1)) =
      6*δ p + ν p X - ν p Z := by
  obtain ⟨v,b,e⟩ := f.products (coeff_sum u)
  have mv := congrArg σ v
  have mb := congrArg σ b
  have me := congrArg σ e
  simp only [map_prod,map_add,map_sub,map_neg,map_one,map_ofNat,map_pow,map_coeff] at mv mb me
  obtain ⟨x,y,_,_,mass,_,_,bx,ey⟩ := (h.map σ).controls (p:=p) s
  refine ⟨val_sum ?_,?_⟩
  · rw [mv]
    simpa only [Nat.cast_ofNat] using ((three p).pow 3).neg
  · rw [← mass]
    exact congrArg₂ (·+·) (val_sum (by rw [mb]; exact bx.val.neg))
      (val_sum (by rw [me]; exact ey.val.neg))

theorem place (s : Data X Y Z) (h : Lift X Y Z u) (f : Four (coeff u) r)
    (ha : ∀ i, a i^4 = signed r i) (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Idx → ℝ, (∀ i, hex.Local p q (σ (a i) / σ (a i/signed r i)) (d i) ∧
      hex.padMin (σ (a i)) (σ (a i/signed r i)) ≤ 0) ∧
      (Fintype.card Idx : ℝ) * localGain X Y Z p ≤
        ∑ i, (d i + hex.padMin (σ (a i)) (σ (a i/signed r i))) := by
  let c i := padVal (σ (r i))
  let b i := padVal (σ (r i)-1)
  let e i := padVal (σ (r i)+1)
  let W i := demand p (tag p X Y Z) (ν p Z) (c i) (b i) (e i)
  have here (i : Fin 4) : Paid p (σ (r i)) (W i) := by
    have v := (f.fiber i).map σ
    rw [map_coeff] at v
    exact point_paid s (h.map σ) v
  unfold Paid at here
  choose L K h₁ h₂ h₃ using here
  let D (i : Idx) := if i.1 then L i.2 else K i.2
  have pv (i : Idx) : hex.padMin (σ (a i)) (σ (a i/signed r i)) = pad (c i.2) := by
    rw [map_div₀,val_pad (by rw [← map_pow,ha] : σ (a i)^4 = σ (signed r i))
      ((map_ne_zero σ).mpr (f.signed_ne i))]
    have vv := vExact_padVal ((map_ne_zero σ).mpr (f.fiber i.2).nonzero)
    unfold signed c
    split
    · rfl
    · rw [map_neg,vv.neg.padVal]
  refine ⟨D,fun i => ?_,?_⟩
  · rw [← map_div₀,ratio (ha i) (f.signed_ne i),pv]
    refine ⟨?_,pad_nonpos _⟩
    unfold D signed
    split
    · exact h₁ _
    · rw [map_neg]
      exact h₂ _
  · obtain ⟨vs,vu⟩ := f.totals s h p σ
    have tot : (∑ i, (W i+pad (c i))) = 4*localGain X Y Z p :=
      sum_demand c b e vs vu
    have low : 2 * (∑ i, (W i+pad (c i))) ≤
        (∑ i, (L i+pad (c i))) + (∑ i, (K i+pad (c i))) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => by linarith only [h₃ i])
    rw [tot] at low
    simp only [pv]
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    norm_num [Idx,D]
    linarith only [low]

end FixedGap
