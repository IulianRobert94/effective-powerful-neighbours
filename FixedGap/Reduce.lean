/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Removing common factors and paying for the new defects they can create. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

variable {A B K X Y Z : ℤ} {G : ℕ}

theorem reduce (ha : A ≠ 0) (hb : B ≠ 0) (hk : K ≠ 0) (hs : A+B=K)
    (hg : G = A.natAbs.gcd K.natAbs) :
    ∃ X Y Z : ℤ, Data X Y Z ∧ A = (G:ℤ)*X ∧ B = (G:ℤ)*Y ∧ K = (G:ℤ)*Z := by
  subst G
  let g := A.natAbs.gcd K.natAbs
  have gp : 0 < g := Nat.gcd_pos_of_pos_left K.natAbs (Int.natAbs_pos.mpr ha)
  have da : (g:ℤ) ∣ A := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  have dk : (g:ℤ) ∣ K := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have db : (g:ℤ) ∣ B := by rw [show B = K-A by linarith]; exact dvd_sub dk da
  have eqA := (Int.mul_ediv_cancel' da).symm
  have eqB := (Int.mul_ediv_cancel' db).symm
  have eqK := (Int.mul_ediv_cancel' dk).symm
  have cop : (A / (g:ℤ)).natAbs.Coprime (K / (g:ℤ)).natAbs := by
    rw [Int.natAbs_ediv_of_dvd da,Int.natAbs_ediv_of_dvd dk,Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd gp
  refine ⟨A/g,B/g,K/g,⟨?_,?_,?_,?_,?_⟩,eqA,eqB,eqK⟩
  · exact (mul_ne_zero_iff.mp (eqA ▸ ha : (g:ℤ)*(A/g) ≠ 0)).2
  · exact (mul_ne_zero_iff.mp (eqB ▸ hb : (g:ℤ)*(B/g) ≠ 0)).2
  · exact (mul_ne_zero_iff.mp (eqK ▸ hk : (g:ℤ)*(K/g) ≠ 0)).2
  · apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega)
    rw [mul_add,← eqA,← eqB,← eqK,hs]
  · intro p
    have nd : ¬ (p.val ∣ (A / (g:ℤ)).natAbs ∧ p.val ∣ (K / (g:ℤ)).natAbs) := by
      intro h
      have u := Nat.dvd_gcd h.1 h.2
      rw [cop] at u
      exact p.property.not_dvd_one u
    unfold ν
    push Not at nd
    by_cases v : p.val ∣ (A / (g:ℤ)).natAbs
    · exact .inr (by rw [Nat.factorization_eq_zero_of_not_dvd (nd v),Nat.cast_zero])
    · exact .inl (by rw [Nat.factorization_eq_zero_of_not_dvd v,Nat.cast_zero])

theorem clean_of_unramified (s : Data X Y Z) (hg : G ≠ 0)
    (fx : IsKFull 3 (G*X.natAbs)) (fy : IsKFull 2 (G*Y.natAbs))
    (p : Nat.Primes) (un : ¬ p.val ∣ G) (hz : ν p Z = 0) :
    tag p X Y Z = 0 := by
  have inherit {m : ℤ} {k : ℕ} (u : m ≠ 0) (f : IsKFull k (G*m.natAbs)) :
      ν p m = 0 ∨ (k : ℝ) ≤ ν p m := by
    have w := order (X:=(G:ℤ)*m) (by exact mul_ne_zero (by exact_mod_cast hg) u)
      (by rw [Int.natAbs_mul,Int.natAbs_natCast];exact f : IsKFull k ((G:ℤ)*m).natAbs) p
    simpa only [ν,Int.natAbs_mul,Int.natAbs_natCast,
      Nat.factorization_mul hg (Int.natAbs_pos.mpr u).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd un,zero_add] using w
  exact tag_zero.mpr ⟨hz,by simpa only [Nat.cast_ofNat] using inherit s.hx fx,
    by simpa only [Nat.cast_ofNat] using inherit s.hy fy⟩

theorem pole_cost_bound {z : ℝ} (hz : 1 ≤ z) : poleCost z ≤ 55/60 := by
  unfold poleCost
  have a : max (6-z) 0 ≤ 5 := max_le (by linarith) (by norm_num)
  have b : max (18-z) 0 ≤ 17 := max_le (by linarith) (by norm_num)
  linarith

theorem away_cost (s : Data X Y Z) (hg : G ≠ 0)
    (fx : IsKFull 3 (G*X.natAbs)) (fy : IsKFull 2 (G*Y.natAbs)) (p : Nat.Primes) :
    cost X Y Z p ≤ (40*(G.factorization p.val : ℝ)+55*ν p Z)/60 := by
  have z := nonneg p Z
  have g : (0:ℝ) ≤ G.factorization p.val := by positivity
  by_cases hz : ν p Z = 0
  · rw [cost,ite_eq_left hz]
    by_cases v : p.val ∣ G
    · have h : (1:ℝ) ≤ G.factorization p.val := by
        exact_mod_cast p.property.factorization_pos_of_dvd hg v
      split <;> linarith
    · rw [ite_eq_left (clean_of_unramified s hg fx fy p v hz)]
      positivity
  rw [cost,ite_eq_right hz]
  have h : 1 ≤ ν p Z := by rcases val_cases p Z with e|e|e <;> first | contradiction | linarith
  linarith [pole_cost_bound h]

end FixedGap
