/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Uniform effective estimates, including a common-factor saving and a bound using distinct gap primes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

set_option exponentiation.threshold 4096
variable {A B K X Y Z : ℤ} {G : ℕ}

theorem scaled_upper (s : Data X Y Z) (hg : 0 < G)
    (fx : IsKFull 3 (G*X.natAbs)) (fy : IsKFull 2 (G*Y.natAbs)) :
    X.natAbs < 2^509*(G^40 * Z.natAbs^55) := by
  have zh := Int.natAbs_pos.mpr s.hz
  apply upper s ((Nat.le_self_pow (by decide : 55 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hg 40)))
  intro p
  convert away_cost s hg.ne' fx fy p using 1
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [ν,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem signed_upper (ha : A ≠ 0) (hb : B ≠ 0) (hk : K ≠ 0) (hs : A+B=K)
    (fa : IsKFull 3 A.natAbs) (fb : IsKFull 2 B.natAbs) :
    A.natAbs * (A.natAbs.gcd K.natAbs)^14 < 2^509*K.natAbs^55 := by
  let g := A.natAbs.gcd K.natAbs
  have gp : 0 < g := Nat.gcd_pos_of_pos_left K.natAbs (Int.natAbs_pos.mpr ha)
  obtain ⟨X,Y,Z,s,u,v,w⟩ := reduce ha hb hk hs (G:=g) rfl
  change A.natAbs * g^14 < 2^509*K.natAbs^55
  rw [u,Int.natAbs_mul,Int.natAbs_natCast] at fa ⊢
  rw [v,Int.natAbs_mul,Int.natAbs_natCast] at fb
  rw [w,Int.natAbs_mul,Int.natAbs_natCast]
  calc
    _ = g^15*X.natAbs := by ring
    _ < g^15*(2^509*(g^40 * Z.natAbs^55)) :=
      Nat.mul_lt_mul_of_pos_left (scaled_upper s gp fa fb) (by positivity)
    _ = _ := by ring

/-- Distances between arbitrary positive inputs, in either order. -/
theorem arbitrary_gap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (fa : IsKFull 3 a) (fb : IsKFull 2 b) :
    a * (a.gcd ((a:ℤ)-b).natAbs)^14 < 2^509 * ((a:ℤ)-b).natAbs^55 := by
  have v := signed_upper (A:=(a:ℤ)) (B:=-(b:ℤ)) (K:=(a:ℤ)-b)
    (by omega) (by omega) (by omega) (by ring)
    (by simpa only [Int.natAbs_natCast]) (by simpa only [Int.natAbs_neg,Int.natAbs_natCast])
  simpa only [Int.natAbs_natCast] using v

def radical (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos

theorem prime_in_radical {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : p.Prime) (d : p ∣ n) :
    (1:ℝ) ≤ ((radical n).factorization p : ℝ) := by
  have m : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,d,hn.ne'⟩
  have z : p ∣ radical n := Finset.dvd_prod_of_mem _ m
  exact_mod_cast hp.factorization_pos_of_dvd (radical_pos n).ne' z

theorem scaled_radical (s : Data X Y Z) (hg : 0 < G)
    (fx : IsKFull 3 (G*X.natAbs)) (fy : IsKFull 2 (G*Y.natAbs)) :
    X.natAbs < 2^509 * radical (G*Z.natAbs)^55 ∨
    X.natAbs^6 < 2^1260 * Z.natAbs^5 * radical (G*Z.natAbs)^55 := by
  have z := Int.natAbs_pos.mpr s.hz
  apply cutoff s (pow_pos (radical_pos _) _)
  intro p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  by_cases d : p.val ∣ G*Z.natAbs
  · have u := prime_in_radical (by positivity : 0 < G*Z.natAbs) p.property d
    by_cases hz : ν p Z = 0
    · rw [cost,ite_eq_left hz]
      split <;> linarith
    have h : 1 ≤ ν p Z := by
      rcases val_cases p Z with e|e|e <;> first | contradiction | linarith
    rw [cost,ite_eq_right hz]
    linarith [pole_cost_bound h]
  · have ng : ¬ p.val ∣ G := fun h => d (dvd_mul_of_dvd_left h _)
    have nz : ¬ p.val ∣ Z.natAbs := fun h => d (dvd_mul_of_dvd_right h _)
    have hz : ν p Z = 0 := by simp [ν,Nat.factorization_eq_zero_of_not_dvd nz]
    rw [cost,ite_eq_left hz,ite_eq_left (clean_of_unramified s hg.ne' fx fy p ng hz)]
    positivity

theorem signed_radical (ha : A ≠ 0) (hb : B ≠ 0) (hk : K ≠ 0) (hs : A+B=K)
    (fa : IsKFull 3 A.natAbs) (fb : IsKFull 2 B.natAbs) :
    A.natAbs < 2^509 * (A.natAbs.gcd K.natAbs) * radical K.natAbs^55 ∨
    A.natAbs^6 < 2^1260 * (A.natAbs.gcd K.natAbs) * K.natAbs^5 * radical K.natAbs^55 := by
  let g := A.natAbs.gcd K.natAbs
  have gp : 0 < g := Nat.gcd_pos_of_pos_left K.natAbs (Int.natAbs_pos.mpr ha)
  obtain ⟨X,Y,Z,s,u,v,w⟩ := reduce ha hb hk hs (G:=g) rfl
  change A.natAbs < 2^509 * g * radical K.natAbs^55 ∨
    A.natAbs^6 < 2^1260 * g * K.natAbs^5 * radical K.natAbs^55
  rw [u,Int.natAbs_mul,Int.natAbs_natCast] at fa ⊢
  rw [v,Int.natAbs_mul,Int.natAbs_natCast] at fb
  rw [w,Int.natAbs_mul,Int.natAbs_natCast]
  rcases scaled_radical s gp fa fb with l|l
  · left
    exact (Nat.mul_lt_mul_of_pos_left l gp).trans_eq (by ring)
  · right
    rw [mul_pow]
    exact (Nat.mul_lt_mul_of_pos_left l (pow_pos gp 6)).trans_eq (by ring)
end FixedGap
