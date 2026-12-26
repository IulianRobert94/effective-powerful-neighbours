/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import Quartic.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A conjugate pair of algebraic coefficients attached to a signed gap. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

/-- A primitive signed relation. No multiplicity restrictions are imposed.
Local departures from the desired multiplicities are charged separately. -/
structure Data (X Y Z : ℤ) : Prop where
  hx : X ≠ 0
  hy : Y ≠ 0
  hz : Z ≠ 0
  sum : X + Y = Z
  primitive (p : Nat.Primes) : ν p X = 0 ∨ ν p Z = 0

def coeff {K : Type*} [Field K] (u : K) := 2^3*(1-u)

/-- The square-root lift creates two coefficients. -/
structure Lift {K : Type*} [Field K] (X Y Z : ℤ) (u : K) : Prop where
  first : u^2 = (Y:K) / Z
  second : u^2 - 1 = -(X:K) / Z

variable {X Y Z : ℤ} {K : Type*} [Field K] {u : K}

theorem Data.lift [CharZero K] (h : Data X Y Z) (e : u^2 = (Y:K)/Z) :
    Lift X Y Z u := by
  refine ⟨e,?_⟩
  have nz : (Z:K) ≠ 0 := by exact_mod_cast h.hz
  have s : (X:K)+Y = Z := by exact_mod_cast h.sum
  rw [e]
  field_simp
  linear_combination s

namespace Lift

theorem flip (h : Lift X Y Z u) : Lift X Y Z (-u) :=
  ⟨by rw [neg_sq,h.first],by rw [neg_sq,h.second]⟩

theorem map {L : Type*} [Field L] (h : Lift X Y Z u) (σ : K →+* L) :
    Lift X Y Z (σ u) := by
  constructor
  · rw [← map_pow,h.first,map_div₀,map_intCast,map_intCast]
  · rw [← map_pow,← map_one σ,← map_sub,h.second,map_div₀,map_neg,map_intCast,map_intCast]

theorem product (h : Lift X Y Z u) :
    coeff u * coeff (-u) = 2^6 * ((X:K) / Z) := by
  have e := h.second
  rw [neg_div] at e
  unfold coeff
  linear_combination -64 * e

theorem valid [CharZero K] (h : Lift X Y Z u) (d : Data X Y Z) : coeff u ≠ 0 := by
  have x : (X:K) ≠ 0 := by exact_mod_cast d.hx
  have z : (Z:K) ≠ 0 := by exact_mod_cast d.hz
  have a : coeff u * coeff (-u) ≠ 0 := by rw [h.product]; exact mul_ne_zero (by norm_num) (div_ne_zero x z)
  exact (mul_ne_zero_iff.mp a).1

end Lift

theorem coeff_sum (u : K) : coeff u + coeff (-u) = 16 := by
  unfold coeff
  ring

theorem map_coeff {L : Type*} [Field L] (σ : K →+* L) (u : K) :
    σ (coeff u) = coeff (σ u) := by
  simp only [coeff,map_mul,map_pow,map_sub,map_one,map_ofNat]

variable {p : Nat.Primes}

def Clean (p : Nat.Primes) (X Y Z : ℤ) : Prop :=
  ν p Z = 0 ∧ (ν p X = 0 ∨ 3 ≤ ν p X) ∧ (ν p Y = 0 ∨ 2 ≤ ν p Y)

def tag (p : Nat.Primes) (X Y Z : ℤ) : ℝ := by
  classical
  exact if Clean p X Y Z then 0 else 1

@[simp] theorem tag_zero : tag p X Y Z = 0 ↔ Clean p X Y Z := by
  classical
  simp [tag]

theorem val_cases (p : Nat.Primes) (X : ℤ) :
    ν p X = 0 ∨ ν p X = 1 ∨ 2 ≤ ν p X := by
  unfold ν
  norm_cast
  omega

theorem val_jump (i j : ℤ) (m : ℕ) (h : (m:ℝ) < ν p i - ν p j) :
    (m:ℝ)+1 ≤ ν p i - ν p j := by
  unfold ν at *
  rw [lt_sub_iff_add_lt] at h
  rw [le_sub_iff_add_le]
  norm_cast at h ⊢
  omega

theorem Data.unit_right (d : Data X Y Z) (p : Nat.Primes) (h : 0 < ν p X) :
    ν p Y = 0 := by
  have hz := (d.primitive p).resolve_left h.ne'
  have e := (exact_int p d.hz).val.sub_of_lt (exact_int p d.hx).val.bound
    (by linarith : ν p Z < ν p X)
  rw [← Int.cast_sub,show Z-X = Y by linarith [d.sum]] at e
  rw [e.unique (exact_int p d.hy).val] at hz
  exact hz

end FixedGap
