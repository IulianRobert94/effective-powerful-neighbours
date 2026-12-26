/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Profiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Direct comparison with Formal Conjectures, plus a consequence for a square on the cube-full side. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

namespace Catalogue

-- The definition below is Nat.Full from FormalConjecturesForMathlib/Data/Nat/Full.lean,
-- revision 685248b9d6c7d694d8f07fa39723ebd7d4c32768, in a separate namespace.
-- Copyright 2025 The Formal Conjectures Authors, Apache-2.0.

def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

theorem full_iff (k n : ℕ) : Full k n ↔ IsKFull k n := by
  constructor
  · intro h p hp d
    by_cases v : n = 0
    · simp [v]
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp,d,v⟩)
  · intro h p v
    obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp v
    exact h p hp d

theorem forward {n : ℕ} (h : 0 < n) (u : Full 2 n) (v : Full 3 (n+1)) :
    n+1 < 2^509 :=
  erdos_366_upper h ((full_iff ..).mp u) ((full_iff ..).mp v)

/-- Exact existence proposition on the left. The finite interval remains to be excluded. -/
theorem erdos_366_finite :
    (∃ n > 0, Full 2 n ∧ Full 3 (n + 1)) ↔
      (∃ n > 0, n+1 < 2^509 ∧ Full 2 n ∧ Full 3 (n + 1)) := by
  constructor
  · rintro ⟨n,h,u,v⟩
    exact ⟨n,h,forward h u v,u,v⟩
  · rintro ⟨n,h,_,u,v⟩
    exact ⟨n,h,u,v⟩

theorem square_of_full {n : ℕ} (f : Full 2 n) : Full 3 (n^2) := by
  rw [full_iff] at f ⊢
  intro p hp h
  have v := f p hp (hp.dvd_of_dvd_pow h)
  exact (pow_dvd_pow p (by decide : 3 ≤ 2*2)).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd v 2)

theorem product {m n : ℕ} (f : Full 2 m) (g : Full 2 n) : Full 2 (m*n) := by
  rw [full_iff] at f g ⊢
  intro p hp d
  rcases hp.dvd_mul.mp d with u|u
  · exact dvd_mul_of_dvd_left (f p hp u) _
  · exact dvd_mul_of_dvd_right (g p hp u) _

/-- All three terms are positive here. -/
theorem three_consecutive {n : ℕ} (h : 0 < n)
    (u : Full 2 n) (v : Full 2 (n+1)) (w : Full 2 (n+2)) :
    (n+1)^2 < 2^509 := by
  have eq : n*(n+2)+1 = (n+1)^2 := by ring
  have j := square_of_full v
  rw [← eq] at j ⊢
  exact forward (by positivity) (product u w) j

end Catalogue
end FixedGap
