/-
Copyright 2026 Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
Released under the Apache License, Version 2.0. See LICENSE and NOTICE.
OpenAI Codex assisted as a research, proof and implementation tool.
-/
module

public import FixedGap.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! First-order control for the two factors 8(1-u) and 8(1+u), including primes in the denominator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace FixedGap
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open HigherPowerful.Quartic

/-- Loss for an individual algebraic coefficient. The first argument after the prime
is the exception indicator, the next is the coefficient order. At 2 we distinguish shallow contact. -/
structure Rule (p : Nat.Primes) (z x l : ℝ) : Prop where
  pos : 0 ≤ l
  floor : δ p = 1 → 1 ≤ l
  pole : x < 3*δ p → l ≤ 1 + δ p
  odd : δ p = 0 → l ≤ 1
  idle : δ p = 0 → z = 0 → x = 0 → l = 0
  even : δ p = 1 → (z = 0 ∨ 4 < x) → l ≤ 1
  half : δ p = 0 → x = 0 → l ≤ 1/2
  shallow : δ p = 1 → 3 ≤ x → l ≤ 3/2
  coarse : l ≤ 2

variable {X Y Z : ℤ} {p : Nat.Primes} {u : PadicAlgCl p.val} {s t : ℝ}

theorem delta_cases (p : Nat.Primes) : δ p = 0 ∨ δ p = 1 := by
  unfold δ
  split <;> simp

def toll (p : Nat.Primes) (Y : ℤ) : ℝ := if ν p Y = 1 then 1/2 else 0

theorem toll_bounds (p : Nat.Primes) (Y : ℤ) : 0 ≤ toll p Y ∧ toll p Y ≤ 1/2 := by
  unfold toll
  split <;> norm_num

theorem toll_free (ht : tag p X Y Z = 0) : toll p Y = 0 := by
  have v := (tag_zero.mp ht).2.2
  exact ite_eq_right (by rcases v with v|v <;> linarith)

theorem Lift.unitJet (h : Lift X Y Z u) (d : Data X Y Z) (hz : ν p Z = 0) :
    JBound u 0 (-δ p-toll p Y) := by
  have two' : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (δ p) := by
    simpa only [Nat.cast_ofNat] using two p
  by_cases hy : ν p Y = 0
  · have yi : JExact (Y:PadicAlgCl p.val) 0 (0-0) :=
      ((JBound.intCast _).exact (hy ▸ (exact_int p d.hy).val : VExact p.val _ 0)).mono (by norm_num)
    have zi : JExact (Z:PadicAlgCl p.val) 0 (0-0) :=
      ((JBound.intCast _).exact (hz ▸ (exact_int p d.hz).val : VExact p.val _ 0)).mono (by norm_num)
    have q := yi.div_loss zi
    rw [← h.first] at q
    simpa [toll,hy] using (q.of_pow two').bound
  · have q := (exact_int p d.hy).div_loss (exact_int p d.hz)
    rw [← h.first] at q
    have e := (q.of_pow two').bound
    rw [Nat.cast_ofNat] at e
    have ge : 1 ≤ ν p Y := by rcases val_cases p Y with l|l|l <;> first | contradiction | linarith
    refine e.mono (by linarith) ?_
    unfold toll
    split
    · linarith
    · have h2 := (val_cases p Y).resolve_left hy
      rcases h2 with v|v <;> first | contradiction | linarith

theorem Lift.coarseJet (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t) :
    JExact (1-u) t (min t 0 - (1+δ p)) := by
  have q := (exact_int p d.hy).div_loss (exact_int p d.hz)
  rw [← h.first] at q
  have two' : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (δ p) := by
    simpa only [Nat.cast_ofNat] using two p
  have v := q.of_pow two'
  rw [Nat.cast_ofNat] at v
  have b := VExact.one.bound.sub_min ht.bound
  rw [sub_sub_cancel] at b
  have le := v.val.bound_iff.mp b
  refine ((JExact.one.bound.sub_min v.bound).exact ht).mono ?_
  rw [min_comm] at le
  exact le_min (by linarith [min_le_right t (0:ℝ),(marks p).1]) (by linarith)

theorem Lift.distances (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t) (hs : VExact p.val (1+u) s) :
    t+s = ν p X - ν p Z ∧ (t = s ∨ min t s = δ p) := by
  have a := (exact_int p d.hx).val.div (exact_int p d.hz).val
  have b := ht.mul hs
  rw [show (1-u)*(1+u) = -(u^2-1) by ring,h.second,neg_div,neg_neg] at b
  refine ⟨b.unique a,?_⟩
  by_cases e : t=s
  · exact .inl e
  have v := ht.sub_of_ne hs.neg e
  rw [show 1-u - -(1+u) = 2 by ring] at v
  exact .inr (v.unique (two p))

theorem Lift.factors (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t)
    (hm : δ p < ν p X - ν p Z) (hl : δ p ≤ ν p X - ν p Z - δ p) :
    JExact (1-u) t (t-1) := by
  have q := (exact_int p d.hx).neg.div_loss (exact_int p d.hz)
  rw [← h.second] at q
  rw [show 1-u = -(u-1) by ring] at ht ⊢
  rcases q.peel_sq_one (two p) hm hl with ⟨v,_⟩|⟨_,v⟩ <;>
    rw [ht.unique v.neg.val] <;> exact v.neg

theorem Lift.rule_exists (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t) (hs : VExact p.val (1+u) s) :
    ∃ l : ℝ, Rule p (tag p X Y Z) (3*δ p+t) l ∧ JExact (1-u) t (t-l) := by
  obtain ⟨mass,close⟩ := h.distances d ht hs
  have lo := (marks p).1
  by_cases clean : t = 0 ∧ ν p Z = 0
  · have b := (JExact.one.bound.sub_min (h.unitJet d clean.2)).exact ht
    obtain ⟨hl,hu⟩ := toll_bounds p Y
    have hh := (two p).two_le
    refine ⟨δ p+toll p Y,⟨by linarith,fun _ => by linarith,fun _ => by linarith,
      fun _ => by linarith,fun _ g _ => by linarith [toll_free g],
      fun _ a => by rcases a with a|a; linarith [toll_free a]; linarith [clean.1],
      fun _ _ => by linarith,fun _ _ => by linarith,by linarith⟩,b.mono ?_⟩
    exact le_min (by linarith [clean.1]) (by linarith [clean.1])
  by_cases ha : 0 < ν p X - ν p Z ∧ 2*δ p ≤ ν p X - ν p Z
  · have hz := (d.primitive p).resolve_left (by linarith [nonneg p Z])
    have impossible (hp : δ p = 0) (hx : 3*δ p+t = 0) : False := clean ⟨by linarith,hz⟩
    refine ⟨1,⟨by norm_num,fun _ => le_rfl,fun _ => by linarith,fun _ => le_rfl,
      fun hp _ hx => (impossible hp hx).elim, fun _ _ => le_rfl,
      fun hp hx => (impossible hp hx).elim,fun _ _ => by norm_num,by norm_num⟩,
      h.factors d ht (by linarith) (by linarith)⟩
  have tsmall : t=s := by
    rcases close with e|e
    · exact e
    have tlo := min_le_left t s
    have slo := min_le_right t s
    by_contra ht'
    exact ha ⟨by rcases lt_or_gt_of_ne ht' with lt|lt <;> linarith, by linarith⟩
  by_cases hz : ν p Z = 0
  · have hp : 0 < ν p X := (nonneg p X).lt_of_ne (fun eq => clean ⟨by linarith,hz⟩)
    have one : δ p = 1 := (delta_cases p).resolve_left (fun e => ha ⟨by linarith,by linarith⟩)
    have u1 : ν p X = 1 := by
      rcases val_cases p X with a|a|a
      · linarith
      · exact a
      · exact (ha ⟨by linarith,by linarith⟩).elim
    have no : tag p X Y Z ≠ 0 := by
      intro eq
      rcases (tag_zero.mp eq).2.1 with h|h <;> linarith
    have v := h.unitJet d hz
    rw [toll, ite_eq_right (by linarith [d.unit_right p hp] : ν p Y ≠ 1)] at v
    have b := (JExact.one.bound.sub_min v).exact ht
    refine ⟨3/2,⟨by norm_num,fun _ => by norm_num,fun _ => by linarith,fun _ => by linarith,
      fun _ _ _ => by linarith,fun _ a => by rcases a with a|a; contradiction; linarith,
      fun _ _ => by linarith,fun _ _ => le_rfl,by norm_num⟩,b.mono ?_⟩
    exact le_min (by linarith) (by linarith)
  have hc := h.coarseJet d ht
  have hx := (d.primitive p).resolve_right hz
  have lt : t < 0 := by linarith [(nonneg p Z).lt_of_ne (Ne.symm hz)]
  rw [min_eq_left lt.le] at hc
  exact ⟨1+δ p,⟨by linarith,fun _ => by linarith,fun _ => le_rfl,fun _ => by linarith,
    fun _ _ _ => by linarith,
    fun _ a => by rcases a with a|a; exact (hz (tag_zero.mp a).1).elim; linarith,
    fun _ _ => by linarith,fun _ _ => by linarith,by linarith [(two p).two_le]⟩,hc⟩

theorem Lift.one_coeff (h : Lift X Y Z u) (d : Data X Y Z)
    (ht : VExact p.val (1-u) t) (hs : VExact p.val (1+u) s) :
    ∃ l : ℝ, Rule p (tag p X Y Z) (3*δ p+t) l ∧
      JExact (coeff u) (3*δ p+t) (3*δ p+t-l) := by
  obtain ⟨l,r,v⟩ := h.rule_exists d ht hs
  have twoJ : JExact (2:PadicAlgCl p.val) (δ p) (δ p-l) := by
    rcases delta_cases p with eq|eq
    · have a := (JBound.natCast (p:=p.val) 2)
      rw [Nat.cast_ofNat] at a
      exact (a.exact (two p)).mono (by linarith [r.pos])
    · exact (JExact.two_of (two p)).mono (by linarith [r.floor eq])
  have e := (twoJ.pow_loss 3).mul_loss v
  rw [Nat.cast_ofNat] at e
  exact ⟨l,r,e⟩

theorem Lift.controls (h : Lift X Y Z u) (d : Data X Y Z) :
    ∃ x y l k : ℝ, x + y = 6*δ p + ν p X - ν p Z ∧
      Rule p (tag p X Y Z) x l ∧ Rule p (tag p X Y Z) y k ∧
      JExact (coeff u) x (x-l) ∧ JExact (coeff (-u)) y (y-k) := by
  have a : 1-u ≠ 0 := (mul_ne_zero_iff.mp (h.valid d)).2
  have b : 1- -u ≠ 0 := (mul_ne_zero_iff.mp (h.flip.valid d)).2
  have va := vExact_padVal a
  have vb := vExact_padVal b
  rw [sub_neg_eq_add] at vb
  obtain ⟨l,hl,jl⟩ := h.one_coeff d va vb
  obtain ⟨k,hk,jk⟩ := h.flip.one_coeff (t:=padVal (1+u)) (s:=padVal (1-u)) d
    (by rw [sub_neg_eq_add]; exact vb) (by rw [← sub_eq_add_neg]; exact va)
  exact ⟨3*δ p+padVal (1-u),3*δ p+padVal (1+u),l,k,by linarith [(h.distances d va vb).1],hl,hk,jl,jk⟩

end FixedGap
