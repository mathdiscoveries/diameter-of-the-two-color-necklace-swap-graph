/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-! Clockwise and counterclockwise routes between two sites of a finite cycle. -/

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

open scoped BigOperators

def cycleCost {s : ℕ} [NeZero s] (x : ZMod s) : ℕ :=
  min x.val (s - x.val)

theorem cycleCost_eq_natAbs {s : ℕ} [NeZero s] (x : ZMod s) :
    cycleCost x = x.valMinAbs.natAbs := (ZMod.valMinAbs_natAbs_eq_min x).symm

@[simp] theorem cycleCost_neg {s : ℕ} [NeZero s] (x : ZMod s) :
    cycleCost (-x) = cycleCost x := by
  simp only [cycleCost_eq_natAbs, ZMod.natAbs_valMinAbs_neg]

@[simp] theorem cycleCost_zero (s : ℕ) [NeZero s] :
    cycleCost (0 : ZMod s) = 0 := by simp [cycleCost]

theorem cycleCost_add_le {s : ℕ} [NeZero s] (x y : ZMod s) :
    cycleCost (x + y) ≤ cycleCost x + cycleCost y := by
  simp only [cycleCost_eq_natAbs]
  exact (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

theorem cycleCost_one_le (s : ℕ) [NeZero s] :
    cycleCost (1 : ZMod s) ≤ 1 := by
  refine (min_le_left _ _).trans ?_
  rw [← Nat.cast_one, ZMod.val_natCast]
  exact Nat.mod_le _ _

/-- A nonzero displacement can be shortened by one step in one of the two directions. -/
theorem cycleCost_pred_or_succ {s : ℕ} [NeZero s] (x : ZMod s) (hx : x ≠ 0) :
    cycleCost (x - 1) + 1 = cycleCost x ∨ cycleCost (x + 1) + 1 = cycleCost x := by
  have hv := ZMod.val_pos.mpr hx
  have hlt := x.val_lt
  have hOne : (1 : ZMod s).val = 1 := by
    rw [← Nat.cast_one]
    exact ZMod.val_natCast_of_lt (by omega)
  have down (y : ZMod s) (hy : y ≠ 0) (hl : y.val ≤ s - y.val) :
      cycleCost (y - 1) + 1 = cycleCost y := by
    have hp := ZMod.val_pos.mpr hy
    unfold cycleCost
    rw [ZMod.val_sub (by rw [hOne]; omega), hOne]
    omega
  by_cases h : x.val ≤ s - x.val
  · exact Or.inl (down x hx h)
  · right
    have hneg : (-x).val = s - x.val := by simp [ZMod.neg_val, hx]
    have hy := down (-x) (neg_ne_zero.mpr hx) (by rw [hneg]; omega)
    rwa [show -x - 1 = -(x + 1) by simp [sub_eq_add_neg, add_comm], cycleCost_neg, cycleCost_neg] at hy

theorem cycleCost_add_antipode (m : ℕ) [NeZero (2 * m)] (x : ZMod (2 * m)) :
    cycleCost x + cycleCost (x + (m : ZMod (2 * m))) = m := by
  have hm := NeZero.pos (2 * m)
  have hx := x.val_lt
  have hv : ((m : ℕ) : ZMod (2 * m)).val = m :=
    ZMod.val_natCast_of_lt (by omega)
  unfold cycleCost
  by_cases h : x.val + m < 2 * m
  · rw [ZMod.val_add_of_lt (by rwa [hv]), hv]
    omega
  · rw [ZMod.val_add_of_le (by rw [hv]; omega), hv]
    omega

private theorem sum_cycleCost_range (s : ℕ) :
    ∑ i ∈ Finset.range s, min i (s - i) = s ^ 2 / 4 := by
  induction s using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more s ih _ =>
    have shift (i : ℕ) (hi : i ∈ Finset.range s) :
        min (i + 1) (s + 2 - (i + 1)) = min i (s - i) + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.zero_min, add_zero]
    rw [Finset.sum_congr rfl shift, Finset.sum_add_distrib, ih]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have sq : (s + 2)^2 = s^2 + 4*(s+1) := by ring
    rw [sq]
    omega

theorem sum_cycleCost (s : ℕ) [NeZero s] :
    ∑ x : ZMod s, cycleCost x = s^2 / 4 := by
  cases s with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change ∑ i : Fin (n + 1), min (i : ℕ) (n + 1 - i) = _
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ min i (n + 1 - i))]
    exact sum_cycleCost_range (n + 1)

theorem sum_cycleCost_sub (s : ℕ) [NeZero s] (c : ZMod s) :
    ∑ x : ZMod s, cycleCost (x - c) = s^2/4 := by
  rw [← sum_cycleCost s]
  exact Equiv.sum_comp (Equiv.subRight c) cycleCost

end DiameterOfTheTwoColorNecklaceSwapGraph
