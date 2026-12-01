/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.CycleCost
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Abel

/-! Averaging the cost of a fixed matching over every rotation of its target. -/

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

open scoped BigOperators

variable {s t : ℕ} [NeZero s]

/-- Summing over rotations makes the contribution from each matched pair the same. -/
theorem sum_matching_cost (x y : Fin t → ZMod s) (σ : Equiv.Perm (Fin t)) :
    ∑ r : ZMod s, ∑ i, cycleCost (y (σ i) + r - x i) = t * (s ^ 2 / 4) := by
  rw [Finset.sum_comm]
  have pair_sum (i : Fin t) :
      ∑ r : ZMod s, cycleCost (y (σ i) + r - x i) = s ^ 2 / 4 := by
    suffices h : ∀ r : ZMod s, y (σ i) + r - x i = r - (x i - y (σ i)) by
      simpa only [h] using sum_cycleCost_sub s (x i - y (σ i))
    intro r
    abel
  simp_rw [pair_sum]
  simp

/-- Some rotation has cost at most the integer part of the mean. -/
theorem exists_rotation_cost_le (x y : Fin t → ZMod s) (σ : Equiv.Perm (Fin t)) :
    ∃ r : ZMod s, ∑ i, cycleCost (y (σ i) + r - x i) ≤ t * (s ^ 2 / 4) / s := by
  classical
  by_contra! hall
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun r (_ : r ∈ Finset.univ) => Nat.succ_le_of_lt (hall r))
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    sum_matching_cost] at hsum
  have hlt : t * (s ^ 2 / 4) < (t * (s ^ 2 / 4) / s + 1) * s :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos s)).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm s] at hsum
  exact (not_lt_of_ge hsum) hlt

/-- If every rotation has cost at least an exact integer mean, every cost equals it. -/
theorem matching_cost_eq_of_lower (x y : Fin t → ZMod s) (σ : Equiv.Perm (Fin t))
    (k : ℕ) (hk : s * k = t * (s ^ 2 / 4))
    (h : ∀ r : ZMod s, k ≤ ∑ i, cycleCost (y (σ i) + r - x i))
    (r : ZMod s) : ∑ i, cycleCost (y (σ i) + r - x i) = k := by
  have hsum : ∑ _ : ZMod s, k = ∑ a : ZMod s, ∑ i, cycleCost (y (σ i) + a - x i) := by
    simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
      sum_matching_cost] using hk
  exact ((Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ Finset.univ) => h a)).mp hsum
    r (Finset.mem_univ _)).symm

/-- For even counts an extremal lower bound forces equality for each assignment and rotation. -/
theorem even_matching_cost_eq (x y : Fin t → ZMod s) (hs : Even s) (ht : Even t)
    (h : ∀ (σ : Equiv.Perm (Fin t)) (r : ZMod s), t * s / 4 ≤
      ∑ i, cycleCost (y (σ i) + r - x i)) (σ : Equiv.Perm (Fin t)) (r : ZMod s) :
    ∑ i, cycleCost (y (σ i) + r - x i) = t * s / 4 := by
  apply matching_cost_eq_of_lower x y σ _ _ (h σ) r
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  have hab : (b + b) * (a + a) = b * a * 4 := by ring
  have haa : (a + a) ^ 2 = a ^ 2 * 4 := by ring
  rw [hab, haa]
  simp
  ring

/-- Each nested floor is exactly the integer quarter-product for even counts. -/
theorem even_floor_term (hs : Even s) (ht : Even t) :
    t * (s ^ 2 / 4) / s = t * s / 4 := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  by_cases ha : a = 0
  · simp [ha]
  have hpos : 0 < a + a := by omega
  have haa : (a + a) ^ 2 = a ^ 2 * 4 := by ring
  have hab : (b + b) * (a + a) = (b * a) * 4 := by ring
  have hcancel : (b + b) * a ^ 2 = (b * a) * (a + a) := by ring
  rw [haa, hab]
  simp only [Nat.mul_div_cancel _ (by decide : 0 < 4)]
  rw [hcancel, Nat.mul_div_cancel _ hpos]

/-- Splitting the white units evenly between opposite sites gives a constant potential. -/
theorem exists_even_pile_witness (hs : Even s) (ht : Even t) :
    ∃ y : Fin t → ZMod s, ∀ r : ZMod s, ∑ i, cycleCost (y i + r) = t * s / 4 := by
  obtain ⟨m, hm⟩ := hs
  rw [← two_mul] at hm
  subst s
  obtain ⟨h, rfl⟩ := ht
  refine ⟨Fin.addCases (fun _ : Fin h => 0) (fun _ : Fin h => (m : ZMod (2 * m))), ?_⟩
  intro r
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [add_comm (m : ZMod (2 * m)) r, ← Nat.mul_add, cycleCost_add_antipode]
  have hh : (h + h) * (2 * m) = h * m * 4 := by ring
  rw [hh, Nat.mul_div_cancel _ (by decide : 0 < 4)]

end DiameterOfTheTwoColorNecklaceSwapGraph
