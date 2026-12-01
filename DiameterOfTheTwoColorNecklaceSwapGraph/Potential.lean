/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.CycleCost
public import DiameterOfTheTwoColorNecklaceSwapGraph.Counts
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The curvature of the even-cycle distance detects the antipodal imbalance in a pile. -/

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

open scoped BigOperators

theorem cycleCost_laplacian (m : ℕ) [NeZero (2*m)] (z : ZMod (2*m)) :
    (cycleCost (z + 1) : ℤ) + cycleCost (z - 1) - 2 * cycleCost z =
      (if z = 0 then 2 else 0) - (if z = (m : ZMod (2*m)) then 2 else 0) := by
  have hm := NeZero.pos (2*m)
  have vz := z.val_lt
  have hone : (1 : ZMod (2*m)).val = 1 := ZMod.val_one'' (by omega)
  have hmid : (m : ZMod (2*m)).val = m := ZMod.val_natCast_of_lt (by omega)
  have hplus : (z+1).val = if z.val+1 < 2*m then z.val+1 else 0 := by
    split_ifs with h
    · rw [ZMod.val_add_of_lt (by simpa [hone] using h), hone]
    · rw [ZMod.val_add_of_le (by rw [hone]; omega), hone]
      omega
  have hminus : (z-1).val = if z.val = 0 then 2*m-1 else z.val-1 := by
    split_ifs with h
    · have hz := (ZMod.val_eq_zero z).mp h
      simp [hz, ZMod.neg_val, hone, show (1 : ZMod (2*m)) ≠ 0 from
        fun he => by have := (ZMod.val_eq_zero (1 : ZMod (2*m))).mpr he; omega]
    · rw [ZMod.val_sub (by rw [hone]; omega), hone]
  have eq0 := (ZMod.val_eq_zero z).symm
  have eqm : z = (m : ZMod (2*m)) ↔ z.val = m := by
    constructor
    · rintro rfl
      exact hmid
    · intro h
      exact ZMod.val_injective _ (h.trans hmid.symm)
  simp only [cycleCost, hplus, hminus, eq0, eqm]
  split_ifs <;> omega


/-- An integer-valued harmonic function on a finite cycle is constant. -/
theorem harmonic_cycle_constant {s : ℕ} [NeZero s] (p : ZMod s → ℤ)
    (h : ∀ z, p (z+1) + p (z-1) - 2*p z = 0) (x : ZMod s) : p x = p 0 := by
  let d := p 1 - p 0
  have diff (k : ℕ) : p ((k : ZMod s)+1) - p k = d := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      have hstep := h ((k : ZMod s)+1)
      simp only [Nat.cast_succ, add_sub_cancel_right] at *
      omega
  have lin (k : ℕ) : p k = p 0 + (k : ℤ)*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := diff k
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul]
      omega
  have trail := lin s
  rw [ZMod.natCast_self] at trail
  have hd : d = 0 := (mul_eq_zero.mp (show (s : ℤ)*d = 0 by omega)).resolve_left
    (by exact_mod_cast NeZero.ne s)
  simpa [hd, ZMod.natCast_zmod_val] using lin x.val

/-- The total cycle cost from the indexed white units to a shifted pile. -/
def pilePotential {s t : ℕ} [NeZero s] (y : Fin t → ZMod s) (r : ZMod s) : ℕ :=
  ∑ i, cycleCost (y i + r)

theorem pilePotential_laplacian {m t : ℕ} [NeZero (2*m)] (y : Fin t → ZMod (2*m))
    (r : ZMod (2*m)) :
    (pilePotential y (r+1) : ℤ) + pilePotential y (r-1) - 2 * pilePotential y r =
      2 * ((siteMultiplicity y (-r) : ℤ) - siteMultiplicity y ((m : ZMod (2*m))-r)) := by
  classical
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin t))) rfl
    (fun i _ => cycleCost_laplacian m (y i + r))
  have he (i : Fin t) (x : ZMod (2*m)) : y i + r = x ↔ y i = x-r :=
    eq_sub_iff_add_eq.symm
  simp only [he, zero_sub] at hs
  simp only [pilePotential, Nat.cast_sum, ← add_assoc, ← add_sub_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  rw [hs]
  simp [siteMultiplicity, Finset.sum_ite, mul_sub, mul_comm]

theorem pilePotential_constant_iff {m t : ℕ} [NeZero (2*m)] (y : Fin t → ZMod (2*m)) :
    (∀ r, pilePotential y r = pilePotential y 0) ↔
      ∀ x, siteMultiplicity y x = siteMultiplicity y (x + (m : ZMod (2*m))) := by
  constructor
  · intro hp x
    have hh := pilePotential_laplacian y (-x)
    simp only [hp, neg_neg, sub_neg_eq_add, add_comm (m : ZMod (2*m))] at hh
    omega
  · intro hm r
    apply Nat.cast_injective (R := ℤ)
    refine harmonic_cycle_constant (fun z => (pilePotential y z : ℤ)) ?_ r
    intro z
    rw [pilePotential_laplacian, hm (-z)]
    simp [sub_eq_add_neg, add_comm]

theorem pilePotential_antipodal_sum {m t : ℕ} [NeZero (2*m)] (y : Fin t → ZMod (2*m))
    (r : ZMod (2*m)) :
    pilePotential y r + pilePotential y (r + (m : ZMod (2*m))) = t*m := by
  classical
  simp only [pilePotential, ← Finset.sum_add_distrib, ← add_assoc, cycleCost_add_antipode]
  simp

end DiameterOfTheTwoColorNecklaceSwapGraph
