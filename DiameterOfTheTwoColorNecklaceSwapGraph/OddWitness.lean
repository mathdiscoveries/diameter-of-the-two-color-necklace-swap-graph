/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.CycleCost
public import Mathlib.Algebra.Ring.Parity

/-! Diametral partners on an odd cycle, built from pairs a steps apart on 2a+1 sites. -/

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

/-- A pair at adjacent multiples of the half-length costs one extra step exactly
when the next advance by the half-length wraps around the index cycle. -/
private theorem pair_carry (a : ℕ) (x : ZMod (2 * a + 1)) :
    (2 * a + 1) * (cycleCost x + cycleCost (x + (a : ZMod (2 * a + 1)))) +
        (x + (a : ZMod (2 * a + 1)) + (a : ZMod (2 * a + 1))).val =
      (2 * a + 1) * a + (x + (a : ZMod (2 * a + 1))).val + a := by
  have ha : (a : ZMod (2 * a + 1)).val = a := ZMod.val_natCast_of_lt (by omega)
  have hx := x.val_lt
  have addval (y : ZMod (2 * a + 1)) : (y + (a : ZMod (2 * a + 1))).val =
      if y.val + a < 2 * a + 1 then y.val + a else y.val + a - (2 * a + 1) := by
    split_ifs with h
    · rw [ZMod.val_add_of_lt (by omega), ha]
    · rw [ZMod.val_add_of_le (by omega), ha]
  have cost : cycleCost x + cycleCost (x + (a : ZMod (2 * a + 1))) =
      if x.val = 0 ∨ a < x.val then a else a + 1 := by
    unfold cycleCost
    rw [addval x]
    simp only [Nat.min_def]
    split_ifs <;> omega
  rw [cost, addval (x + (a : ZMod (2 * a + 1))), addval x]
  split_ifs <;> (try simp only [Nat.mul_add, Nat.mul_one]) <;> omega

/-- Sum the pair identities along the progression to telescope the two boundary values. -/
private theorem odd_even_witness (a h : ℕ) :
    ∃ y : Fin (h + h) → ZMod (2 * a + 1), ∀ r : ZMod (2 * a + 1),
      (h + h) * ((2 * a + 1) ^ 2 / 4) / (2 * a + 1) ≤ ∑ i, cycleCost (y i + r) := by
  let site (k : ℕ) : ZMod (2 * a + 1) := (k : ZMod (2 * a + 1)) * (a : ZMod (2 * a + 1))
  refine ⟨Fin.append (fun i : Fin h ↦ site i) (fun i : Fin h ↦ site i + (a : ZMod (2 * a + 1))), ?_⟩
  intro r
  let f (k : ℕ) := cycleCost (site k + r) + cycleCost (site k + r + (a : ZMod (2 * a + 1)))
  let v (k : ℕ) := (site k + r + (a : ZMod (2 * a + 1))).val
  have next_site (k : ℕ) : site (k + 1) = site k + (a : ZMod (2 * a + 1)) := by simp [site, add_mul]
  have step (k : ℕ) :
      (2 * a + 1) * f k + v (k + 1) = (2 * a + 1) * a + v k + a := by
    simpa only [v, f, next_site, add_right_comm (site k) (a : ZMod (2 * a + 1)) r]
      using pair_carry a (site k + r)
  have telescope (n : ℕ) :
      (2 * a + 1) * (∑ k ∈ Finset.range n, f k) + v n =
        (2 * a + 1) * (n * a) + v 0 + n * a := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ, Nat.succ_mul n a, Nat.mul_add (2 * a + 1)]
      have := step n
      omega
  have hsum : ∑ i : Fin (h + h),
        cycleCost (Fin.append (fun i : Fin h ↦ site i)
          (fun i : Fin h ↦ site i + (a : ZMod (2 * a + 1))) i + r) = ∑ k ∈ Finset.range h, f k := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    simp_rw [add_right_comm (site _) (a : ZMod (2 * a + 1)) r]
    rw [← Finset.sum_add_distrib]
    exact Fin.sum_univ_eq_sum_range f h
  rw [hsum]
  have sq : (2 * a + 1) ^ 2 / 4 = a * (a + 1) := by
    rw [show (2 * a + 1) ^ 2 = (a * (a + 1)) * 4 + 1 by ring]
    omega
  rw [sq, show (h + h) * (a * (a + 1)) = (2 * a + 1) * (h * a) + h * a by ring]
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.succ_mul (∑ k ∈ Finset.range h, f k) (2 * a + 1),
    Nat.mul_comm (∑ k ∈ Finset.range h, f k) (2 * a + 1)]
  have := telescope h
  have hv : v h < 2 * a + 1 := ZMod.val_lt _
  omega

/-- With an odd number of sites, an even load, or a load at least the number
of sites, admits a placement whose cost at every shift is at least the floor of
the rotation average. -/
theorem odd_cycle_witness (s t : ℕ) [NeZero s] (hs : Odd s)
    (ht : Even t ∨ s ≤ t) :
    ∃ y : Fin t → ZMod s, ∀ r : ZMod s,
      t * (s ^ 2 / 4) / s ≤ ∑ i, cycleCost (y i + r) := by
  obtain ⟨a, rfl⟩ := hs
  by_cases even_t : Even t
  · obtain ⟨h, rfl⟩ := even_t
    exact odd_even_witness a h
  have small : 2 * a + 1 ≤ t := ht.resolve_left even_t
  have odd_t : Odd t := Nat.not_even_iff_odd.mp even_t
  obtain ⟨h, hh⟩ := odd_t.tsub_odd (show Odd (2 * a + 1) from ⟨a, rfl⟩)
  have ht' : t = (h + h) + (2 * a + 1) := by omega
  rw [ht']
  obtain ⟨y, hy⟩ := odd_even_witness a h
  let q := 2 * a + 1
  let e := ZMod.finEquiv q
  refine ⟨Fin.append y (fun i ↦ e i), ?_⟩
  intro r
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have layer : ∑ i : Fin q, cycleCost (e i + r) = q ^ 2 / 4 := by
    calc
      _ = ∑ j : ZMod q, cycleCost (j + r) := e.toEquiv.sum_comp (fun j ↦ cycleCost (j + r))
      _ = q ^ 2 / 4 := by simpa only [sub_neg_eq_add] using sum_cycleCost_sub q (-r)
  rw [layer]
  change ((h + h) + q) * (q ^ 2 / 4) / q ≤ _ + q ^ 2 / 4
  rw [Nat.add_mul, Nat.add_mul_div_left _ _ (show 0 < q by dsimp [q]; omega)]
  exact Nat.add_le_add_right (hy r) _

end DiameterOfTheTwoColorNecklaceSwapGraph
