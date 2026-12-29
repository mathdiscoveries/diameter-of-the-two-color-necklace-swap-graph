/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.CycleCost
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push

/-! On a cycle of positive size, if the cost at each relative rotation is independent
of the matching, at least one of the two placements is constant. -/

set_option autoImplicit false
@[expose] public section
namespace DiameterOfTheTwoColorNecklaceSwapGraph

private theorem cost_lift_le {s : ℕ} [NeZero s] (z : ZMod s) (w : ℤ)
    (h : (w : ZMod s) = z) : cycleCost z ≤ w.natAbs := by
  rw [cycleCost_eq_natAbs]
  exact ZMod.natAbs_min_of_le_div_two s _ _ (z.coe_valMinAbs.trans h.symm)
    (ZMod.natAbs_valMinAbs_le z)

theorem cycleCost_strict_add_or_sub {s : ℕ} [NeZero s]
    (a b : ZMod s) (ha : a ≠ 0) (hb : b ≠ 0) :
    cycleCost (a+b) < cycleCost a + cycleCost b ∨
      cycleCost (a-b) < cycleCost a + cycleCost b := by
  have hp := cost_lift_le (a+b) (a.valMinAbs + b.valMinAbs) (by simp)
  have hm := cost_lift_le (a-b) (a.valMinAbs - b.valMinAbs) (by simp)
  have ha' := (a.valMinAbs_eq_zero).not.mpr ha
  have hb' := (b.valMinAbs_eq_zero).not.mpr hb
  have key : (a.valMinAbs + b.valMinAbs).natAbs < a.valMinAbs.natAbs + b.valMinAbs.natAbs ∨
      (a.valMinAbs - b.valMinAbs).natAbs < a.valMinAbs.natAbs + b.valMinAbs.natAbs := by
    omega
  rw [cycleCost_eq_natAbs a, cycleCost_eq_natAbs b]
  exact key.imp (hp.trans_lt ·) (hm.trans_lt ·)

private theorem cross_pair {s : ℕ} [NeZero s] (a b : ZMod s)
    (h : ∀ r, cycleCost r + cycleCost (r+b-a) = cycleCost (r+b) + cycleCost (r-a)) :
    a = 0 ∨ b = 0 := by
  by_contra! hab
  have h0 := h 0
  have ha := h a
  simp only [zero_add, zero_sub, cycleCost_zero, cycleCost_neg, sub_self, add_zero] at h0 ha
  rw [show a+b-a = b by abel] at ha
  rcases cycleCost_strict_add_or_sub b a hab.2 hab.1 with lt|lt
  · rw [add_comm b a] at lt
    omega
  · omega

private theorem two_term_cancel {t : ℕ} {f g : Fin t → ℕ} {i j : Fin t} (hij : i ≠ j)
    (ho : ∀ k, k ≠ i → k ≠ j → f k = g k)
    (hs : ∑ k, f k = ∑ k, g k) : f i + f j = g i + g j := by
  let u := (Finset.univ : Finset (Fin t)).erase i
  have hj : j ∈ u := by simp [u, Ne.symm hij]
  have other : ∑ k ∈ u.erase j, f k = ∑ k ∈ u.erase j, g k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [u, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    exact ho k hk.2 hk.1
  have hf := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have hg := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  have hfj := Finset.add_sum_erase u f hj
  have hgj := Finset.add_sum_erase u g hj
  change f i + ∑ k ∈ u, f k = _ at hf
  change g i + ∑ k ∈ u, g k = _ at hg
  omega

/-- The rigidity step in the classification of diametral pairs for two even counts. -/
theorem matching_rigidity {s t : ℕ} [NeZero s] (x y : Fin t → ZMod s)
    (he : ∀ (σ : Equiv.Perm (Fin t)) (r : ZMod s),
      ∑ i, cycleCost (y (σ i) + r - x i) = ∑ i, cycleCost (y i + r - x i)) :
    (∀ i j, x i = x j) ∨ (∀ i j, y i = y j) := by
  classical
  have hp (i j : Fin t) : x i = x j ∨ y i = y j := by
    by_cases hij : i = j
    · simp [hij]
    have h (r : ZMod s) := two_term_cancel (i := i) (j := j) hij
      (f := fun k => cycleCost (y k + r - x k))
      (g := fun k => cycleCost (y (Equiv.swap i j k) + r - x k))
      (fun k hi hj => by rw [Equiv.swap_apply_of_ne_of_ne hi hj])
      (he (Equiv.swap i j) r).symm
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    have c := cross_pair (x j - x i) (y j - y i) (fun q => by
      specialize h (q+x i-y i)
      convert h using 2 <;> congr 1 <;> abel)
    simpa only [sub_eq_zero, eq_comm] using c
  by_cases hx : ∀ i j, x i = x j
  · exact Or.inl hx
  right
  push Not at hx
  obtain ⟨i,j,hij⟩ := hx
  have hyij := (hp i j).resolve_left hij
  have hy (k : Fin t) : y k = y i := by
    rcases hp k i with h | h
    · exact ((hp k j).resolve_left (h ▸ hij)).trans hyij.symm
    · exact h
  exact fun k l => (hy k).trans (hy l).symm

end DiameterOfTheTwoColorNecklaceSwapGraph
