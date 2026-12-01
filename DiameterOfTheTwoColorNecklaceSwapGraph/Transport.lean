/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.CycleCost
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Abel

/-! Labelled unit transfers on a cycle and the distance after forgetting the labels. -/

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

open scoped BigOperators

variable {s t : ℕ} [NeZero s]

/-- One labelled unit crosses a separator in either direction. -/
def ParticleStep (x y : Fin t → ZMod s) : Prop :=
  ∃ i : Fin t, y = Function.update x i (x i + 1) ∨ y = Function.update x i (x i - 1)

/-- Total distance for a specified matching and specified relative rotation. -/
def labelledCost (x y : Fin t → ZMod s) : ℕ := ∑ i, cycleCost (y i - x i)

theorem labelledCost_triangle (x y z : Fin t → ZMod s) :
    labelledCost x z ≤ labelledCost x y + labelledCost y z := by
  unfold labelledCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : z i - x i = (y i - x i) + (z i - y i) := by abel
  rw [h]
  exact cycleCost_add_le _ _

private theorem labelledCost_update (x : Fin t → ZMod s) (i : Fin t) (v : ZMod s) :
    labelledCost x (Function.update x i v) = cycleCost (v - x i) := by
  unfold labelledCost
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

theorem ParticleStep.cost_le_one {x y : Fin t → ZMod s} (h : ParticleStep x y) :
    labelledCost x y ≤ 1 := by
  rcases h with ⟨i, rfl | rfl⟩
  · simpa [labelledCost_update] using cycleCost_one_le s
  · simpa [labelledCost_update, sub_sub_cancel_left] using cycleCost_one_le s

section Quotient

variable {V : Type*} (G : SimpleGraph V) (encode : (Fin t → ZMod s) → V)

omit [NeZero s] in
private theorem edist_update_nat (project : ∀ a b, ParticleStep a b → G.edist (encode a) (encode b) ≤ 1)
    (x : Fin t → ZMod s) (i : Fin t) (d : ZMod s) (hd : d = 1 ∨ d = -1) (n : ℕ) :
    G.edist (encode x) (encode (Function.update x i (x i + n • d))) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := Function.update x i (x i + n • d)
    have step : ParticleStep z (Function.update x i (x i + (n + 1) • d)) := by
      refine ⟨i, ?_⟩
      rcases hd with rfl | rfl
      · left
        simp [z, add_assoc]
      · right
        simp [z, sub_eq_add_neg, add_assoc, add_comm]
    calc
      _ ≤ G.edist (encode x) (encode z) + G.edist (encode z) _ := G.edist_triangle
      _ ≤ (n : ℕ∞) + 1 := add_le_add ih (project _ _ step)
      _ = _ := by simp

private theorem edist_update_site (project : ∀ a b, ParticleStep a b → G.edist (encode a) (encode b) ≤ 1)
    (x : Fin t → ZMod s) (i : Fin t) (v : ZMod s) :
    G.edist (encode x) (encode (Function.update x i v)) ≤ cycleCost (v - x i) := by
  let d := v - x i
  have h := ZMod.natCast_natAbs_valMinAbs d
  rw [cycleCost_eq_natAbs]
  by_cases hdir : d.val ≤ s / 2
  · rw [ite_eq_left hdir] at h
    have hz : x i + d.valMinAbs.natAbs • (1 : ZMod s) = v := by
      rw [nsmul_eq_mul, mul_one, h]; dsimp [d]; abel
    simpa only [hz] using edist_update_nat G encode project x i 1 (Or.inl rfl) d.valMinAbs.natAbs
  · rw [ite_eq_right hdir] at h
    have hz : x i + d.valMinAbs.natAbs • (-1 : ZMod s) = v := by
      rw [nsmul_eq_mul, mul_neg_one, h, neg_neg]; dsimp [d]; abel
    simpa only [hz] using edist_update_nat G encode project x i (-1) (Or.inr rfl) d.valMinAbs.natAbs

/-- Project each matched unit's shortest route, allowing projected steps to collapse. -/
theorem edist_le_labelledCost
    (project : ∀ a b, ParticleStep a b → G.edist (encode a) (encode b) ≤ 1)
    (x y : Fin t → ZMod s) : G.edist (encode x) (encode y) ≤ labelledCost x y := by
  classical
  let part (I : Finset (Fin t)) : Fin t → ZMod s := fun j => if j ∈ I then y j else x j
  have bound (I : Finset (Fin t)) :
      G.edist (encode x) (encode (part I)) ≤ (∑ j ∈ I, cycleCost (y j - x j) : ℕ) := by
    induction I using Finset.induction_on with
    | empty => simp [part]
    | @insert i I hi ih =>
      have hup : part (insert i I) = Function.update (part I) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [part]
        · simp [part, hj]
      rw [hup, Finset.sum_insert hi]
      refine G.edist_triangle.trans ((add_le_add ih (edist_update_site G encode project (part I) i (y i))).trans ?_)
      simp [part, hi, add_comm]
  simpa [part, labelledCost] using bound Finset.univ

/-- Lift any unlabelled walk, tracking each unit from the prescribed indexing of its source. -/
theorem walk_lifts_with_cost
    (lift : ∀ x v, G.Adj (encode x) v → ∃ y, ParticleStep x y ∧ encode y = v)
    {u v : V} (w : G.Walk u v) (x : Fin t → ZMod s) (hx : encode x = u) :
    ∃ y, encode y = v ∧ labelledCost x y ≤ w.length := by
  induction w generalizing x with
  | nil => exact ⟨x, hx, by simp [labelledCost]⟩
  | cons h w ih =>
    rw [← hx] at h
    obtain ⟨z, hs, hz⟩ := lift x _ h
    obtain ⟨y, hy, hcost⟩ := ih z hz
    refine ⟨y, hy, (labelledCost_triangle x z y).trans ?_⟩
    have := hs.cost_le_one
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Exact graph distance as the infimum of matching costs over relabellings and rotations. -/
theorem edist_eq_rotation_matching
    (project : ∀ a b, ParticleStep a b → G.edist (encode a) (encode b) ≤ 1)
    (lift : ∀ x v, G.Adj (encode x) v → ∃ y, ParticleStep x y ∧ encode y = v)
    (fiber : ∀ x y, encode x = encode y ↔
      ∃ (p : Equiv.Perm (Fin t)) (r : ZMod s), x = fun j => y (p j) + r)
    (x y : Fin t → ZMod s) :
    G.edist (encode x) (encode y) =
      ⨅ (p : Equiv.Perm (Fin t)) (r : ZMod s), (labelledCost x (fun j => y (p j) + r) : ℕ∞) := by
  apply le_antisymm
  · refine le_iInf fun p => le_iInf fun r => ?_
    have he := (fiber (fun j => y (p j) + r) y).mpr ⟨p,r,rfl⟩
    rw [← he]
    exact edist_le_labelledCost G encode project _ _
  · change _ ≤ ⨅ w : G.Walk (encode x) (encode y), (w.length : ℕ∞)
    refine le_iInf fun w => ?_
    obtain ⟨z, hz, hc⟩ := walk_lifts_with_cost G encode lift w x rfl
    obtain ⟨p,r,rfl⟩ := (fiber z y).mp hz
    exact iInf_le_of_le p (iInf_le_of_le r (by exact_mod_cast hc))

/-- There is an actual minimizer among the finitely many rotated matchings. -/
theorem exists_matching_eq_edist
    (project : ∀ a b, ParticleStep a b → G.edist (encode a) (encode b) ≤ 1)
    (lift : ∀ a v, G.Adj (encode a) v → ∃ b, ParticleStep a b ∧ encode b = v)
    (fiber : ∀ a b, encode a = encode b ↔
      ∃ (p : Equiv.Perm (Fin t)) (r : ZMod s), a = fun j => b (p j) + r)
    (x y : Fin t → ZMod s) :
    ∃ (p : Equiv.Perm (Fin t)) (r : ZMod s),
      G.edist (encode x) (encode y) = labelledCost x (fun j => y (p j) + r) := by
  have hfin := edist_le_labelledCost G encode project x y
  have reachable := SimpleGraph.reachable_of_edist_ne_top (lt_of_le_of_lt hfin (ENat.natCast_lt_top _)).ne
  obtain ⟨w, hw⟩ := reachable.exists_walk_length_eq_edist
  obtain ⟨z, hz, hc⟩ := walk_lifts_with_cost G encode lift w x rfl
  have hu := edist_le_labelledCost G encode project x z
  rw [hz] at hu
  obtain ⟨p,r,rfl⟩ := (fiber z y).mp hz
  refine ⟨p, r, le_antisymm hu ?_⟩
  rw [← hw]
  exact_mod_cast hc

end Quotient

end DiameterOfTheTwoColorNecklaceSwapGraph
