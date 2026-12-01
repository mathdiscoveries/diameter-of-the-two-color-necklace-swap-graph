/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.ColorSwap
public import DiameterOfTheTwoColorNecklaceSwapGraph.EvenEndpoints
public import DiameterOfTheTwoColorNecklaceSwapGraph.OddWitness

/-! The diameter, its two-run endpoint, and all even-content equality cases. -/

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

private abbrev bound (s t : ℕ) := min (t * (s ^ 2 / 4) / s) (s * (t ^ 2 / 4) / t)

private theorem pairUpperOriented (s t : ℕ) [NeZero s]
    (x y : FixedContentNecklace s t) :
    (necklaceSwapGraph s t).edist x y ≤ (t * (s ^ 2 / 4) / s : ℕ) := by
  obtain ⟨a, rfl⟩ := particleNecklace_surjective x
  obtain ⟨b, rfl⟩ := particleNecklace_surjective y
  let σ := Equiv.refl (Fin t)
  obtain ⟨r, hr⟩ := exists_rotation_cost_le a b σ
  rw [particleNecklace_edist]
  exact iInf_le_of_le σ (iInf_le_of_le r (by exact_mod_cast hr))

private theorem pairUpper (s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    (x y : FixedContentNecklace s t) :
    (necklaceSwapGraph s t).edist x y ≤ (bound s t : ℕ) := by
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero t := ⟨ht.ne'⟩
  change _ ≤ min (↑(t * (s ^ 2 / 4) / s : ℕ) : ℕ∞) (↑(s * (t ^ 2 / 4) / t : ℕ) : ℕ∞)
  apply le_min (pairUpperOriented s t x y)
  rw [← swapColors_edist x y]
  exact pairUpperOriented t s _ _

private abbrev BlockLower (s t : ℕ) :=
  ∃ x y : FixedContentNecklace s t, x.val = twoRunCycle s t ∧
    (bound s t : ℕ) ≤ (necklaceSwapGraph s t).edist x y

private theorem blockLowerOfWitness (s t : ℕ) [NeZero s]
    (w : ∃ b : Fin t → ZMod s, ∀ r : ZMod s,
      t * (s ^ 2 / 4) / s ≤ ∑ i, cycleCost (b i + r)) : BlockLower s t := by
  obtain ⟨b, hb⟩ := w
  refine ⟨particleNecklace (fun _ : Fin t => (0 : ZMod s)), particleNecklace b,
    ?_, ?_⟩
  · exact (particleNecklace_twoRun_iff _).2 ⟨0, fun _ => rfl⟩
  · rw [particleNecklace_edist]
    refine le_iInf fun σ => le_iInf fun r => ?_
    have hperm := Equiv.sum_comp σ (fun i => cycleCost (b i + r))
    have h : bound s t ≤ ∑ i, cycleCost (b (σ i) + r) := by
      rw [hperm]
      exact (min_le_left _ _).trans (hb r)
    simpa [labelledCost] using (show (bound s t : ℕ∞) ≤ ↑(∑ i, cycleCost (b (σ i) + r))
      by exact_mod_cast h)

private theorem blockLower_swap {s t : ℕ} (h : BlockLower t s) : BlockLower s t := by
  obtain ⟨x, y, hx, hxy⟩ := h
  refine ⟨swapColors x, swapColors y, ?_, ?_⟩
  · change x.val.map Bool.not = _
    rw [hx, map_not_twoRunCycle]
  · rwa [swapColors_edist, show bound s t = bound t s from min_comm _ _]

private theorem blockLower (s t : ℕ) (hs : 0 < s) (ht : 0 < t) : BlockLower s t := by
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero t := ⟨ht.ne'⟩
  rcases Nat.even_or_odd s with es | os
  · rcases Nat.even_or_odd t with et | ot
    · obtain ⟨y, hy⟩ := exists_even_pile_witness (s := s) (t := t) es et
      apply blockLowerOfWitness s t
      exact ⟨y, fun r => (even_floor_term es et).le.trans (hy r).ge⟩
    · exact blockLower_swap (blockLowerOfWitness t s (odd_cycle_witness t s ot (Or.inl es)))
  · rcases Nat.even_or_odd t with et | ot
    · exact blockLowerOfWitness s t (odd_cycle_witness s t os (Or.inl et))
    · rcases le_total s t with h | h
      · exact blockLowerOfWitness s t (odd_cycle_witness s t os (Or.inr h))
      · exact blockLower_swap (blockLowerOfWitness t s (odd_cycle_witness t s ot (Or.inr h)))

/-- Exact diameter for all positive color counts. The four natural-number
quotients implement the two inner and two outer floors in the formula. -/
theorem necklace_swap_diameter (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (necklaceSwapGraph s t).ediam =
      ((min (t * (s ^ 2 / 4) / s) (s * (t ^ 2 / 4) / t) : ℕ) : ℕ∞) := by
  apply le_antisymm (SimpleGraph.ediam_le_of_edist_le (pairUpper s t hs ht))
  obtain ⟨x, y, _, h⟩ := blockLower s t hs ht
  exact h.trans SimpleGraph.edist_le_ediam

/-- The two-run necklace is an endpoint of a pair attaining the diameter. -/
theorem two_run_attains_diameter (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ x y : FixedContentNecklace s t,
      x.val = twoRunCycle s t ∧
      (necklaceSwapGraph s t).edist x y = (necklaceSwapGraph s t).ediam := by
  obtain ⟨x, y, hx, h⟩ := blockLower s t hs ht
  refine ⟨x, y, hx, le_antisymm SimpleGraph.edist_le_ediam ?_⟩
  rwa [necklace_swap_diameter s t hs ht]

/-- For positive even counts this describes every ordered diametral pair in
both orientations, including the converse for every repeated-half partner. -/
theorem even_diametral_pairs (s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    (es : Even s) (et : Even t) (x y : FixedContentNecklace s t) :
    (necklaceSwapGraph s t).edist x y = (necklaceSwapGraph s t).ediam ↔
      (x.val = twoRunCycle s t ∧ hasRepeatedHalf y.val) ∨
      (y.val = twoRunCycle s t ∧ hasRepeatedHalf x.val) := by
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero t := ⟨ht.ne'⟩
  rw [necklace_swap_diameter s t hs ht, even_floor_term es et, even_floor_term et es,
    Nat.mul_comm s t, min_self]
  exact even_endpoints ht es et x y

end DiameterOfTheTwoColorNecklaceSwapGraph
