/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.Basic

/-!
# Sanity checks for `DiameterOfTheTwoColorNecklaceSwapGraph`

Kernel-checked non-vacuity witnesses (`∃ ..., True`) for all three compared theorems
and affirmative/negative definition tests for all four public definitions
(`FixedContentNecklace`, `necklaceSwapGraph`, `twoRunCycle`, `hasRepeatedHalf`).
Zero `sorry`, zero `native_decide`, standard axioms only.

Generated and checked by AI systems.
-/

set_option autoImplicit false

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

theorem necklace_swap_diameter_nonvacuous :
    ∃ (s t : ℕ) (_ : 0 < s) (_ : 0 < t), True :=
  ⟨1, 1, by decide, by decide, trivial⟩

theorem two_run_attains_diameter_nonvacuous :
    ∃ (s t : ℕ) (_ : 0 < s) (_ : 0 < t), True :=
  necklace_swap_diameter_nonvacuous

theorem even_diametral_pairs_nonvacuous :
    ∃ (s t : ℕ) (_ : 0 < s) (_ : 0 < t) (_ : Even s) (_ : Even t)
      (_ _ : FixedContentNecklace s t), True :=
  ⟨2, 2, by decide, by decide, ⟨1, rfl⟩, ⟨1, rfl⟩,
    ⟨Cycle.ofList [true, true, false, false], by decide⟩,
    ⟨Cycle.ofList [true, false, true, false], by decide⟩, trivial⟩

theorem two_run_has_prescribed_content :
    ∃ x : FixedContentNecklace 2 3,
      x.val = twoRunCycle 2 3 ∧
      x.val = Cycle.ofList [true, true, false, false, false] :=
  ⟨⟨twoRunCycle 2 3, by decide⟩, rfl, rfl⟩

theorem wrong_content_excluded :
    ¬ ∃ x : FixedContentNecklace 2 3,
      x.val = Cycle.ofList [false, false, true, true, true] := by
  rintro ⟨x, hx⟩
  have h := x.property.1
  rw [hx] at h
  exact (by decide : (Cycle.ofList [false, false, true, true, true]).toMultiset.count true ≠ 2) h

theorem two_run_differs_from_alternating :
    twoRunCycle 2 2 ≠ Cycle.ofList [true, false, true, false] := by decide

theorem alternating_has_repeated_half :
    hasRepeatedHalf (Cycle.ofList [true, false, true, false]) :=
  ⟨[true, false], rfl⟩

theorem two_run_lacks_repeated_half : ¬ hasRepeatedHalf (twoRunCycle 2 2) := by
  rintro ⟨w, hw⟩
  have hlen := congrArg Cycle.length hw
  change 4 = (w ++ w).length at hlen
  rw [List.length_append] at hlen
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (show w.length = 2 by omega)
  cases a <;> cases b <;> revert hw <;> decide

theorem reflection_can_change_a_necklace :
    (⟨Cycle.ofList [false, false, true, false, true, true], by decide⟩ :
      FixedContentNecklace 3 3) ≠
      ⟨Cycle.ofList [true, true, false, true, false, false], by decide⟩ := by decide

theorem swap_between_distinct_necklaces :
    (necklaceSwapGraph 2 2).Adj
      ⟨Cycle.ofList [true, true, false, false], by decide⟩
      ⟨Cycle.ofList [false, true, false, true], by decide⟩ := by
  constructor
  · intro heq
    exact two_run_differs_from_alternating
      ((congrArg Subtype.val heq).trans (by decide))
  · exact Or.inl ⟨[false, true], by decide, rfl⟩

theorem swap_has_no_self_edge (s t : ℕ) (x : FixedContentNecklace s t) :
    ¬ (necklaceSwapGraph s t).Adj x x :=
  (necklaceSwapGraph s t).loopless.irrefl x

theorem block_cannot_alternate_in_one_swap :
    ¬ (necklaceSwapGraph 3 3).Adj
      ⟨twoRunCycle 3 3, by decide⟩
      ⟨Cycle.ofList [true, false, true, false, true, false], by decide⟩ := by
  rintro ⟨_, ⟨tail, hx, hy⟩ | ⟨tail, hx, hy⟩⟩
  all_goals
    have hlen := congrArg Cycle.length hx
    change 6 = tail.length + 1 + 1 at hlen
    obtain ⟨a, b, c, d, rfl⟩ :=
      List.length_eq_four.mp (show tail.length = 4 by omega)
    cases a <;> cases b <;> cases c <;> cases d <;> revert hx hy <;> decide

end DiameterOfTheTwoColorNecklaceSwapGraph
