/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.ColorSwap

/-! A single bead of either color determines a unique necklace. -/

set_option autoImplicit false

public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

private theorem one_black_list {l : List Bool} {t : ℕ}
    (hone : l.count true = 1) (hwhite : l.count false = t) :
    Cycle.ofList l = twoRunCycle 1 t := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem
    (List.count_pos_iff.mp (show 0 < l.count true by omega))
  have hnone : (right ++ left).count true = 0 := by
    simp only [List.count_append, List.count_cons_self] at hone ⊢
    omega
  have hall : ∀ b ∈ right ++ left, false = b := by
    intro b hb
    cases b with
    | false => rfl
    | true => exact False.elim (List.not_mem_of_count_eq_zero hnone hb)
  have hlen := List.count_eq_length.mpr hall
  have hcount : (right ++ left).count false = t := by
    simpa [List.count_cons, Nat.add_comm] using hwhite
  have hrepl : right ++ left = List.replicate t false :=
    List.eq_replicate_iff.mpr ⟨hlen.symm.trans hcount, fun b hb => (hall b hb).symm⟩
  calc
    Cycle.ofList (left ++ true :: right) =
        Cycle.ofList ((true :: right) ++ left) := Cycle.coe_eq_coe.mpr List.isRotated_append
    _ = twoRunCycle 1 t := by
      change Cycle.ofList (true :: (right ++ left)) = Cycle.ofList (true :: List.replicate t false)
      rw [hrepl]

theorem one_black_eq_block {t : ℕ} (x : FixedContentNecklace 1 t) :
    x.val = twoRunCycle 1 t := by
  obtain ⟨c, h⟩ := x
  induction c using Quotient.inductionOn' with
  | h l =>
    apply one_black_list
    · simpa only [Cycle.mk''_eq_coe, Cycle.coe_toMultiset, Multiset.coe_count] using h.1
    · simpa only [Cycle.mk''_eq_coe, Cycle.coe_toMultiset, Multiset.coe_count] using h.2

theorem one_white_eq_block {s : ℕ} (x : FixedContentNecklace s 1) :
    x.val = twoRunCycle s 1 := by
  have h := congrArg (Cycle.map Bool.not) (one_black_eq_block (swapColors x))
  change (x.val.map Bool.not).map Bool.not = (twoRunCycle 1 s).map Bool.not at h
  simpa [map_not_twoRunCycle] using h

theorem single_bead_ediam {s t : ℕ} (h : s = 1 ∨ t = 1) :
    (necklaceSwapGraph s t).ediam = 0 := by
  rcases h with rfl | rfl
  · let _ : Subsingleton (FixedContentNecklace 1 t) :=
      ⟨fun x y => Subtype.ext ((one_black_eq_block x).trans (one_black_eq_block y).symm)⟩
    exact SimpleGraph.ediam_eq_zero_of_subsingleton
  · let _ : Subsingleton (FixedContentNecklace s 1) :=
      ⟨fun x y => Subtype.ext ((one_white_eq_block x).trans (one_white_eq_block y).symm)⟩
    exact SimpleGraph.ediam_eq_zero_of_subsingleton

theorem single_bead_diameter_formula {s t : ℕ} (h : s = 1 ∨ t = 1) :
    (necklaceSwapGraph s t).ediam =
      ((min (t * (s ^ 2 / 4) / s) (s * (t ^ 2 / 4) / t) : ℕ) : ℕ∞) := by
  rw [single_bead_ediam h]
  rcases h with rfl | rfl <;> simp

theorem single_bead_block_attains {s t : ℕ} (h : s = 1 ∨ t = 1) :
    ∃ x y : FixedContentNecklace s t,
      x.val = twoRunCycle s t ∧
      (necklaceSwapGraph s t).edist x y = (necklaceSwapGraph s t).ediam := by
  have hcontent : (twoRunCycle s t).toMultiset.count true = s ∧
      (twoRunCycle s t).toMultiset.count false = t := by
    change Multiset.count true (Multiset.ofList _) = s ∧
      Multiset.count false (Multiset.ofList _) = t
    simp [Multiset.coe_count, List.count_replicate]
  let x : FixedContentNecklace s t := ⟨twoRunCycle s t, hcontent⟩
  exact ⟨x, x, rfl, (SimpleGraph.edist_eq_zero_iff.mpr rfl).trans (single_bead_ediam h).symm⟩

end DiameterOfTheTwoColorNecklaceSwapGraph
