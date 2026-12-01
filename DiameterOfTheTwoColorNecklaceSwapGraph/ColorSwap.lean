/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.Definitions

/-! Color exchange on the necklace swap graph. -/

set_option autoImplicit false

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

theorem count_map_not (c : Cycle Bool) (b : Bool) :
    (c.map Bool.not).toMultiset.count (!b) = c.toMultiset.count b := by
  refine Quotient.inductionOn' c fun l => ?_
  change Multiset.count (!b) (Multiset.ofList (l.map Bool.not)) =
    Multiset.count b (Multiset.ofList l)
  rw [Multiset.coe_count, Multiset.coe_count]
  exact List.count_map_of_injective l Bool.not (by decide) b

@[simp] theorem map_not_involutive (c : Cycle Bool) :
    (c.map Bool.not).map Bool.not = c := by
  refine Quotient.inductionOn' c fun l => ?_
  change Cycle.ofList ((l.map Bool.not).map Bool.not) = Cycle.ofList l
  congr 1
  simp [List.map_map, Function.comp_def]

/-- Complement each bead, interchanging the numbers of black and white beads. -/
def swapColors {s t : ℕ} (x : FixedContentNecklace s t) : FixedContentNecklace t s :=
  ⟨x.val.map Bool.not, (count_map_not x.val false).trans x.property.2,
    (count_map_not x.val true).trans x.property.1⟩

@[simp] theorem swapColors_twice {s t : ℕ} (x : FixedContentNecklace s t) :
    swapColors (swapColors x) = x :=
  Subtype.ext (map_not_involutive x.val)

theorem swapColors_adj {s t : ℕ} {x y : FixedContentNecklace s t}
    (h : (necklaceSwapGraph s t).Adj x y) :
    (necklaceSwapGraph t s).Adj (swapColors x) (swapColors y) := by
  rcases h with ⟨hne, hxy | hyx⟩
  all_goals
    constructor
    · intro h
      exact hne (by simpa using congrArg swapColors h)
  · obtain ⟨tail, hx, hy⟩ := hxy
    right
    exact ⟨tail.map Bool.not, congrArg (Cycle.map Bool.not) hy,
      congrArg (Cycle.map Bool.not) hx⟩
  · obtain ⟨tail, hy, hx⟩ := hyx
    left
    exact ⟨tail.map Bool.not, congrArg (Cycle.map Bool.not) hx,
      congrArg (Cycle.map Bool.not) hy⟩

/-- Color exchange is an involutive graph isomorphism. -/
def colorSwapIso (s t : ℕ) : necklaceSwapGraph s t ≃g necklaceSwapGraph t s where
  toFun := swapColors
  invFun := swapColors
  left_inv := swapColors_twice
  right_inv := swapColors_twice
  map_rel_iff' := ⟨fun h => by simpa using swapColors_adj h, swapColors_adj⟩

private theorem swapColors_edist_le {s t : ℕ} (x y : FixedContentNecklace s t) :
    (necklaceSwapGraph t s).edist (swapColors x) (swapColors y) ≤
      (necklaceSwapGraph s t).edist x y := by
  change _ ≤ ⨅ p : (necklaceSwapGraph s t).Walk x y, (p.length : ℕ∞)
  refine le_iInf fun p => ?_
  simpa [colorSwapIso] using (p.map (colorSwapIso s t).toHom).edist_le

theorem swapColors_edist {s t : ℕ} (x y : FixedContentNecklace s t) :
    (necklaceSwapGraph t s).edist (swapColors x) (swapColors y) =
      (necklaceSwapGraph s t).edist x y := by
  refine le_antisymm (swapColors_edist_le x y) ?_
  simpa using swapColors_edist_le (swapColors x) (swapColors y)

private theorem swapColors_ediam_le (s t : ℕ) :
    (necklaceSwapGraph s t).ediam ≤ (necklaceSwapGraph t s).ediam := by
  apply SimpleGraph.ediam_le_of_edist_le
  intro x y
  rw [← swapColors_edist x y]
  exact SimpleGraph.edist_le_ediam

theorem swapColors_ediam (s t : ℕ) :
    (necklaceSwapGraph s t).ediam = (necklaceSwapGraph t s).ediam :=
  le_antisymm (swapColors_ediam_le s t) (swapColors_ediam_le t s)

theorem map_not_twoRunCycle (s t : ℕ) :
    (twoRunCycle s t).map Bool.not = twoRunCycle t s := by
  change Cycle.ofList ((List.replicate s true ++ List.replicate t false).map Bool.not) =
    Cycle.ofList (List.replicate t true ++ List.replicate s false)
  rw [List.map_append, List.map_replicate, List.map_replicate]
  exact Cycle.coe_eq_coe.mpr List.isRotated_append

private theorem hasRepeatedHalf_map_not {c : Cycle Bool} (h : hasRepeatedHalf c) :
    hasRepeatedHalf (c.map Bool.not) := by
  obtain ⟨w, rfl⟩ := h
  refine ⟨w.map Bool.not, ?_⟩
  exact congrArg Cycle.ofList (List.map_append ..)

theorem hasRepeatedHalf_map_not_iff (c : Cycle Bool) :
    hasRepeatedHalf (c.map Bool.not) ↔ hasRepeatedHalf c :=
  ⟨fun h => by simpa using hasRepeatedHalf_map_not h, hasRepeatedHalf_map_not⟩

end DiameterOfTheTwoColorNecklaceSwapGraph
