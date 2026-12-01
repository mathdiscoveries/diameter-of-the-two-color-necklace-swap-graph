/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.GapMove
public import DiameterOfTheTwoColorNecklaceSwapGraph.Counts
public import DiameterOfTheTwoColorNecklaceSwapGraph.Transport

/-! Necklace distance as an infimum over rotations and matchings of individual white units. -/

@[expose] public section
namespace DiameterOfTheTwoColorNecklaceSwapGraph

variable {s t : ℕ} [NeZero s]

/-- Mark the clockwise gaps by their black beads, then forget the labels of the white units. -/
def particleNecklace (x : Fin t → ZMod s) : FixedContentNecklace s t :=
  gapNecklace (siteMultiplicity x) (sum_siteMultiplicity x)

theorem particleNecklace_surjective :
    Function.Surjective (particleNecklace (s := s) (t := t)) := by
  intro v
  obtain ⟨g,hg,rfl⟩ := exists_gapNecklace v
  obtain ⟨x,rfl⟩ := exists_siteMultiplicity g hg
  exact ⟨x,rfl⟩

/-- A common rotation and a relabelling give every representation of a necklace. -/
theorem particleNecklace_fiber (x y : Fin t → ZMod s) :
    particleNecklace x = particleNecklace y ↔
      ∃ (p : Equiv.Perm (Fin t)) (r : ZMod s), x = fun j => y (p j) + r := by
  unfold particleNecklace
  rw [gapNecklace_eq_iff]
  constructor
  · rintro ⟨r,h⟩
    have eqv : siteMultiplicity x = siteMultiplicity (fun j => y j + r) := by
      funext k
      rw [siteMultiplicity_add, h]
      simp
    obtain ⟨p,hp⟩ := exists_perm_of_siteMultiplicity_eq eqv
    exact ⟨p,r,hp⟩
  · rintro ⟨p,r,rfl⟩
    refine ⟨r, fun k => ?_⟩
    change siteMultiplicity y k = siteMultiplicity (fun j => (y ∘ p) j + r) (k+r)
    rw [siteMultiplicity_add, siteMultiplicity_comp_perm, add_sub_cancel_right]

private theorem counts_to_gap (x : Fin t → ZMod s) (g : ZMod s → ℕ)
    (he : siteMultiplicity x = g) :
    particleNecklace x = gapNecklace g (he ▸ sum_siteMultiplicity x) := by
  subst g
  rfl

omit [NeZero s] in
private theorem moving_one_count (x : Fin t → ZMod s) (i : Fin t) (v : ZMod s)
    (f : ZMod s → ℕ) (h : siteMultiplicity x = addWhite f (x i)) :
    siteMultiplicity (Function.update x i v) = addWhite f v := by
  funext k
  have hu := siteMultiplicity_update x i v k
  rw [h] at hu
  unfold addWhite at hu ⊢
  omega

/-- An indexed unit can cross either bounding black bead in at most one graph step. -/
theorem particleStep_project (x y : Fin t → ZMod s) (h : ParticleStep x y) :
    (necklaceSwapGraph s t).edist (particleNecklace x) (particleNecklace y) ≤ 1 := by
  obtain ⟨i,hi⟩ := h
  let f := offSiteMultiplicity x i
  have hf : siteMultiplicity x = addWhite f (x i) := funext (siteMultiplicity_split x i)
  rcases hi with rfl | rfl
  · rw [counts_to_gap x _ hf,
      counts_to_gap _ _ (moving_one_count x i _ f hf)]
    apply gap_project
  · rw [SimpleGraph.edist_comm, counts_to_gap x _ hf,
      counts_to_gap _ _ (moving_one_count x i _ f hf)]
    have h1 := (moving_one_count x i (x i - 1) f hf) ▸ sum_siteMultiplicity (Function.update x i (x i-1))
    have h2 : ∑ k, addWhite f (x i-1+1) k = t := by
      simp only [sub_add_cancel]
      exact hf ▸ sum_siteMultiplicity x
    simpa only [sub_add_cancel] using gap_project f (x i-1) h1 h2

/-- Every necklace edge lifts from the given marking by moving one of its indexed white units. -/
theorem particleStep_lift (x : Fin t → ZMod s) (v : FixedContentNecklace s t)
    (h : (necklaceSwapGraph s t).Adj (particleNecklace x) v) :
    ∃ y, ParticleStep x y ∧ particleNecklace y = v := by
  obtain ⟨f,k,l,hkl,hf,hv⟩ := gap_lift (siteMultiplicity x) (sum_siteMultiplicity x) v h
  have hpos : 0 < siteMultiplicity x k := by simp [hf,addWhite]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  have hik : x i = k := (Finset.mem_filter.mp hi).2
  refine ⟨Function.update x i l, ⟨i, ?_⟩, Subtype.ext ?_⟩
  · rcases hkl with hkl | hkl
    · right; congr 1; rw [hik, hkl, add_sub_cancel_right]
    · left; congr 1; rw [hik,hkl]
  · change Cycle.ofList (gapWord (gapList (siteMultiplicity (Function.update x i l)))) = v.val
    rw [moving_one_count x i l f (hik ▸ hf), hv]

theorem particleNecklace_edist (x y : Fin t → ZMod s) :
    (necklaceSwapGraph s t).edist (particleNecklace x) (particleNecklace y) =
      ⨅ (p : Equiv.Perm (Fin t)) (r : ZMod s), (labelledCost x (fun j => y (p j)+r) : ℕ∞) :=
  edist_eq_rotation_matching _ _ particleStep_project particleStep_lift particleNecklace_fiber x y

end DiameterOfTheTwoColorNecklaceSwapGraph
