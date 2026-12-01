/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.Average
public import DiameterOfTheTwoColorNecklaceSwapGraph.Rigidity
public import DiameterOfTheTwoColorNecklaceSwapGraph.Potential
public import DiameterOfTheTwoColorNecklaceSwapGraph.WordExtremes
public import DiameterOfTheTwoColorNecklaceSwapGraph.ConcreteTransport

/-! The diameter equality cases for positive even contents. -/

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

private def CostLower {s t : ℕ} [NeZero s] (x y : Fin t → ZMod s) : Prop :=
  ∀ (p : Equiv.Perm (Fin t)) (r : ZMod s), t*s/4 ≤ ∑ i, cycleCost (y (p i) + r - x i)

private theorem even_edist_iff_costLower {s t : ℕ} [NeZero s]
    (es : Even s) (et : Even t) (x y : Fin t → ZMod s) :
    (necklaceSwapGraph s t).edist (particleNecklace x) (particleNecklace y) =
      ((t*s/4 : ℕ) : ℕ∞) ↔ CostLower x y := by
  rw [particleNecklace_edist]
  constructor
  · intro h p r
    have hle : ((t*s/4 : ℕ) : ℕ∞) ≤ (labelledCost x (fun i => y (p i) + r) : ℕ∞) :=
      h.ge.trans (iInf_le_of_le p (iInf_le _ r))
    exact_mod_cast hle
  · intro h
    apply le_antisymm
    · obtain ⟨r, hr⟩ := exists_rotation_cost_le x y (Equiv.refl _)
      rw [even_floor_term es et] at hr
      exact iInf_le_of_le (Equiv.refl _) (iInf_le_of_le r (by exact_mod_cast hr))
    · exact le_iInf fun p => le_iInf fun r => by exact_mod_cast h p r

private theorem sum_of_pile {s t : ℕ} [NeZero s] (x y : Fin t → ZMod s)
    (a : ZMod s) (ha : ∀ i, x i = a) (p : Equiv.Perm (Fin t)) (r : ZMod s) :
    ∑ i, cycleCost (y (p i) + r - x i) = pilePotential y (r - a) := by
  unfold pilePotential
  simp_rw [ha, add_sub_assoc]
  exact Equiv.sum_comp p (fun i => cycleCost (y i + (r-a)))

private theorem pile_costLower_iff {m t : ℕ} [NeZero (2*m)] (et : Even t)
    (x y : Fin t → ZMod (2*m)) (a : ZMod (2*m)) (ha : ∀ i, x i = a) :
    CostLower x y ↔ ∀ j : ZMod (2*m), siteMultiplicity y j =
        siteMultiplicity y (j + (m : ZMod (2*m))) := by
  constructor
  · intro h
    apply (pilePotential_constant_iff y).mp
    have he (r : ZMod (2*m)) : pilePotential y r = t*(2*m)/4 := by
      have eq := even_matching_cost_eq x y ⟨m, by omega⟩ et h (Equiv.refl _) (r+a)
      rwa [sum_of_pile x y a ha, add_sub_cancel_right] at eq
    intro r
    exact (he r).trans (he 0).symm
  · intro h p r
    rw [sum_of_pile x y a ha]
    have hc := (pilePotential_constant_iff y).mpr h
    have hsum := pilePotential_antipodal_sum y (r-a)
    simp only [hc] at hsum ⊢
    have hprod : t*(2*m) = 2*(t*m) := by ring
    rw [hprod]
    omega

private theorem pile_edist_iff_square {m t : ℕ} [NeZero (2*m)] (et : Even t)
    (x y : Fin t → ZMod (2*m)) (a : ZMod (2*m)) (ha : ∀ i, x i = a) :
    (necklaceSwapGraph (2*m) t).edist (particleNecklace x) (particleNecklace y) =
      ((t*(2*m)/4 : ℕ) : ℕ∞) ↔ hasRepeatedHalf (particleNecklace y).val := by
  rw [even_edist_iff_costLower ⟨m, by omega⟩ et, pile_costLower_iff et x y a ha]
  change _ ↔ hasRepeatedHalf (gapNecklace (siteMultiplicity y) (sum_siteMultiplicity y)).val
  rw [gapNecklace_repeated_iff _ _ m (by omega)]
  exact ⟨fun h j => (h j).symm, fun h j => (h j).symm⟩

/-- Every ordered extremal pair and its converse, at the integer quarter-product. -/
theorem even_endpoints {s t : ℕ} [NeZero s] (ht : 0 < t)
    (es : Even s) (et : Even t) (x y : FixedContentNecklace s t) :
    (necklaceSwapGraph s t).edist x y = ((t*s/4 : ℕ) : ℕ∞) ↔
      (x.val = twoRunCycle s t ∧ hasRepeatedHalf y.val) ∨
      (y.val = twoRunCycle s t ∧ hasRepeatedHalf x.val) := by
  obtain ⟨m, hm⟩ := es
  rw [← two_mul] at hm
  subst s
  obtain ⟨u, rfl⟩ := particleNecklace_surjective x
  obtain ⟨v, rfl⟩ := particleNecklace_surjective y
  constructor
  · intro hd
    have hl := (even_edist_iff_costLower ⟨m, by omega⟩ et u v).mp hd
    have he := even_matching_cost_eq u v ⟨m, by omega⟩ et hl
    have rigid := matching_rigidity u v (fun p r =>
      (he p r).trans (he (Equiv.refl _) r).symm)
    let i₀ : Fin t := ⟨0, ht⟩
    rcases rigid with hu | hv
    · have h := fun i => hu i i₀
      exact Or.inl ⟨(particleNecklace_twoRun_iff u).mpr ⟨_, h⟩,
        (pile_edist_iff_square et u v _ h).mp hd⟩
    · have h := fun i => hv i i₀
      rw [SimpleGraph.edist_comm] at hd
      exact Or.inr ⟨(particleNecklace_twoRun_iff v).mpr ⟨_, h⟩,
        (pile_edist_iff_square et v u _ h).mp hd⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · obtain ⟨a, ha⟩ := (particleNecklace_twoRun_iff u).mp hu
      exact (pile_edist_iff_square et u v a ha).mpr hv
    · obtain ⟨a, ha⟩ := (particleNecklace_twoRun_iff v).mp hv
      rw [SimpleGraph.edist_comm]
      exact (pile_edist_iff_square et v u a ha).mpr hu

end DiameterOfTheTwoColorNecklaceSwapGraph
