/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace DiameterOfTheTwoColorNecklaceSwapGraph

def siteMultiplicity {s t : ℕ} (y : Fin t → ZMod s) (x : ZMod s) : ℕ :=
  (Finset.univ.filter (fun i => y i = x)).card

variable {s t : ℕ}

theorem sum_siteMultiplicity [NeZero s] (y : Fin t → ZMod s) :
    ∑ x, siteMultiplicity y x = t := by
  simpa [siteMultiplicity] using
    (Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

private def sigmaFstFiber {α : Type*} (β : α → Type*) (x : α) :
    {p : Sigma β // p.1 = x} ≃ β x where
  toFun := fun ⟨⟨_, u⟩, h⟩ => h ▸ u
  invFun := fun u => ⟨⟨x, u⟩, rfl⟩
  left_inv := by rintro ⟨⟨j,u⟩, rfl⟩; rfl
  right_inv := by intro; rfl

theorem exists_siteMultiplicity [NeZero s] (g : ZMod s → ℕ) (hg : ∑ x, g x = t) :
    ∃ y : Fin t → ZMod s, siteMultiplicity y = g := by
  classical
  let e : Fin t ≃ Σ x, Fin (g x) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hg])
  refine ⟨fun i => (e i).1, ?_⟩
  funext x
  let a := e.subtypeEquivOfSubtype (p := fun p => p.1 = x)
  have h := Fintype.card_congr (a.trans (sigmaFstFiber (fun j => Fin (g j)) x))
  simpa only [Fintype.card_subtype, Fintype.card_fin, siteMultiplicity] using h

theorem exists_perm_of_siteMultiplicity_eq {x y : Fin t → ZMod s}
    (h : siteMultiplicity x = siteMultiplicity y) :
    ∃ p : Equiv.Perm (Fin t), x = y ∘ p := by
  classical
  let e (k : ZMod s) : {i // x i = k} ≃ {i // y i = k} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype, siteMultiplicity] using congrFun h k)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem siteMultiplicity_comp_perm (y : Fin t → ZMod s) (p : Equiv.Perm (Fin t)) :
    siteMultiplicity (y ∘ p) = siteMultiplicity y := by
  funext k
  have h := Fintype.card_congr (p.subtypeEquivOfSubtype (p := fun i => y i = k))
  simpa only [Function.comp_apply, Fintype.card_subtype, siteMultiplicity] using h

theorem siteMultiplicity_add (y : Fin t → ZMod s) (r k : ZMod s) :
    siteMultiplicity (fun i => y i + r) k = siteMultiplicity y (k-r) := by
  simp only [siteMultiplicity, eq_sub_iff_add_eq]

def offSiteMultiplicity (y : Fin t → ZMod s) (i : Fin t) (k : ZMod s) : ℕ :=
  ((Finset.univ.erase i).filter fun j => y j = k).card

theorem siteMultiplicity_split (y : Fin t → ZMod s) (i : Fin t) (k : ZMod s) :
    siteMultiplicity y k = offSiteMultiplicity y i k + if k = y i then 1 else 0 := by
  classical
  unfold siteMultiplicity offSiteMultiplicity
  nth_rw 1 [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.filter_insert]
  by_cases h : y i = k
  · rw [ite_eq_left h, ite_eq_left h.symm, Finset.card_insert_of_notMem]
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Nat.add_zero]

theorem offSiteMultiplicity_update (y : Fin t → ZMod s) (i : Fin t) (v k : ZMod s) :
    offSiteMultiplicity (Function.update y i v) i k = offSiteMultiplicity y i k := by
  unfold offSiteMultiplicity
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem siteMultiplicity_update (y : Fin t → ZMod s) (i : Fin t) (v k : ZMod s) :
    siteMultiplicity (Function.update y i v) k + (if k = y i then 1 else 0) =
      siteMultiplicity y k + (if k = v then 1 else 0) := by
  rw [siteMultiplicity_split (Function.update y i v) i, offSiteMultiplicity_update,
    Function.update_self, siteMultiplicity_split y i]
  omega

end DiameterOfTheTwoColorNecklaceSwapGraph
