/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.GapWords
public import DiameterOfTheTwoColorNecklaceSwapGraph.Counts

/-! Single piles and antipodal gap symmetry characterize the two endpoint word shapes. -/

@[expose] public section
namespace DiameterOfTheTwoColorNecklaceSwapGraph

private theorem square_iff_rotate {α : Type*} (l : List α) (m : ℕ)
    (hlen : l.length = m + m) :
    (∃ a : List α, l = a ++ a) ↔ l.rotate m = l := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha : a.length = m := by simp at hlen; omega
    rw [← ha, List.rotate_append_length_eq]
  · intro hr
    let a := l.take m
    let b := l.drop m
    have ha : a.length = m := by simp [a, hlen]
    have hb : b.length = m := by simp [b, hlen]
    have hab : a ++ b = l := List.take_append_drop ..
    have hba : b ++ a = l := by
      rw [← hab, ← ha, List.rotate_append_length_eq] at hr
      exact hr.trans hab
    have ht := congrArg (List.take m) (hab.trans hba.symm)
    have h : a = b := by
      rw [← ha, List.take_append_length, ha, ← hb, List.take_append_length] at ht
      exact ht
    exact ⟨a, by simpa [← h] using hab.symm⟩

private theorem square_of_rotated_square {α : Type*} {w l : List α}
    (h : (w ++ w).IsRotated l) : ∃ v, l = v ++ v := by
  obtain ⟨n, rfl⟩ := h
  refine (square_iff_rotate _ w.length (by simp)).mpr ?_
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, List.rotate_append_length_eq]

theorem repeatedHalf_gapWord_iff (g : List ℕ) :
    hasRepeatedHalf (Cycle.ofList (gapWord g)) ↔ ∃ p, g = p ++ p := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := square_of_rotated_square (Cycle.coe_eq_coe.mp hw.symm)
    cases g with
    | nil => exact ⟨[], rfl⟩
    | cons k g =>
      cases v with
      | nil => simp [gapWord] at hv
      | cons b tail =>
        have hb : b = true := by
          simpa [gapWord] using (congrArg List.head? hv).symm
        subst b
        obtain ⟨p, hp⟩ := exists_gapWord_cons tail
        refine ⟨p, gapWord_injective ?_⟩
        rw [gapWord_append, hp, hv]
  · rintro ⟨p, rfl⟩
    exact ⟨gapWord p, by simp [gapWord]⟩

private theorem periodic_gaps_iff {s : ℕ} [NeZero s] (g : ZMod s → ℕ) (m : ℕ)
    (hs : s = m + m) :
    (∃ p, gapList g = p ++ p) ↔ ∀ j : ZMod s, g (j + m) = g j := by
  rw [square_iff_rotate _ m (by simpa using hs), gapList_rotate, gapList_injective.eq_iff]
  exact funext_iff

private theorem gapWord_zeros (n : ℕ) :
    gapWord (List.replicate n 0) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, gapWord] using congrArg (List.cons true) ih

private theorem gapList_singleton {s : ℕ} [NeZero s] (t : ℕ) :
    gapList (fun j : ZMod s => if j = 0 then t else 0) = t :: List.replicate (s-1) 0 := by
  have hs := NeZero.pos s
  apply List.ext_getElem (by simp [gapList]; omega)
  intro i hi _
  cases i with
  | zero => simp [gapList]
  | succ i =>
    have hi' : i+1 < s := by simpa [gapList] using hi
    have hj : ((i+1 : ℕ) : ZMod s) ≠ 0 := by
      intro he
      have he' := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hi', ZMod.val_zero] at he'
      omega
    have hj' : (i : ZMod s) + 1 ≠ 0 := by simpa using hj
    simp [gapList, hj']

private theorem single_pile_cycle {s : ℕ} [NeZero s] (t : ℕ) :
    Cycle.ofList (gapWord (gapList (fun j : ZMod s => if j = 0 then t else 0))) =
      twoRunCycle s t := by
  rw [gapList_singleton]
  have hz := gapWord_zeros (s-1)
  have hw : gapWord (t :: List.replicate (s-1) 0) =
      (true :: List.replicate t false) ++ List.replicate (s-1) true := by
    simpa [gapWord] using congrArg (List.append (true :: List.replicate t false)) hz
  rw [hw, twoRunCycle]
  apply Cycle.coe_eq_coe.mpr
  apply List.isRotated_append.trans
  have h : List.replicate (s-1) true ++ (true :: List.replicate t false) =
      List.replicate s true ++ List.replicate t false := by
    have hs : s-1+1 = s := by have := NeZero.pos s; omega
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (show (List.replicate (s-1) true ++ [true]) ++ List.replicate t false =
        List.replicate s true ++ List.replicate t false by
        rw [← List.replicate_succ', hs])
  rw [h]

private theorem twoRun_iff_aux {s : ℕ} [NeZero s] (g : ZMod s → ℕ) (t : ℕ) :
    Cycle.ofList (gapWord (gapList g)) = twoRunCycle s t ↔
      ∃ a : ZMod s, ∀ j, g j = if j = a then t else 0 := by
  rw [← single_pile_cycle t, Cycle.coe_eq_coe, gapWord_rotated_iff, gapList_rotated_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun j => ?_⟩
    simpa [sub_eq_zero] using (ha (j - a)).symm
  · rintro ⟨a, ha⟩
    refine ⟨a, fun j => ?_⟩
    simpa using (ha (j + a)).symm

private theorem particle_pile_iff {s t : ℕ} [NeZero s] (x : Fin t → ZMod s) :
    (∃ a : ZMod s, ∀ j, siteMultiplicity x j = if j = a then t else 0) ↔
      ∃ a : ZMod s, ∀ i, x i = a := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun i => ?_⟩
    by_contra h
    have hm : 0 < siteMultiplicity x (x i) :=
      Finset.card_pos.mpr ⟨i, by simp⟩
    simp [ha, h] at hm
  · rintro ⟨a, ha⟩
    refine ⟨a, fun j => ?_⟩
    by_cases h : j = a
    · subst j; simp [siteMultiplicity, ha]
    · simp [siteMultiplicity, ha, h, Ne.symm h]

/-- All white beads lie in one gap exactly when each color is a single run. -/
theorem gapNecklace_twoRun_iff {s t : ℕ} [NeZero s] (g : ZMod s → ℕ)
    (ht : ∑ i, g i = t) :
    (gapNecklace g ht).val = twoRunCycle s t ↔
      ∃ a : ZMod s, ∀ j, g j = if j = a then t else 0 :=
  twoRun_iff_aux g t

/-- A cyclic word is a square precisely when the clockwise gap vector has half period. -/
theorem gapNecklace_repeated_iff {s t : ℕ} [NeZero s] (g : ZMod s → ℕ)
    (ht : ∑ i, g i = t) (m : ℕ) (hs : s = m + m) :
    hasRepeatedHalf (gapNecklace g ht).val ↔ ∀ j : ZMod s, g (j + m) = g j :=
  (repeatedHalf_gapWord_iff (gapList g)).trans (periodic_gaps_iff g m hs)

/-- In a labelled placement, one gap carries all particles iff every label has the same site. -/
theorem particleNecklace_twoRun_iff {s t : ℕ} [NeZero s] (x : Fin t → ZMod s) :
    (gapNecklace (siteMultiplicity x) (sum_siteMultiplicity x)).val = twoRunCycle s t ↔
      ∃ a : ZMod s, ∀ i, x i = a :=
  (gapNecklace_twoRun_iff _ _).trans (particle_pile_iff x)

end DiameterOfTheTwoColorNecklaceSwapGraph
