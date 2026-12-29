/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.GapWords
import Mathlib.Tactic.Abel

/-! With at least one black bead, transferring one white bead between neighboring gaps
either leaves the necklace unchanged or traverses one edge. Every necklace edge lifts
to such a transfer from any indexing of the source gaps. -/

@[expose] public section
namespace DiameterOfTheTwoColorNecklaceSwapGraph

/-- Moving one white bead across the black bead between two successive gaps. -/
def cutTransfer (x y : Cycle Bool) : Prop :=
  ∃ (a b : ℕ) (u : List ℕ),
    x = Cycle.ofList (gapWord (a :: (b + 1) :: u)) ∧
    y = Cycle.ofList (gapWord ((a + 1) :: b :: u))

private theorem cycle_append_swap (a b : List Bool) :
    Cycle.ofList (a ++ b) = Cycle.ofList (b ++ a) :=
  Cycle.coe_eq_coe.mpr List.isRotated_append

private theorem encode_cut_source (a b : ℕ) (u : List ℕ) :
    Cycle.ofList (gapWord (a :: (b + 1) :: u)) =
      Cycle.ofList (true :: false :: (List.replicate b false ++ gapWord u ++
        (true :: List.replicate a false))) := by
  have h := cycle_append_swap (true :: List.replicate a false)
    (true :: false :: (List.replicate b false ++ gapWord u))
  simpa [gapWord_cons, List.replicate_succ, List.append_assoc] using h

private theorem encode_cut_target (a b : ℕ) (u : List ℕ) :
    Cycle.ofList (gapWord ((a + 1) :: b :: u)) =
      Cycle.ofList (false :: true :: (List.replicate b false ++ gapWord u ++
        (true :: List.replicate a false))) := by
  have h := cycle_append_swap (true :: List.replicate a false)
    (false :: true :: (List.replicate b false ++ gapWord u))
  simpa [gapWord_cons, List.replicate_succ', List.append_assoc] using h

private theorem split_tail (tail : List Bool) :
    ∃ (b : ℕ) (v : List ℕ), tail = List.replicate b false ++ gapWord v := by
  exact ⟨_, _, (decodeGaps_rebuild tail).symm⟩

private theorem get_last_gap (v : List ℕ) (hv : v ≠ []) :
    ∃ (u : List ℕ) (a : ℕ), v = u ++ [a] := by
  induction v using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u a ih => exact ⟨u, a, rfl⟩

private theorem transfer_iff_tail (x y : Cycle Bool) (hxy : x ≠ y) :
    cutTransfer x y ↔
    ∃ tail : List Bool, x = Cycle.ofList (true :: false :: tail) ∧
      y = Cycle.ofList (false :: true :: tail) := by
  constructor
  · rintro ⟨a,b,u,rfl,rfl⟩
    exact ⟨_, encode_cut_source a b u, encode_cut_target a b u⟩
  · rintro ⟨tail, rfl, rfl⟩
    obtain ⟨b, v, rfl⟩ := split_tail tail
    have hv : v ≠ [] := by
      rintro rfl
      apply hxy
      have h := Cycle.coe_cons_eq_coe_append
        (true :: List.replicate b false) false
      have hrep : List.replicate b false ++ [false] = false :: List.replicate b false :=
        (List.replicate_succ' (a := false) (n := b)).symm.trans (List.replicate_succ (a := false) (n := b))
      simpa [gapWord, hrep] using h.symm
    obtain ⟨u, a, rfl⟩ := get_last_gap v hv
    refine ⟨a, b, u, ?_, ?_⟩
    · rw [encode_cut_source, gapWord_append]
      simp [gapWord, List.append_assoc]
    · rw [encode_cut_target, gapWord_append]
      simp [gapWord, List.append_assoc]

/-- An edge is exactly a unit transfer between cyclically consecutive gaps,
viewed in either orientation, whose endpoints represent different necklaces. -/
theorem necklace_adj_iff_cutTransfer {s t : ℕ} (x y : FixedContentNecklace s t) :
    (necklaceSwapGraph s t).Adj x y ↔
      x ≠ y ∧ (cutTransfer x.val y.val ∨ cutTransfer y.val x.val) := by
  change (x ≠ y ∧ _) ↔ _
  apply and_congr_right
  intro hxy
  have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  rw [transfer_iff_tail _ _ hval, transfer_iff_tail _ _ hval.symm]

/-- Restore one white bead at its current gap site. -/
def addWhite {s : ℕ} (g : ZMod s → ℕ) (k i : ZMod s) : ℕ :=
  g i + if i = k then 1 else 0

private abbrev gapCycle {s : ℕ} [NeZero s] (g : ZMod s → ℕ) : Cycle Bool :=
  Cycle.ofList (gapWord (gapList g))

private theorem gapCycle_eq_iff {s : ℕ} [NeZero s] (g h : ZMod s → ℕ) :
    gapCycle g = gapCycle h ↔ ∃ r : ZMod s, ∀ i, h i = g (i+r) :=
  Cycle.coe_eq_coe.trans ((gapWord_rotated_iff _ _).trans (gapList_rotated_iff g h))

private theorem gapCycle_shift {s : ℕ} [NeZero s] (g : ZMod s → ℕ) (r : ZMod s) :
    gapCycle g = gapCycle (fun i => g (i+r)) :=
  (gapCycle_eq_iff _ _).mpr ⟨r, fun _ => rfl⟩

private theorem addWhite_shift {s : ℕ} (g : ZMod s → ℕ) (k r : ZMod s) :
    (fun i => addWhite g k (i+r)) = addWhite (fun i => g (i+r)) (k-r) := by
  funext i
  simp only [addWhite, eq_sub_iff_add_eq]

private theorem gapList_addWhite_get {s : ℕ} [NeZero s] (g : ZMod s → ℕ) (k : ZMod s)
    (i : ℕ) (hi : i < s) :
    (gapList (addWhite g k))[i]'(by simpa using hi) =
      (gapList g)[i]'(by simpa using hi) + if (i : ZMod s) = k then 1 else 0 := by
  simp [gapList, addWhite]

private theorem gapList_addWhite_first {s : ℕ} [NeZero s] (g : ZMod s → ℕ)
    (a b : ℕ) (u : List ℕ) (hp : gapList g = a :: b :: u) :
    gapList (addWhite g 0) = (a+1) :: b :: u ∧
    gapList (addWhite g 1) = a :: (b+1) :: u := by
  have hlen := congrArg List.length hp
  simp at hlen
  have hs : 1 < s := by omega
  constructor <;> apply List.ext_getElem
  all_goals try (solve | simp [hlen])
  all_goals
    intro i hi hi'
    have hiS : i < s := by simpa only [length_gapList] using hi
    rw [gapList_addWhite_get _ _ _ hiS]
    have hcast (j : ℕ) (hj : j < s) : ((i : ZMod s) = (j : ZMod s)) ↔ i = j := by
      constructor
      · intro hh
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hiS, Nat.mod_eq_of_lt hj] using congrArg ZMod.val hh
      · rintro rfl
        rfl
    have hz : ((i : ZMod s) = 0) ↔ i = 0 := by simpa only [Nat.cast_zero] using hcast 0 (by omega)
    have ho : ((i : ZMod s) = 1) ↔ i = 1 := by simpa only [Nat.cast_one] using hcast 1 hs
    simp only [hz, ho]
    rw [getElem_congr_coll hp]
    cases i with
    | zero => simp
    | succ i => cases i <;> simp

private theorem indexed_cut {s : ℕ} [NeZero s] (hs : 1 < s) (g : ZMod s → ℕ) (k : ZMod s) :
    cutTransfer (gapCycle (addWhite g (k+1))) (gapCycle (addWhite g k)) := by
  let f : ZMod s → ℕ := fun i => g (i+k)
  obtain ⟨a,b,u,hg⟩ : ∃ a b u, gapList f = a :: b :: u := by
    cases h : gapList f with
    | nil => simp [← length_gapList f,h] at hs
    | cons a p =>
      cases p with
      | nil =>
        have hh := congrArg List.length h
        simp at hh
        omega
      | cons b u => exact ⟨_,_,_,rfl⟩
  obtain ⟨h0,h1⟩ := gapList_addWhite_first f a b u hg
  have rot (j : ZMod s) :
      gapCycle (addWhite g j) = gapCycle (addWhite f (j-k)) := by
    rw [gapCycle_shift _ k, addWhite_shift]
  refine ⟨a,b,u,?_,?_⟩
  · rw [rot, show k + 1 - k = 1 by simp]
    exact congrArg (fun l => Cycle.ofList (gapWord l)) h1
  · rw [rot, sub_self]
    exact congrArg (fun l => Cycle.ofList (gapWord l)) h0

theorem gap_project {s t : ℕ} [NeZero s] (g : ZMod s → ℕ) (k : ZMod s)
    (h₀ : ∑ j, addWhite g k j = t) (h₁ : ∑ j, addWhite g (k+1) j = t) :
    (necklaceSwapGraph s t).edist (gapNecklace _ h₀) (gapNecklace _ h₁) ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases heq : gapNecklace _ h₀ = gapNecklace _ h₁
  · exact Or.inr heq
  left
  apply (necklace_adj_iff_cutTransfer _ _).mpr
  refine ⟨heq,Or.inr ?_⟩
  by_cases hs : 1 < s
  · exact indexed_cut hs g k
  · have hs' : s = 1 := by have := NeZero.pos s; omega
    subst s
    exact (heq (Subtype.ext (congrArg (fun j => gapCycle (addWhite g j))
      (Subsingleton.elim k (k+1))))).elim

private theorem coordinates_of_cutTransfer {s : ℕ} [NeZero s] {x y : Cycle Bool}
    (h : cutTransfer x y) (hx : x.toMultiset.count true = s) :
    ∃ f : ZMod s → ℕ, x = gapCycle (addWhite f 1) ∧ y = gapCycle (addWhite f 0) := by
  obtain ⟨a, b, u, rfl, rfl⟩ := h
  have hlen : (a :: b :: u).length = s := by
    simpa only [Cycle.coe_toMultiset, Multiset.coe_count, count_true_gapWord,
      List.length_cons] using hx
  obtain ⟨f, hf⟩ := exists_gapList (a :: b :: u) hlen
  obtain ⟨h0, h1⟩ := gapList_addWhite_first f a b u hf
  exact ⟨f, congrArg (fun l => Cycle.ofList (gapWord l)) h1.symm,
    congrArg (fun l => Cycle.ofList (gapWord l)) h0.symm⟩

/-- Lift a necklace edge at a prescribed indexing of the source gaps. -/
theorem gap_lift {s t : ℕ} [NeZero s] (g : ZMod s → ℕ) (ht : ∑ i, g i = t)
    (y : FixedContentNecklace s t) (h : (necklaceSwapGraph s t).Adj (gapNecklace g ht) y) :
    ∃ (f : ZMod s → ℕ) (k l : ZMod s), (k = l + 1 ∨ l = k + 1) ∧
      g = addWhite f k ∧ y.val = Cycle.ofList (gapWord (gapList (addWhite f l))) := by
  have he : ∃ (f : ZMod s → ℕ) (k l : ZMod s), (k = l + 1 ∨ l = k + 1) ∧
      gapCycle g = gapCycle (addWhite f k) ∧ y.val = gapCycle (addWhite f l) := by
    rcases ((necklace_adj_iff_cutTransfer _ _).mp h).2 with hcut | hcut
    · obtain ⟨f, hx, hy⟩ := coordinates_of_cutTransfer hcut (gapNecklace g ht).property.1
      exact ⟨f, 1, 0, Or.inl (zero_add 1).symm, hx, hy⟩
    · obtain ⟨f, hy, hx⟩ := coordinates_of_cutTransfer hcut y.property.1
      exact ⟨f, 0, 1, Or.inr (zero_add 1).symm, hx, hy⟩
  obtain ⟨f, k, l, hkl, hx, hy⟩ := he
  obtain ⟨r, hr⟩ := (gapCycle_eq_iff _ _).mp hx.symm
  refine ⟨fun i => f (i + r), k - r, l - r, ?_, (funext hr).trans (addWhite_shift _ _ _), ?_⟩
  · rcases hkl with hkl | hkl
    · left; rw [hkl]; abel
    · right; rw [hkl]; abel
  · exact hy.trans ((gapCycle_shift _ r).trans (congrArg gapCycle (addWhite_shift f l r)))

end DiameterOfTheTwoColorNecklaceSwapGraph
