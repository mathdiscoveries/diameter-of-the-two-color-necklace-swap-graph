/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph.Definitions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-! Clockwise gap encodings of a binary cycle. -/

@[expose] public section
namespace DiameterOfTheTwoColorNecklaceSwapGraph

def gapWord (g : List ℕ) : List Bool :=
  g.flatMap fun k => true :: List.replicate k false

@[simp] theorem gapWord_nil : gapWord [] = [] := rfl

@[simp] theorem gapWord_cons (a : ℕ) (g : List ℕ) :
    gapWord (a :: g) = true :: (List.replicate a false ++ gapWord g) := rfl

@[simp] theorem gapWord_append (g h : List ℕ) :
    gapWord (g ++ h) = gapWord g ++ gapWord h := by simp [gapWord]

@[simp] theorem count_true_gapWord (g : List ℕ) : (gapWord g).count true = g.length := by
  induction g with
  | nil => rfl
  | cons a g ih => simp [List.count_replicate, ih]

@[simp] theorem count_false_gapWord (g : List ℕ) : (gapWord g).count false = g.sum := by
  induction g with
  | nil => rfl
  | cons a g ih => simp [ih]

/-- Separate the initial white run from the gaps following all black beads. -/
def decodeGaps : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | false :: w => ((decodeGaps w).1 + 1, (decodeGaps w).2)
  | true :: w => (0, (decodeGaps w).1 :: (decodeGaps w).2)

theorem decodeGaps_rebuild (w : List Bool) :
    List.replicate (decodeGaps w).1 false ++ gapWord (decodeGaps w).2 = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simpa [decodeGaps, List.replicate_succ] using congrArg (false :: ·) ih
    · simpa [decodeGaps] using congrArg (true :: ·) ih

@[simp] theorem decodeGaps_replicate_append (a : ℕ) (w : List Bool) :
    decodeGaps (List.replicate a false ++ w) = ((decodeGaps w).1 + a, (decodeGaps w).2) := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, decodeGaps, ih, Nat.add_assoc]

@[simp] theorem decodeGaps_gapWord (g : List ℕ) : decodeGaps (gapWord g) = (0,g) := by
  induction g with
  | nil => rfl
  | cons a g ih => simp [decodeGaps, ih]

theorem gapWord_injective : Function.Injective gapWord := by
  intro g h hh
  simpa using congrArg (fun l => (decodeGaps l).2) hh

theorem exists_gapWord_cons (w : List Bool) : ∃ g, gapWord g = true :: w :=
  ⟨(decodeGaps w).1 :: (decodeGaps w).2, by simpa using congrArg (true :: ·) (decodeGaps_rebuild w)⟩

private theorem exists_gapWord_prefix (a b : List Bool) (g : List ℕ)
    (hab : a ++ b = gapWord g) : ∃ p, gapWord p = a := by
  cases a with
  | nil => exact ⟨[],rfl⟩
  | cons c a =>
    cases g with
    | nil => simp at hab
    | cons k g =>
      cases c with
      | false => simp at hab
      | true => exact exists_gapWord_cons a

private theorem split_rotation {α : Type*} {g h : List α} (hr : g.IsRotated h) :
    ∃ a b, g = a ++ b ∧ h = b ++ a := by
  obtain ⟨n, hn, hr⟩ := List.isRotated_iff_mod.mp hr
  exact ⟨g.take n, g.drop n, (List.take_append_drop n g).symm,
    hr.symm.trans (List.rotate_eq_drop_append_take hn)⟩

theorem gapWord_rotated_iff (g h : List ℕ) :
    (gapWord g).IsRotated (gapWord h) ↔ g.IsRotated h := by
  constructor
  · intro hr
    obtain ⟨a,b,ha,hb⟩ := split_rotation hr
    obtain ⟨p,rfl⟩ := exists_gapWord_prefix a b g ha.symm
    obtain ⟨q,rfl⟩ := exists_gapWord_prefix b (gapWord p) h hb.symm
    rw [← gapWord_append] at ha hb
    rw [gapWord_injective ha, gapWord_injective hb]
    exact List.isRotated_append
  · intro hr
    obtain ⟨a,b,rfl,rfl⟩ := split_rotation hr
    simpa using (List.isRotated_append (l := gapWord a) (l' := gapWord b))

def gapList {s : ℕ} [NeZero s] (g : ZMod s → ℕ) : List ℕ :=
  List.ofFn fun i : Fin s => g (i.val : ZMod s)

@[simp] theorem length_gapList {s : ℕ} [NeZero s] (g : ZMod s → ℕ) :
    (gapList g).length = s := List.length_ofFn

@[simp] theorem sum_gapList {s : ℕ} [NeZero s] (g : ZMod s → ℕ) :
    (gapList g).sum = ∑ i, g i := by
  rw [gapList, List.sum_ofFn]
  have h (i : Fin s) : (i.val : ZMod s) = ZMod.finEquiv s i := by
    cases s with
    | zero => exact Fin.elim0 i
    | succ s => apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  simp_rw [h]
  exact (ZMod.finEquiv s).toEquiv.sum_comp g

def gapNecklace {s t : ℕ} [NeZero s] (g : ZMod s → ℕ) (ht : ∑ i, g i = t) :
    FixedContentNecklace s t :=
  ⟨Cycle.ofList (gapWord (gapList g)), by
    simp [ht]⟩

theorem exists_gapList {s : ℕ} [NeZero s] (p : List ℕ) (hp : p.length = s) :
    ∃ g : ZMod s → ℕ, gapList g = p := by
  subst s
  refine ⟨fun i => p[i.val]'(ZMod.val_lt i), ?_⟩
  unfold gapList
  convert List.ofFn_getElem (xs := p) using 1
  congr 1
  funext i
  simp [ZMod.val_natCast_of_lt i.isLt]

theorem gapList_injective {s : ℕ} [NeZero s] : Function.Injective (@gapList s _) := by
  intro g h he
  have he' := List.ofFn_injective he
  funext i
  simpa only [ZMod.natCast_zmod_val] using congrFun he' ⟨i.val, i.val_lt⟩

theorem gapList_rotate {s : ℕ} [NeZero s] (g : ZMod s → ℕ) (n : ℕ) :
    (gapList g).rotate n = gapList (fun i : ZMod s => g (i + (n : ZMod s))) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_rotate]
    simp [gapList, ZMod.natCast_mod]

theorem gapList_rotated_iff {s : ℕ} [NeZero s] (g h : ZMod s → ℕ) :
    (gapList g).IsRotated (gapList h) ↔ ∃ r : ZMod s, ∀ i, h i = g (i + r) := by
  constructor
  · rintro ⟨n,hn⟩
    rw [gapList_rotate] at hn
    exact ⟨n, fun i => (congrFun (gapList_injective hn) i).symm⟩
  · rintro ⟨r,hr⟩
    refine ⟨r.val, ?_⟩
    rw [gapList_rotate, ZMod.natCast_zmod_val]
    exact congrArg gapList (funext fun i => (hr i).symm)

theorem gapNecklace_eq_iff {s t : ℕ} [NeZero s] (g h : ZMod s → ℕ)
    (hg : ∑ i, g i = t) (hh : ∑ i, h i = t) :
    gapNecklace g hg = gapNecklace h hh ↔ ∃ r : ZMod s, ∀ i, h i = g (i + r) := by
  refine Iff.trans (b := (gapWord (gapList g) : Cycle Bool) = (gapWord (gapList h) : Cycle Bool)) ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ ?_
  rw [Cycle.coe_eq_coe, gapWord_rotated_iff, gapList_rotated_iff]

theorem exists_gapNecklace {s t : ℕ} [NeZero s] (x : FixedContentNecklace s t) :
    ∃ (g : ZMod s → ℕ) (hg : ∑ i, g i = t), gapNecklace g hg = x := by
  obtain ⟨c, hc, ht⟩ := x
  obtain ⟨w, rfl⟩ := Quotient.exists_rep c
  change (w : Cycle Bool).toMultiset.count true = s at hc
  have hw : w.count true = s := by simpa using hc
  obtain ⟨a,b,ha⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0 < w.count true by
    rw [hw]; exact NeZero.pos s))
  obtain ⟨p,hp⟩ := exists_gapWord_cons (b ++ a)
  have he : (gapWord p : Cycle Bool) = (w : Cycle Bool) := by
    rw [hp, ha, Cycle.coe_eq_coe]
    exact (List.isRotated_append (l := a) (l' := true :: b)).symm
  have hpLen := congrArg (fun c : Cycle Bool => c.toMultiset.count true) he
  have hpSum := congrArg (fun c : Cycle Bool => c.toMultiset.count false) he
  have pl : p.length = s := by simpa [← hc] using hpLen
  obtain ⟨g,hg⟩ := exists_gapList p pl
  have gm : ∑ i, g i = t := by
    rw [← sum_gapList, hg]
    simpa [← ht] using hpSum
  refine ⟨g,gm,Subtype.ext ?_⟩
  change (gapWord (gapList g) : Cycle Bool) = (w : Cycle Bool)
  rwa [hg]

end DiameterOfTheTwoColorNecklaceSwapGraph
