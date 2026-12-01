/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.List.Cycle

/-!
# Palomar Challenge: Diameter of the two-color necklace swap graph

In clockwise order, `true` is black and `false` is white. Mathlib's `Cycle`
identifies lists under cyclic rotation. Extended graph distance counts swaps
and assigns infinity to unreachable pairs.

Generated and checked by AI systems.
-/

set_option autoImplicit false

@[expose] public section

namespace DiameterOfTheTwoColorNecklaceSwapGraph

/-- Cyclic binary words with prescribed black and white bead counts. -/
def FixedContentNecklace (s t : ℕ) :=
  {c : Cycle Bool // c.toMultiset.count true = s ∧ c.toMultiset.count false = t}

/-- A rotation brings any neighboring unlike beads to the first two positions.
`fromRel` allows either direction of exchange and removes loops. -/
def necklaceSwapGraph (s t : ℕ) : SimpleGraph (FixedContentNecklace s t) :=
  SimpleGraph.fromRel fun x y =>
    ∃ tail : List Bool, x.val = Cycle.ofList (true :: false :: tail) ∧
      y.val = Cycle.ofList (false :: true :: tail)

/-- All black beads in one run, followed by all white beads in one run. -/
def twoRunCycle (s t : ℕ) : Cycle Bool :=
  Cycle.ofList (List.replicate s true ++ List.replicate t false)

/-- The cyclic word admits a representative consisting of two identical halves. -/
def hasRepeatedHalf (c : Cycle Bool) : Prop :=
  ∃ w : List Bool, c = Cycle.ofList (w ++ w)

/-- Exact diameter for all positive color counts. The four natural-number
quotients implement the two inner and two outer floors in the formula. -/
theorem necklace_swap_diameter (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (necklaceSwapGraph s t).ediam =
      ((min (t * (s ^ 2 / 4) / s) (s * (t ^ 2 / 4) / t) : ℕ) : ℕ∞) := sorry

/-- The two-run necklace is an endpoint of a pair attaining the diameter. -/
theorem two_run_attains_diameter (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ x y : FixedContentNecklace s t,
      x.val = twoRunCycle s t ∧
      (necklaceSwapGraph s t).edist x y = (necklaceSwapGraph s t).ediam := sorry

/-- For positive even counts this describes every ordered diametral pair in
both orientations, including the converse for every repeated-half partner. -/
theorem even_diametral_pairs (s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    (es : Even s) (et : Even t) (x y : FixedContentNecklace s t) :
    (necklaceSwapGraph s t).edist x y = (necklaceSwapGraph s t).ediam ↔
      (x.val = twoRunCycle s t ∧ hasRepeatedHalf y.val) ∨
      (y.val = twoRunCycle s t ∧ hasRepeatedHalf x.val) := sorry

end DiameterOfTheTwoColorNecklaceSwapGraph
