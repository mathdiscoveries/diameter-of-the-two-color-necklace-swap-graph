/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.List.Cycle

/-!
# Diameter of the two-color necklace swap graph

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

end DiameterOfTheTwoColorNecklaceSwapGraph
