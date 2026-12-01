/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DiameterOfTheTwoColorNecklaceSwapGraph

set_option autoImplicit false

/-!
# DiameterOfTheTwoColorNecklaceSwapGraph Verification Entrypoint

Prints the exact axiom footprint of every compared main theorem and every
sanity/non-vacuity witness. All must depend solely on
`{propext, Classical.choice, Quot.sound}` (`allow_native_decide: false`).
Generated and checked by AI systems.
-/

#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.necklace_swap_diameter
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.two_run_attains_diameter
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.even_diametral_pairs

/-! Non-vacuity witnesses and definition sanity tests (`Sanity.lean`). -/

#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.necklace_swap_diameter_nonvacuous
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.two_run_attains_diameter_nonvacuous
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.even_diametral_pairs_nonvacuous
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.two_run_has_prescribed_content
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.wrong_content_excluded
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.two_run_differs_from_alternating
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.alternating_has_repeated_half
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.two_run_lacks_repeated_half
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.reflection_can_change_a_necklace
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.swap_between_distinct_necklaces
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.swap_has_no_self_edge
#print axioms DiameterOfTheTwoColorNecklaceSwapGraph.block_cannot_alternate_in_one_swap
