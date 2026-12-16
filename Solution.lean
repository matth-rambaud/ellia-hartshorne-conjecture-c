module

public import ElliaHartshorneC

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

-- Use the same Quiver instance as in the Mathlib-only challenge.
attribute [-instance] CategoryTheory.catToReflQuiver

/-- Ellia and Hartshorne's Conjecture C in the arbitrary-ramification formulation.
The curve is a nonempty smooth geometrically integral closed subscheme of P³.
Both lifting obstructions hold for this single embedding. -/
theorem ellia_hartshorne_conjecture_c (p : ℕ) (hp : p.Prime) :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ IsAlgClosed k ∧
      ∃ (C : Scheme) (i : C ⟶ P3 (.of k)),
        Nonempty C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of k)) ∧
        GeometricallyIntegral (i ≫ structureMap (.of k)) ∧
        NoCharZeroLift i ∧ NoLocalLift i := by
  obtain ⟨k, hk, hchar, halg, C, i, hC, hi, hs, hg, hno⟩ :=
    geometric_counterexample p hp
  refine ⟨k, hk, hchar, halg, C, i, hC, hi, hs, hg, hno, ?_⟩
  intro K _ f R _ _ _ _ _ red hred
  exact hno.no_noetherian_lift hp f red hred

#print axioms ellia_hartshorne_conjecture_c

end HartshorneC
