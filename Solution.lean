module

public import ElliaHartshorneC

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HartshorneC

attribute [-instance] CategoryTheory.catToReflQuiver

/-- A single prime-field curve for each prime, with no restriction on
the local domain beyond characteristic zero. -/
theorem prime_field_no_local_lift (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ (K : Type) [Field K] (f : ZMod p →+* K)
        (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
        (red : R →+* K), Function.Surjective red →
        ¬ HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom red) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨C,i,hC,hi,hs,hg,_,h⟩ := Full.exists_prime_counterexample p
  exact ⟨C,i,hC,hi,hs,hg,PrimeLocalLiftPilot.noLocalLift hp h⟩

end HartshorneC
end

#print axioms HartshorneC.prime_field_no_local_lift
