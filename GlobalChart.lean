module

public import ChartComparison
public import Mathlib.AlgebraicGeometry.ResidueField

@[expose] public section

open AlgebraicGeometry CategoryTheory PrimeSpectrum
namespace HartshorneC

/-- The subset lying over the generic point of Spec ℤ. -/
def characteristicZeroPoints (X : Scheme) : Set X :=
  {x | CharZero (X.residueField x)}

variable {A : Type} [CommRing A] {X : Scheme}

theorem rationalFibre_eq_preimage (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] :
    j ⁻¹' characteristicZeroPoints X = rationalFibre A := by
  ext x
  change PrimeSpectrum A at x
  have : x.asIdeal.IsPrime := x.isPrime
  let e := Scheme.Spec.residueFieldIso (.of A) x
  let f := j.residueFieldMap x
  change CharZero (X.residueField (j x)) ↔ CharZero (A ⧸ x.asIdeal)
  constructor
  · intro h
    let g := (f ≫ e.hom).hom
    have : CharZero x.asIdeal.ResidueField := charZero_of_injective_ringHom g.injective
    exact (algebraMap (A ⧸ x.asIdeal) x.asIdeal.ResidueField).charZero
  · intro h
    have : CharZero x.asIdeal.ResidueField := charZero_of_injective_ringHom
      (IsFractionRing.injective (A ⧸ x.asIdeal) x.asIdeal.ResidueField)
    exact (f ≫ e.hom).hom.charZero

variable [IsNoetherianRing A] {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}

theorem HilbertChart.global_criterion (H : HilbertChart i A)
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] :
    HasLocalLift i ↔ j H.x ∈ closure (characteristicZeroPoints X) := by
  rw [H.criterion, ← rationalFibre_eq_preimage j]
  exact ⟨fun h => j.continuous.closure_preimage_subset _ h,
    fun h => j.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage h⟩

end HartshorneC
