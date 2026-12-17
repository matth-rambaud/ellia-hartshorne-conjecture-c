module

public import Solution

/-! Horizontal components of a Noetherian affine chart over the integers. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory PrimeSpectrum

namespace HartshorneC

variable {A : Type} [CommRing A]

/-- Points over the generic point of Spec ℤ, computed in an affine chart. -/
def rationalFibre (A : Type) [CommRing A] : Set (PrimeSpectrum A) :=
  {x | CharZero (A ⧸ x.asIdeal)}

/-- In a Noetherian chart, the closure of the generic fibre consists exactly
of the specializations of characteristic-zero primes. -/
theorem mem_closure_rationalFibre [IsNoetherianRing A] (x : PrimeSpectrum A) :
    x ∈ closure (rationalFibre A) ↔
      ∃ I : Ideal A, I.IsPrime ∧ CharZero (A ⧸ I) ∧ I ≤ x.asIdeal := by
  constructor
  · intro hx
    let s := {I ∈ minimalPrimes A | CharZero (A ⧸ I)}
    have hf : s.Finite := (minimalPrimes.finite_of_isNoetherianRing A).subset
      (fun _ h => h.1)
    have hc : IsClosed (⋃ I ∈ s, zeroLocus (I : Set A)) :=
      hf.isClosed_biUnion (fun I _ => isClosed_zeroLocus _)
    have hsub : rationalFibre A ⊆ ⋃ I ∈ s, zeroLocus (I : Set A) := by
      intro y hy
      have : CharZero (A ⧸ y.asIdeal) := hy
      obtain ⟨I, hi, hle⟩ := Ideal.exists_minimalPrimes_le (J := y.asIdeal) bot_le
      have hz := (Ideal.Quotient.lift I (Ideal.Quotient.mk y.asIdeal)
        (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (hle h))).charZero
      exact Set.mem_iUnion₂.mpr ⟨I, ⟨hi, hz⟩, (mem_zeroLocus _ _).mpr hle⟩
    obtain ⟨I, hi, hle⟩ := Set.mem_iUnion₂.mp (closure_minimal hsub hc hx)
    exact ⟨I, hi.1.1.1, hi.2, (mem_zeroLocus _ _).mp hle⟩
  · rintro ⟨I, hi, hz, hle⟩
    let y : PrimeSpectrum A := ⟨I, hi⟩
    have hs : y ⤳ x := (le_iff_specializes _ _).mp ((asIdeal_le_asIdeal _ _).mp hle)
    exact closure_mono (Set.singleton_subset_iff.mpr (show y ∈ rationalFibre A from hz))
      (specializes_iff_mem_closure.mp hs)

variable {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}

/-- Data used from an affine neighbourhood of the classifying point.
The universal family specializes to the given embedding. For a local
test scheme with this closed fibre the classifying map lands in the chart.
This property is required in *all* characteristics, for arbitrary local rings. -/
structure HilbertChart (i : C ⟶ P3 (.of k)) (A : Type) [CommRing A] where
  point : A →+* k
  family : HasFlatEmbeddedLift i (CommRingCat.ofHom point)
  classify : ∀ {K : Type} [Field K] (f : k →+* K)
    {R : Type} [CommRing R] [IsLocalRing R] (red : R →+* K), Function.Surjective red →
    ∀ {X : Scheme} (j : X ⟶ P3 (.of R)) (u : _ ⟶ X),
    IsClosedImmersion j → Flat (j ≫ structureMap (.of R)) → FinitePresentation j →
    IsPullback u (extended i (CommRingCat.ofHom f)) j (ambientMap (CommRingCat.ofHom red)) →
    ∃ b : A →+* R, red.comp b = f.comp point

def HilbertChart.x (H : HilbertChart i A) : PrimeSpectrum A :=
  ⟨RingHom.ker H.point, RingHom.ker_isPrime _⟩

end HartshorneC
