module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Ellia and Hartshorne's Conjecture C

For every prime there is a smooth geometrically integral space curve over
the prime field admitting no embedded flat lifting to characteristic zero.
The obstruction persists after every field extension. The local integral
domain may be non-Noetherian and there is no restriction on ramification.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

/-- The homogeneous degree grading of the polynomial ring in four variables. -/
abbrev grading (R : Type) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 4) R

noncomputable instance (R : Type) [CommRing R] : GradedRing (grading R) :=
  MvPolynomial.gradedAlgebra

/-- Projective three-space over the integers as the Proj of that graded ring. -/
noncomputable def universalProjectiveSpace : Scheme := Proj (grading ℤ)

/-- The structural morphism to the spectrum of the integers. -/
noncomputable def universalStructure : universalProjectiveSpace ⟶ Spec (.of ℤ) :=
  Proj.toSpecZero (grading ℤ) ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (grading ℤ)).comp MvPolynomial.C))

/-- The canonical morphism from the spectrum of a ring to Spec ℤ. -/
noncomputable def fromIntegers (R : CommRingCat) : Spec R ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom R))

theorem fromIntegers_naturality {R S : CommRingCat} (f : R ⟶ S) :
    Spec.map f ≫ fromIntegers R = fromIntegers S := by
  rw [fromIntegers, fromIntegers, ← Spec.map_comp]
  congr 1
  ext n
  simp

/-- Projective three-space over `R`, by base change from polynomial Proj over the integers. -/
noncomputable abbrev P3 (R : CommRingCat) : Scheme := pullback universalStructure (fromIntegers R)

/-- The second projection of the base change to Spec R. -/
noncomputable def structureMap (R : CommRingCat) : P3 R ⟶ Spec R :=
  pullback.snd universalStructure (fromIntegers R)

/-- The map of projective spaces induced by a coefficient homomorphism. -/
noncomputable def ambientMap {R S : CommRingCat} (f : R ⟶ S) : P3 S ⟶ P3 R :=
  pullback.lift (pullback.fst universalStructure (fromIntegers S)) (structureMap S ≫ Spec.map f)
    (by rw [Category.assoc, fromIntegers_naturality]; exact pullback.condition)

/-- A flat embedded lift with the specified special fibre, expressed by a Cartesian square. -/
def HasFlatEmbeddedLift {k : CommRingCat} {C : Scheme} (i : C ⟶ P3 k) {R : CommRingCat} (red : R ⟶ k) : Prop :=
  ∃ (X : Scheme) (j : X ⟶ P3 R) (u : C ⟶ X),
    IsClosedImmersion j ∧ Flat (j ≫ structureMap R) ∧ IsPullback u i j (ambientMap red)

/-- Allow arbitrary field extensions on the special fibre. -/
noncomputable abbrev extended {k K : CommRingCat} {C : Scheme}
    (i : C ⟶ P3 k) (f : k ⟶ K) :=
  pullback.snd i (ambientMap f)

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
  sorry

end HartshorneC
