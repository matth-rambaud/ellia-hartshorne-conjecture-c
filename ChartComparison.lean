module

public import Horizontal
public import LocalComparison

@[expose] public section

open AlgebraicGeometry CategoryTheory PrimeSpectrum
namespace HartshorneC

variable {A : Type} [CommRing A] [IsNoetherianRing A]
    {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}

/-- The classifying map of a local lift carries the generic point to
characteristic zero and the closed point to the given Hilbert point. -/
theorem HilbertChart.mem_closure (H : HilbertChart i A) (h : HasLocalLift i) :
    H.x ∈ closure (rationalFibre A) := by
  obtain ⟨K, _, f, R, _, _, _, _, red, hr, X, j, u, hj, hf, hu⟩ := h
  have hfp : FinitePresentation j :=
    ⟨(PrimeLocalLiftPilot.locallyOfFinitePresentation_of_flat j).2,
      inferInstance, inferInstance⟩
  obtain ⟨b, hb⟩ := H.classify f red hr j u hj hf hfp hu
  apply (mem_closure_rationalFibre _).mpr
  refine ⟨RingHom.ker b, RingHom.ker_isPrime _, (Ideal.Quotient.lift (RingHom.ker b)
    b (fun _ hx => hx)).charZero, ?_⟩
  intro a ha
  change b a = 0 at ha
  change H.point a = 0
  apply f.injective
  change (f.comp H.point) a = f 0
  rw [← hb, RingHom.comp_apply, ha, map_zero, map_zero]

/-- Pull the universal family back to the horizontal component. The
Noetherian residue factorization restores the specified field exactly. -/
theorem HilbertChart.noetherian_of_mem_closure (H : HilbertChart i A)
    (h : H.x ∈ closure (rationalFibre A)) : HasNoetherianLocalLift i := by
  obtain ⟨I, hi, hz, hle⟩ := (mem_closure_rationalFibre _).mp h
  let a := Ideal.Quotient.lift I H.point (fun _ hx => hle hx)
  apply HasNoetherianLocalLift.of_model (a := a)
  exact H.family.restrict (CommRingCat.ofHom (Ideal.Quotient.mk I))
    (CommRingCat.ofHom a) (by rw [← CommRingCat.ofHom_comp]; rfl)

theorem HilbertChart.criterion (H : HilbertChart i A) :
    HasLocalLift i ↔ H.x ∈ closure (rationalFibre A) :=
  ⟨H.mem_closure, fun h => (H.noetherian_of_mem_closure h).hasLocalLift⟩

end HartshorneC
