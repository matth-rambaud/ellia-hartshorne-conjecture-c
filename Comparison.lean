module

public import GlobalChart
public import SchemeComparison
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Theorem 1 and Proposition 3 for any locally Noetherian Hilbert scheme at the given point. -/

@[expose] public section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace HartshorneC

/-- A flat family of embedded subschemes with the specified fibre.
No classification property is needed for the non-lifting obstruction. -/
structure PointedFamily {k : Type} [Field k] {C : Scheme}
    (i : C ⟶ P3 (.of k)) (X : Scheme) where
  point : Spec (.of k) ⟶ X
  total : Scheme
  inclusion : total ⟶ schemeP3 X
  closed : IsClosedImmersion inclusion
  flat : Flat (inclusion ≫ schemeStructure X)
  fibre : C ⟶ total
  cartesian : IsPullback fibre i inclusion (schemeAmbientMapFromSpec point)

theorem PointedFamily.universal {k : Type} [Field k] {C X : Scheme}
    {i : C ⟶ P3 (.of k)} (H : PointedFamily i X)
    {A : Type} [CommRing A] (g : Spec (.of A) ⟶ X) (a : A →+* k)
    (ha : Spec.map (CommRingCat.ofHom a) ≫ g = H.point) :
    HasFlatEmbeddedLift i (CommRingCat.ofHom a) := by
  have := H.closed
  have := H.flat
  apply exists_flat_embedded_baseChange H.inclusion (schemeAmbientMapFromSpec g)
    (schemeStructure X) (structureMap (.of A)) g (schemeAmbientMapFromSpec_cartesian g)
    (ambientMap (CommRingCat.ofHom a)) i H.fibre
  rw [← schemeAmbientMapFromSpec_comp, ha]
  exact H.cartesian

/-- The universal family together with the classification property at the
given point. Only existence of the classifying map is used. -/
structure HilbertSchemeAt {k : Type} [Field k] {C : Scheme}
    (i : C ⟶ P3 (.of k)) (X : Scheme) extends PointedFamily i X where
  classify : ∀ {K : Type} [Field K] (f : k →+* K)
    {R : Type} [CommRing R] [IsLocalRing R] (red : R →+* K), Function.Surjective red →
    ∀ {Y : Scheme} (j : Y ⟶ P3 (.of R)) (u : _ ⟶ Y),
    IsClosedImmersion j → Flat (j ≫ structureMap (.of R)) → FinitePresentation j →
    IsPullback u (extended i (CommRingCat.ofHom f)) j (ambientMap (CommRingCat.ofHom red)) →
    ∃ g : Spec (.of R) ⟶ X,
      Spec.map (CommRingCat.ofHom red) ≫ g = Spec.map (CommRingCat.ofHom f) ≫ point

/-- The underlying point of the given Hilbert scheme point. -/
noncomputable def PointedFamily.x {k : Type} [Field k] {C X : Scheme} {i : C ⟶ P3 (.of k)}
    (H : PointedFamily i X) : X :=
  H.point (closedPoint k)

/-- A locally Noetherian Hilbert scheme supplies the required affine chart.
A classifying map from the spectrum of a local ring lies in any open
neighbourhood of the image of its closed point. -/
theorem HilbertSchemeAt.exists_chart {k : Type} [Field k] {C X : Scheme}
    {i : C ⟶ P3 (.of k)} [IsLocallyNoetherian X] (H : HilbertSchemeAt i X) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (H' : HilbertChart i A)
      (j : Spec (.of A) ⟶ X), IsOpenImmersion j ∧ j H'.x = H.x := by
  let cover := X.affineOpenCover
  let n := cover.idx H.x
  let A := cover.X n
  let j : Spec (.of A) ⟶ X := cover.f n
  have : IsOpenImmersion j := cover.map_prop n
  have : IsNoetherianRing A :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion j)
  have hx : H.x ∈ Set.range j := cover.covers H.x
  have hrange : Set.range H.point ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (closedPoint k)]
    exact hx
  let a := (Spec.preimage (IsOpenImmersion.lift j H.point hrange)).hom
  have ha : Spec.map (CommRingCat.ofHom a) ≫ j = H.point := by simp [a]
  let H' : HilbertChart i A := {
    point := a
    family := H.universal j a ha
    classify := by
      intro K _ f R _ _ red hred Y v u hv hf hfp hu
      obtain ⟨g, hg⟩ := H.classify f red hred v u hv hf hfp hu
      have : IsLocalHom (CommRingCat.ofHom red).hom := IsLocalHom.of_surjective red hred
      have hclosed : g (closedPoint R) = H.x := by
        have h := congrArg (fun m : Spec (.of K) ⟶ X => m (closedPoint K)) hg
        change g (Spec.map (CommRingCat.ofHom red) (closedPoint K)) =
          H.point (Spec.map (CommRingCat.ofHom f) (closedPoint K)) at h
        rwa [Spec_closedPoint, Subsingleton.elim
          (Spec.map (CommRingCat.ofHom f) (closedPoint K)) (closedPoint k)] at h
      have hgrange : Set.range g ⊆ Set.range j := by
        rintro _ ⟨z, rfl⟩
        exact ((specializes_closedPoint z).map g.continuous).mem_open
          j.isOpenEmbedding.isOpen_range (hclosed ▸ hx)
      let b := (Spec.preimage (IsOpenImmersion.lift j g hgrange)).hom
      have hb : Spec.map (CommRingCat.ofHom b) ≫ j = g := by simp [b]
      refine ⟨b, ?_⟩
      have heq : Spec.map (CommRingCat.ofHom red) ≫ Spec.map (CommRingCat.ofHom b) =
          Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom a) := by
        apply (cancel_mono j).mp
        simpa only [Category.assoc, hb, ha] using hg
      rw [← Spec.map_comp, ← Spec.map_comp] at heq
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective heq)
  }
  refine ⟨A, inferInstance, inferInstance, H', j, inferInstance, ?_⟩
  have h := congrArg (fun m : Spec (.of k) ⟶ X => m (⊥ : PrimeSpectrum k)) ha
  change j (Spec.map (CommRingCat.ofHom a) (⊥ : PrimeSpectrum k)) =
    H.point (⊥ : PrimeSpectrum k) at h
  exact h.trans (congrArg H.point (Subsingleton.elim _ _))

/-- Proposition 3. Each condition is equivalent to the local-domain test.
The Hilbert scheme enters through the universal family and the classifying
property on one Noetherian affine neighbourhood of the specified point. -/
theorem comparison_chart {k : Type} [Field k] {p : ℕ} [CharP k p] (hp : p ≠ 0)
    {C : Scheme} {i : C ⟶ P3 (.of k)}
    {A : Type} [CommRing A] [IsNoetherianRing A] (H : HilbertChart i A)
    {X : Scheme} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] :
    (HasSchemeEmbeddedLift i ↔ HasLocalLift i) ∧
    ((∃ (K : Type) (_ : Field K) (f : k →+* K),
      HasSchemeEmbeddedLift (extended i (CommRingCat.ofHom f))) ↔ HasLocalLift i) ∧
    (HasLocalLift i ↔ HasNoetherianLocalLift i) ∧
    (HasLocalLift i ↔ HasDVRLift i) ∧
    (HasLocalLift i ↔ j H.x ∈ closure (characteristicZeroPoints X)) := by
  have h4 : HasLocalLift i → HasNoetherianLocalLift i :=
    fun h => H.noetherian_of_mem_closure (H.mem_closure h)
  refine ⟨?_, ?_, ⟨h4, HasNoetherianLocalLift.hasLocalLift⟩,
    HasLocalLift.iff_hasDVRLift hp, H.global_criterion j⟩
  · exact ⟨fun h => HasExactLocalLift.hasLocalLift h.toLocal,
      fun h => HasLocalEmbeddedLift.toScheme (h4 h).hasExactLocalLift⟩
  · constructor
    · rintro ⟨K, _, f, h⟩
      obtain ⟨R, _, _, _, _, r, hr, hR⟩ := h.toLocal
      exact ⟨K, inferInstance, f, R, inferInstance, inferInstance, inferInstance,
        inferInstance, r, hr, hR⟩
    · rintro ⟨K, _, f, R, _, _, _, _, r, hr, hR⟩
      exact ⟨K, inferInstance, f, HasLocalEmbeddedLift.toScheme
        ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, r, hr, hR⟩⟩

/-- A characteristic-zero specialization in any locally Noetherian base
of a flat family gives a lift with the exact residue field. -/
theorem PointedFamily.lift_of_mem_closure {k : Type} [Field k] {C X : Scheme}
    {i : C ⟶ P3 (.of k)} [IsLocallyNoetherian X] (H : PointedFamily i X)
    (hx : H.x ∈ closure (characteristicZeroPoints X)) : HasNoetherianLocalLift i := by
  let cover := X.affineOpenCover
  let n := cover.idx H.x
  let A := cover.X n
  let j : Spec (.of A) ⟶ X := cover.f n
  have : IsOpenImmersion j := cover.map_prop n
  have : IsNoetherianRing A :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion j)
  have hxj : H.x ∈ Set.range j := cover.covers H.x
  have hrange : Set.range H.point ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (closedPoint k)]
    exact hxj
  let a := (Spec.preimage (IsOpenImmersion.lift j H.point hrange)).hom
  have ha : Spec.map (CommRingCat.ofHom a) ≫ j = H.point := by simp [a]
  let x : PrimeSpectrum A := ⟨RingHom.ker a, RingHom.ker_isPrime _⟩
  have he : j x = H.x := by
    have h := congrArg (fun m : Spec (.of k) ⟶ X => m (⊥ : PrimeSpectrum k)) ha
    change j (Spec.map (CommRingCat.ofHom a) (⊥ : PrimeSpectrum k)) =
      H.point (⊥ : PrimeSpectrum k) at h
    exact h.trans (congrArg H.point (Subsingleton.elim _ _))

  have hm : x ∈ closure (rationalFibre A) := by
    rw [← rationalFibre_eq_preimage j]
    apply j.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage
    exact show j x ∈ closure (characteristicZeroPoints X) from he.symm ▸ hx
  obtain ⟨I, hi, hz, hle⟩ := (mem_closure_rationalFibre _).mp hm
  let b := Ideal.Quotient.lift I a (fun _ h => hle h)
  apply HasNoetherianLocalLift.of_model (a := b)
  exact (H.universal j a ha).restrict (CommRingCat.ofHom (Ideal.Quotient.mk I))
    (CommRingCat.ofHom b) (by rw [← CommRingCat.ofHom_comp]; rfl)

/-- Proposition 3 for a locally Noetherian Hilbert scheme. -/
theorem comparison {k : Type} [Field k] {p : ℕ} [CharP k p] (hp : p ≠ 0)
    {C : Scheme} {i : C ⟶ P3 (.of k)} {X : Scheme} [IsLocallyNoetherian X]
    (H : HilbertSchemeAt i X) :
    (HasSchemeEmbeddedLift i ↔ HasLocalLift i) ∧
    ((∃ (K : Type) (_ : Field K) (f : k →+* K),
      HasSchemeEmbeddedLift (extended i (CommRingCat.ofHom f))) ↔ HasLocalLift i) ∧
    (HasLocalLift i ↔ HasNoetherianLocalLift i) ∧
    (HasLocalLift i ↔ HasDVRLift i) ∧
    (HasLocalLift i ↔ H.x ∈ closure (characteristicZeroPoints X)) := by
  obtain ⟨A, _, _, H', j, _, hj⟩ := H.exists_chart
  rw [← hj]
  exact comparison_chart hp H' j

/-- Theorem 1 for any locally Noetherian Hilbert scheme. The same curve obstructs
lifts over all extensions of its field of definition. -/
theorem prime_field_hilbert_obstruction (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      (∀ (K : Type) [Field K] (f : ZMod p →+* K),
        ¬ HasSchemeEmbeddedLift (extended i (CommRingCat.ofHom f))) ∧
      ∀ {X : Scheme} [IsLocallyNoetherian X] (H : PointedFamily i X),
        H.x ∉ closure (characteristicZeroPoints X) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, i, hC, hi, hs, hg, hno⟩ := prime_field_no_scheme_lift p hp
  refine ⟨C, i, hC, hi, hs, hg, hno, ?_⟩
  intro X _ H hx
  have hl := HasLocalEmbeddedLift.toScheme (H.lift_of_mem_closure hx).hasExactLocalLift
  exact hno (ZMod p) (RingHom.id _) hl.extendIdentity

end HartshorneC

#print axioms HartshorneC.comparison
#print axioms HartshorneC.prime_field_hilbert_obstruction
