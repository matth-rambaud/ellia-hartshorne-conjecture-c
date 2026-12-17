module

public import Solution
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField

/-! Scheme-theoretic embedded lifts and their comparison with local-domain lifts. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace HartshorneC

/-- The canonical morphism to the spectrum of the integers. -/
def schemeFromIntegers (T : Scheme) : T ⟶ Spec (.of ℤ) :=
  T.toSpecΓ ≫ fromIntegers Γ(T, ⊤)

@[reassoc]
theorem schemeFromIntegers_naturality {S T : Scheme} (f : S ⟶ T) :
    f ≫ schemeFromIntegers T = schemeFromIntegers S := by
  unfold schemeFromIntegers
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, fromIntegers_naturality]

@[simp]
theorem schemeFromIntegers_spec (R : CommRingCat) :
    schemeFromIntegers (Spec R) = fromIntegers R := by
  rw [schemeFromIntegers, ← SpecMap_ΓSpecIso_hom, fromIntegers_naturality]

/-- Projective three-space over an arbitrary scheme. -/
abbrev schemeP3 (T : Scheme) : Scheme :=
  pullback universalStructure (schemeFromIntegers T)

/-- The structure morphism of projective three-space over a scheme. -/
def schemeStructure (T : Scheme) : schemeP3 T ⟶ T :=
  pullback.snd universalStructure (schemeFromIntegers T)

/-- The projective-space morphism induced by a change of base scheme. -/
def schemeAmbientMap {S T : Scheme} (f : S ⟶ T) : schemeP3 S ⟶ schemeP3 T :=
  pullback.lift (pullback.fst universalStructure (schemeFromIntegers S)) (schemeStructure S ≫ f)
    (by rw [Category.assoc, schemeFromIntegers_naturality]; exact pullback.condition)

theorem schemeAmbientMap_cartesian {S T : Scheme} (f : S ⟶ T) :
    IsPullback (schemeAmbientMap f) (schemeStructure S) (schemeStructure T) f := by
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback universalStructure (schemeFromIntegers T))
  rw [pullback.lift_fst, schemeFromIntegers_naturality]
  exact IsPullback.of_hasPullback universalStructure (schemeFromIntegers S)

/-- Identify the two models of projective space over an affine base. -/
def specSchemeP3Iso (R : CommRingCat) : P3 R ≅ schemeP3 (Spec R) :=
  pullback.congrHom rfl (schemeFromIntegers_spec R).symm

@[reassoc (attr := simp)]
theorem specSchemeP3Iso_hom_structure (R : CommRingCat) :
    (specSchemeP3Iso R).hom ≫ schemeStructure (Spec R) = structureMap R := by
  simp [specSchemeP3Iso, schemeStructure, structureMap]

@[reassoc (attr := simp)]
theorem specSchemeP3Iso_inv_structure (R : CommRingCat) :
    (specSchemeP3Iso R).inv ≫ structureMap R = schemeStructure (Spec R) := by
  simp [specSchemeP3Iso, schemeStructure, structureMap]

/-- Base change from a ring spectrum, with the original projective model as source. -/
def schemeAmbientMapFromSpec {R : CommRingCat} {T : Scheme} (f : Spec R ⟶ T) :
    P3 R ⟶ schemeP3 T :=
  pullback.lift (pullback.fst universalStructure (fromIntegers R)) (structureMap R ≫ f)
    (by rw [Category.assoc, schemeFromIntegers_naturality, schemeFromIntegers_spec]
        exact pullback.condition)

theorem schemeAmbientMapFromSpec_cartesian {R : CommRingCat} {T : Scheme} (f : Spec R ⟶ T) :
    IsPullback (schemeAmbientMapFromSpec f) (structureMap R) (schemeStructure T) f := by
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback universalStructure (schemeFromIntegers T))
  rw [pullback.lift_fst, schemeFromIntegers_naturality, schemeFromIntegers_spec]
  exact IsPullback.of_hasPullback universalStructure (fromIntegers R)

@[reassoc]
theorem schemeAmbientMapFromSpec_comp {R K : CommRingCat} {T : Scheme}
    (r : R ⟶ K) (f : Spec R ⟶ T) :
    schemeAmbientMapFromSpec (Spec.map r ≫ f) = ambientMap r ≫ schemeAmbientMapFromSpec f := by
  apply pullback.hom_ext
  · simp [schemeAmbientMapFromSpec, ambientMap_fst]
  · change schemeAmbientMapFromSpec (Spec.map r ≫ f) ≫ schemeStructure T =
      (ambientMap r ≫ schemeAmbientMapFromSpec f) ≫ schemeStructure T
    rw [(schemeAmbientMapFromSpec_cartesian _).w, Category.assoc,
      (schemeAmbientMapFromSpec_cartesian _).w, ← Category.assoc (ambientMap r),
      ambientMap_structure, Category.assoc]

@[reassoc]
theorem schemeAmbientMapFromSpec_specMap {R K : CommRingCat} (r : R ⟶ K) :
    schemeAmbientMapFromSpec (Spec.map r) = ambientMap r ≫ (specSchemeP3Iso R).hom := by
  apply pullback.hom_ext
  · simp [schemeAmbientMapFromSpec, specSchemeP3Iso, ambientMap_fst]
  · change schemeAmbientMapFromSpec (Spec.map r) ≫ schemeStructure (Spec R) =
      (ambientMap r ≫ (specSchemeP3Iso R).hom) ≫ schemeStructure (Spec R)
    rw [(schemeAmbientMapFromSpec_cartesian _).w, Category.assoc,
      specSchemeP3Iso_hom_structure, ambientMap_structure]

/-- The fibre is identified with the prescribed embedding over its exact residue field. -/
def HasSchemeEmbeddedLift {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) : Prop :=
  ∃ (T : Scheme) (_ : IsIntegral T) (_ : CharZero (T.residueField (genericPoint T)))
    (t : T) (e : T.residueField t ≃+* k)
    (X : Scheme) (j : X ⟶ schemeP3 T) (u : C ⟶ X),
    IsClosedImmersion j ∧ Flat (j ≫ schemeStructure T) ∧
      IsPullback u i j (schemeAmbientMapFromSpec
        (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ T.fromSpecResidueField t))

/-- An embedded lift over a local domain with residue field exactly `k`. -/
def HasLocalEmbeddedLift {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (_ : IsLocalRing R)
    (r : R →+* k), Function.Surjective r ∧ HasFlatEmbeddedLift i (CommRingCat.ofHom r)

private theorem charZero_of_target {A B : Type} [CommRing A] [CommRing B] [CharZero B]
    (f : A →+* B) : CharZero A :=
  ⟨fun _ _ h => CharZero.cast_injective (R := B)
    (by simpa only [map_natCast] using congrArg f h)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A lift over any integral scheme restricts to the local ring of the specified point. -/
theorem HasSchemeEmbeddedLift.toLocal {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}
    (h : HasSchemeEmbeddedLift i) : HasLocalEmbeddedLift i := by
  obtain ⟨T, _, _, t, e, X, j, u, hj, hf, hu⟩ := h
  let R := T.presheaf.stalk t
  let r : R ⟶ CommRingCat.of k := T.residue t ≫ CommRingCat.ofHom e.toRingHom
  have hR : CharZero R := charZero_of_target
    ((T.residue (genericPoint T)).hom.comp (algebraMap R T.functionField))
  have hr : Function.Surjective r := e.surjective.comp (T.residue_surjective t)
  let a := schemeAmbientMapFromSpec (T.fromSpecStalk t)
  have hu' : IsPullback u i j (ambientMap r ≫ a) := by
    change IsPullback u i j (ambientMap r ≫ schemeAmbientMapFromSpec (T.fromSpecStalk t))
    rw [← schemeAmbientMapFromSpec_comp]
    simpa only [r, Scheme.fromSpecResidueField, ← Spec.map_comp_assoc] using hu
  exact ⟨R, inferInstance, inferInstance, hR, inferInstance, r.hom, hr,
    exists_flat_embedded_baseChange j a (schemeStructure T) (structureMap R) (T.fromSpecStalk t)
      (schemeAmbientMapFromSpec_cartesian _) (ambientMap r) i u hu'⟩

set_option backward.isDefEq.respectTransparency false in
/-- A lift over a local domain is an embedded lift over its spectrum. -/
theorem HasLocalEmbeddedLift.toScheme {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}
    (h : HasLocalEmbeddedLift i) : HasSchemeEmbeddedLift i := by
  obtain ⟨R, _, _, _, _, r, hr, X, j, u, hj, hf, hu⟩ := h
  let A := CommRingCat.of R
  let T := Spec A
  let φ : Spec (.of k) ⟶ T := Spec.map (CommRingCat.ofHom r)
  let t := φ (closedPoint k)
  let g : T.residueField t ⟶ CommRingCat.of k := T.descResidueField (Scheme.stalkClosedPointTo φ)
  have hg : Spec.map g ≫ T.fromSpecResidueField t = φ :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k T φ
  have hsurj : Function.Surjective g := by
    have heq := hg
    change Spec.map g ≫ (Spec A).fromSpecResidueField t = Spec.map (CommRingCat.ofHom r) at heq
    rw [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq', ← Spec.map_comp_assoc,
      ← Spec.map_comp, Spec.map_inj] at heq
    rw [← show (StructureSheaf.toStalk A t ≫ T.residue t ≫ g).hom = r from congrArg
      CommRingCat.Hom.hom heq] at hr
    intro y
    obtain ⟨x, hx⟩ := hr y
    exact ⟨(StructureSheaf.toStalk A t ≫ T.residue t) x, hx⟩
  let e : T.residueField t ≃+* k := RingEquiv.ofBijective g.hom ⟨g.hom.injective, hsurj⟩
  have hF : CharZero T.functionField := by
    let f : CommRingCat.of R ⟶ T.functionField :=
      StructureSheaf.toStalk R (genericPoint (Spec (.of R)))
    let : Algebra R T.functionField := f.hom.toAlgebra
    let η : PrimeSpectrum R := genericPoint (Spec (.of R))
    have : IsLocalization η.asIdeal.primeCompl T.functionField :=
      StructureSheaf.IsLocalization.to_stalk R η
    exact charZero_of_injective_ringHom (IsLocalization.injective T.functionField
      (M := η.asIdeal.primeCompl) fun x hx =>
        mem_nonZeroDivisors_of_ne_zero fun h => hx (h.symm ▸ η.asIdeal.zero_mem))
  have hη : CharZero (T.residueField (genericPoint T)) := by
    let f : T.functionField →+* T.residueField (genericPoint T) := (T.residue (genericPoint T)).hom
    exact charZero_of_injective_ringHom f.injective
  refine ⟨T, inferInstance, hη, t, e, X, j ≫ (specSchemeP3Iso A).hom, u,
    inferInstance, ?_, ?_⟩
  · change Flat ((j ≫ (specSchemeP3Iso A).hom) ≫ schemeStructure (Spec A))
    simpa only [Category.assoc, specSchemeP3Iso_hom_structure] using hf
  · change IsPullback u i (j ≫ (specSchemeP3Iso A).hom)
      (schemeAmbientMapFromSpec (Spec.map g ≫ T.fromSpecResidueField t))
    rw [hg]
    apply hu.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) (specSchemeP3Iso A).symm
    · simp
    · simp
    · simp
    · change 𝟙 _ ≫ ambientMap (CommRingCat.ofHom r) =
        schemeAmbientMapFromSpec (Spec.map (CommRingCat.ofHom r)) ≫ (specSchemeP3Iso A).inv
      simp [schemeAmbientMapFromSpec_specMap]

/-- Conditions (1) and the exact-residue-field form of (3) are equivalent. -/
theorem schemeEmbeddedLift_iff_local {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) :
    HasSchemeEmbeddedLift i ↔ HasLocalEmbeddedLift i :=
  ⟨HasSchemeEmbeddedLift.toLocal, HasLocalEmbeddedLift.toScheme⟩

/-- Conditions (2) and (3) are equivalent, with the same residue extension. -/
theorem schemeEmbeddedLift_after_extension_iff_local {k : Type} [Field k] {C : Scheme}
    (i : C ⟶ P3 (.of k)) :
    (∃ (K : Type) (_ : Field K) (f : k →+* K),
      HasSchemeEmbeddedLift (extended i (CommRingCat.ofHom f))) ↔
    (∃ (K : Type) (_ : Field K) (f : k →+* K),
      HasLocalEmbeddedLift (extended i (CommRingCat.ofHom f))) := by
  constructor
  · rintro ⟨K, _, f, h⟩
    exact ⟨K, inferInstance, f, h.toLocal⟩
  · rintro ⟨K, _, f, h⟩
    exact ⟨K, inferInstance, f, h.toScheme⟩

private theorem ambientMap_id (k : CommRingCat) : ambientMap (𝟙 k) = 𝟙 (P3 k) := by
  apply pullback.hom_ext
  · simp [ambientMap_fst]
  · change ambientMap (𝟙 k) ≫ structureMap k = 𝟙 _ ≫ structureMap k
    simp [ambientMap_structure]

/-- A scheme lift gives a lift after the identity extension of its residue field. -/
theorem HasSchemeEmbeddedLift.extendIdentity {k : Type} [Field k] {C : Scheme}
    {i : C ⟶ P3 (.of k)} (h : HasSchemeEmbeddedLift i) :
    HasSchemeEmbeddedLift (extended i (𝟙 (CommRingCat.of k))) := by
  obtain ⟨T, _, _, t, e, X, j, u, hj, hf, hu⟩ := h
  refine ⟨T, inferInstance, inferInstance, t, e, X, j, pullback.fst _ _ ≫ u, hj, hf, ?_⟩
  simpa only [ambientMap_id, Category.id_comp] using
    (IsPullback.of_hasPullback i (ambientMap (𝟙 (CommRingCat.of k)))).paste_horiz hu

/-- Condition (1) implies condition (2) by using the identity field extension. -/
theorem HasSchemeEmbeddedLift.after_extension {k : Type} [Field k] {C : Scheme}
    {i : C ⟶ P3 (.of k)} (h : HasSchemeEmbeddedLift i) :
    ∃ (K : Type) (_ : Field K) (f : k →+* K),
      HasSchemeEmbeddedLift (extended i (CommRingCat.ofHom f)) :=
  ⟨k, inferInstance, RingHom.id k, h.extendIdentity⟩

/-- The geometric prime-field statement, also allowing arbitrary extensions of the special field. -/
theorem prime_field_no_scheme_lift (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ (C : Scheme) (i : C ⟶ P3 (.of (ZMod p))),
      Nonempty C ∧ IsClosedImmersion i ∧
      SmoothOfRelativeDimension 1 (i ≫ structureMap (.of (ZMod p))) ∧
      GeometricallyIntegral (i ≫ structureMap (.of (ZMod p))) ∧
      ∀ (K : Type) [Field K] (f : ZMod p →+* K),
        ¬ HasSchemeEmbeddedLift (extended i (CommRingCat.ofHom f)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, i, hC, hi, hs, hg, hno⟩ := prime_field_no_local_lift p hp
  refine ⟨C, i, hC, hi, hs, hg, ?_⟩
  intro K _ f h
  obtain ⟨R, _, _, _, _, r, hr, hR⟩ := h.toLocal
  exact hno K f R r hr hR

/-- Ellia and Hartshorne's Conjecture C with arbitrary integral scheme bases. -/
def GeometricConjectureC : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k p)
    (C : Scheme) (i : C ⟶ P3 (.of k)),
    Nonempty C ∧ IsClosedImmersion i ∧
    SmoothOfRelativeDimension 1 (i ≫ structureMap (.of k)) ∧
    GeometricallyIntegral (i ≫ structureMap (.of k)) ∧ ¬ HasSchemeEmbeddedLift i

/-- The prime field already supplies the field in the geometric conjecture. -/
theorem geometric_conjectureC : GeometricConjectureC := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, i, hC, hi, hs, hg, hno⟩ := prime_field_no_scheme_lift p hp
  exact ⟨ZMod p, inferInstance, inferInstance, C, i, hC, hi, hs, hg,
    fun h => hno (ZMod p) (RingHom.id _) h.extendIdentity⟩

end HartshorneC

#print axioms HartshorneC.schemeEmbeddedLift_iff_local
#print axioms HartshorneC.geometric_conjectureC
