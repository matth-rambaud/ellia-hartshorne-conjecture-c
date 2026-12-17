module

public import StacksFrontier.RingTheory.Flat.FiniteFreeResidueExtension
public import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import HartshorneC.ProjectiveModel
public import StacksFrontier.AlgebraicGeometry.Limits.AdjoinFinsetSystem
public import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.Basic
public import HartshorneC.BaseChange
public import StacksFrontier.AlgebraicGeometry.Limits.AffineNoetherianApproximation
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Flat
public import StacksFrontier.AlgebraicGeometry.Flatness.FiniteTypeII.FlatLocus
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import HartshorneC.FullPrimeCurveExistence
public import HartshorneC.Specialization

/-!
# Embedded lifting over arbitrary local domains

This extension of the prime-field proof first descends the embedding and flatness
to a finite type ring. A residue-field factorization then allows the Noetherian
obstruction to be applied with exactly the original embedded fibre.
-/

@[expose] public section
section
open IsLocalRing

universe u v

namespace HartshorneC.ResidueFactorPilot

private theorem injective_completion_of_faithfullyFlat
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S] [Module.FaithfullyFlat R S]
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    Function.Injective (algebraMap R (AdicCompletion (maximalIdeal S) S)) := by
  have hzero (x : R) (hx : algebraMap R (AdicCompletion (maximalIdeal S) S) x = 0) :
      x = 0 := by
    apply IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal R) R)
    intro n
    have hn := congrArg (fun z : AdicCompletion (maximalIdeal S) S => z.val n) hx
    change (algebraMap R (AdicCompletion (maximalIdeal S) S) x).val n = 0 at hn
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.of_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at hn
    have hcontr := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (maximalIdeal R ^ n)
    rw [Ideal.map_pow, hm] at hcontr
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← hcontr]
    exact hn
  intro x y heq
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, heq, sub_self]

/-- A map from a Noetherian characteristic-zero domain to a field factors injectively into a
Noetherian local characteristic-zero domain whose residue map surjects onto that field. -/
theorem exists_noetherian_localDomain_surjective_factor
    (A : Type u) [CommRing A] [IsDomain A] [CharZero A] [IsNoetherianRing A]
    (K : Type v) [Field K] (r : A →+* K) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : IsDomain B) (_ : CharZero B)
      (_ : IsLocalRing B) (_ : IsNoetherianRing B) (j : A →+* B) (red : B →+* K),
      Function.Injective j ∧ Function.Surjective red ∧ red.comp j = r := by
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime r
  let R := Localization.AtPrime P
  have hunit : P.primeCompl ≤ (IsUnit.submonoid K).comap r := fun _ hx =>
    isUnit_iff_ne_zero.mpr fun h => hx (RingHom.mem_ker.mpr h)
  let ρ : ResidueField R →+* K := Ideal.ResidueField.lift P r le_rfl hunit
  let : Algebra (ResidueField R) K := ρ.toAlgebra
  obtain ⟨S, _, _, _, _, hflat, hm, ⟨e⟩⟩ :=
    IsLocalRing.exists_flat_residueField_algEquiv R K
  have : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hfg : (maximalIdeal S).FG := hm ▸ (maximalIdeal R).fg_of_isNoetherianRing.map _
  let D := AdicCompletion (maximalIdeal S) S
  have : IsNoetherianRing D := (completion_noetherian S (maximalIdeal S)
    (inferInstanceAs (IsNoetherianRing (ResidueField S))) hfg).1
  have : IsLocalRing D := AdicCompletion.isLocalRing_of_fg hfg
  have : IsLocalHom (algebraMap S D) := AdicCompletion.algebraMap_isLocalHom_of_fg hfg
  let δ : ResidueField S ≃+* ResidueField D :=
    RingEquiv.ofBijective (ResidueField.map (algebraMap S D))
      (AdicCompletion.residueField_map_bijective_of_fg hfg)
  let s : D →+* K := (e.toRingEquiv.toRingHom.comp δ.symm.toRingHom).comp (residue D)
  let t : A →+* D := (algebraMap R D).comp (algebraMap A R)
  have hs : Function.Surjective s :=
    e.surjective.comp (δ.symm.surjective.comp (residue_surjective (R := D)))
  have ht : Function.Injective t := (injective_completion_of_faithfullyFlat hm).comp
    (IsLocalization.injective R (M := P.primeCompl) fun x hx =>
      mem_nonZeroDivisors_of_ne_zero fun he => hx (he.symm ▸ P.zero_mem))
  have hst : s.comp t = r := by
    ext x
    change e (δ.symm (residue D (algebraMap R D (algebraMap A R x)))) = r x
    rw [IsScalarTower.algebraMap_apply R S D, ← ResidueField.map_residue]
    change e (δ.symm (δ (residue S (algebraMap R S (algebraMap A R x))))) = r x
    rw [RingEquiv.symm_apply_apply, ← ResidueField.map_residue]
    change e (algebraMap (ResidueField R) (ResidueField S) (residue R (algebraMap A R x))) = r x
    rw [AlgEquiv.commutes]
    exact Ideal.ResidueField.lift_algebraMap P r le_rfl hunit x
  let M := (nonZeroDivisors A).map t
  have hdis : Disjoint ((⊥ : Ideal D) : Set D) (M : Set D) := by
    refine Set.disjoint_left.mpr fun x hx hxM => ?_
    obtain ⟨a, ha, rfl⟩ := hxM
    have hz : a = 0 := ht ((Ideal.mem_bot.mp hx).trans (map_zero t).symm)
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) hz
  obtain ⟨Q, hQ, _, hQM⟩ := Ideal.exists_le_prime_disjoint ⊥ M hdis
  have hQs : Q ≤ RingHom.ker s := by
    rw [show RingHom.ker s = maximalIdeal D from by
      change RingHom.ker ((e.toRingEquiv.toRingHom.comp δ.symm.toRingHom).comp (residue D)) = _
      exact Ideal.ext fun x => by simp [RingHom.mem_ker, residue_eq_zero_iff]]
    exact IsLocalRing.le_maximalIdeal hQ.ne_top
  let B := D ⧸ Q
  let j : A →+* B := (Ideal.Quotient.mk Q).comp t
  let red : B →+* K := Ideal.Quotient.lift Q s fun _ hx => RingHom.mem_ker.mp (hQs hx)
  have hj : Function.Injective j := by
    intro x y heq
    apply sub_eq_zero.mp
    by_contra hn
    have hmem : t (x - y) ∈ Q := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change j (x - y) = 0
      rw [map_sub, heq, sub_self]
    have hm' : t (x - y) ∈ M := ⟨_, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩
    exact Set.disjoint_left.mp hQM hmem hm'
  have hredj : red.comp j = r := hst
  have hred : Function.Surjective red := by
    intro x
    obtain ⟨y, hy⟩ := hs x
    exact ⟨Ideal.Quotient.mk Q y, hy⟩
  refine ⟨B, inferInstance, inferInstance, charZero_of_injective_ringHom hj,
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective,
    inferInstance, j, red, hj, hred, hredj⟩


end HartshorneC.ResidueFactorPilot
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.ProjectiveCohomology

namespace HartshorneC

noncomputable section

private theorem universalStructure_isProper : IsProper universalStructure := by
  rw [universalStructure_eq_projModelToSpec]
  exact isProper_projModelToSpec ℤ 3

abbrev approximationRing {R : Type} [CommRing R] (i : (Finset R)ᵒᵖ) :=
  Algebra.adjoin ℤ (i.unop : Set R)

def approximationInclusion {R : Type} [CommRing R] (i : (Finset R)ᵒᵖ) :
    CommRingCat.of (approximationRing i) ⟶ CommRingCat.of R :=
  CommRingCat.ofHom (approximationRing i).val.toRingHom

private abbrev ambientDiagram (R : Type) [CommRing R] :=
  AdjoinFinset.bcDiagram ℤ R universalStructure

private def ambientCone (R : Type) [CommRing R] : Cone (ambientDiagram R) :=
  (AdjoinFinset.bcCone ℤ R universalStructure).extend
    (pullbackSymmetry universalStructure (fromIntegers (.of R))).hom

private def isLimitAmbientCone (R : Type) [CommRing R] : IsLimit (ambientCone R) :=
  let e : P3 (.of R) ≅ (AdjoinFinset.bcCone ℤ R universalStructure).pt :=
    pullbackSymmetry universalStructure (fromIntegers (.of R))
  IsLimit.ofIsoLimit (AdjoinFinset.isLimitBcCone ℤ R universalStructure)
    (Cone.extendIso _ e.symm)

private def ambientStageIso {R : Type} [CommRing R] (i : (Finset R)ᵒᵖ) :
    P3 (.of (approximationRing i)) ≅ (ambientDiagram R).obj i :=
  pullbackSymmetry universalStructure (fromIntegers (.of (approximationRing i)))

set_option backward.isDefEq.respectTransparency false in
private theorem ambientCone_projection {R : Type} [CommRing R] (i : (Finset R)ᵒᵖ) :
    (ambientCone R).π.app i = ambientMap (approximationInclusion i) ≫ (ambientStageIso i).hom := by
  apply pullback.hom_ext
  · change ((pullbackSymmetry universalStructure (fromIntegers (.of R))).hom ≫
        AdjoinFinset.bcProj ℤ R universalStructure i) ≫
        pullback.fst (fromIntegers (.of (approximationRing i))) universalStructure =
      (ambientMap (approximationInclusion i) ≫ (ambientStageIso i).hom) ≫
        pullback.fst (fromIntegers (.of (approximationRing i))) universalStructure
    have h := AdjoinFinset.bcProj_fst ℤ R universalStructure i
    change AdjoinFinset.bcProj ℤ R universalStructure i ≫
        pullback.fst (fromIntegers (.of (approximationRing i))) universalStructure =
      pullback.fst (fromIntegers (.of R)) universalStructure ≫
        Spec.map (approximationInclusion i) at h
    rw [Category.assoc, h]
    simp only [ambientStageIso, Category.assoc, pullbackSymmetry_hom_comp_fst]
    rw [← Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact (ambientMap_structure (approximationInclusion i)).symm
  · change ((pullbackSymmetry universalStructure (fromIntegers (.of R))).hom ≫
        AdjoinFinset.bcProj ℤ R universalStructure i) ≫
        pullback.snd (fromIntegers (.of (approximationRing i))) universalStructure =
      (ambientMap (approximationInclusion i) ≫ (ambientStageIso i).hom) ≫
        pullback.snd (fromIntegers (.of (approximationRing i))) universalStructure
    have h := AdjoinFinset.bcProj_snd ℤ R universalStructure i
    change AdjoinFinset.bcProj ℤ R universalStructure i ≫
        pullback.snd (fromIntegers (.of (approximationRing i))) universalStructure =
      pullback.snd (fromIntegers (.of R)) universalStructure at h
    rw [Category.assoc, h]
    simp only [ambientStageIso, Category.assoc, pullbackSymmetry_hom_comp_snd, ambientMap_fst]

theorem exists_closedImmersion_approximation {R : Type} [CommRing R]
    {X : Scheme} (j : X ⟶ P3 (.of R)) [IsClosedImmersion j]
    (hj : FinitePresentation j) :
    ∃ (i : (Finset R)ᵒᵖ) (Y : Scheme)
      (l : Y ⟶ P3 (.of (approximationRing i))) (w : X ⟶ Y),
      IsClosedImmersion l ∧ IsPullback w j l (ambientMap (approximationInclusion i)) := by
  let : IsProper universalStructure := universalStructure_isProper
  have (i : (Finset R)ᵒᵖ) : CompactSpace ((ambientDiagram R).obj i) :=
    (AdjoinFinset.bcDiagram_compactSpace_and_quasiSeparatedSpace ℤ R universalStructure i).1
  have (i : (Finset R)ᵒᵖ) : QuasiSeparatedSpace ((ambientDiagram R).obj i) :=
    (AdjoinFinset.bcDiagram_compactSpace_and_quasiSeparatedSpace ℤ R universalStructure i).2
  have {i k : (Finset R)ᵒᵖ} (e : i ⟶ k) : IsAffineHom ((ambientDiagram R).map e) :=
    AdjoinFinset.bcDiagram_isAffineHom ℤ R universalStructure e
  let X' : Over (ambientCone R).pt := Over.mk j
  have : IsClosedImmersion X'.hom := inferInstanceAs (IsClosedImmersion j)
  obtain ⟨i, Z, hZ, ⟨e⟩⟩ := exists_closedImmersion_model_of_isLimit
    (ambientDiagram R) (ambientCone R) (isLimitAmbientCone R) X' hj
  let a := (ambientCone R).π.app i
  let t := (ambientStageIso i).inv
  let w : X ⟶ Z.left := e.hom.left ≫ pullback.fst Z.hom a
  refine ⟨i, Z.left, Z.hom ≫ t, w, ?_, ?_⟩
  · have := hZ
    infer_instance
  · have he : IsPullback w j Z.hom a := by
      let ei : X ≅ pullback Z.hom a := (Over.forget _).mapIso e
      apply (IsPullback.of_hasPullback Z.hom a).of_iso' ei (Iso.refl _) (Iso.refl _) (Iso.refl _)
      · change w = w ≫ 𝟙 Z.left
        simp
      · change e.hom.left ≫ pullback.snd Z.hom a = j ≫ 𝟙 (P3 (.of R))
        rw [Category.comp_id]
        exact e.hom.w
      · simp
      · simp
    apply he.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) (ambientStageIso i)
    · simp
    · simp
    · simp [t, Category.assoc]
    · exact (Category.id_comp ((ambientCone R).π.app i)).trans (ambientCone_projection i)


end

end HartshorneC
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HartshorneC.Pilot

/-- Descend the flatness of a finitely presented family over one of the
finitely generated subrings of R, with a chosen Cartesian comparison. -/
theorem flatStage {R : Type} [CommRing R] (i : (Finset R)ᵒᵖ)
    {Y : Scheme} (q : Y ⟶ (specAdjoinFinsetDiagram R).obj i)
    [LocallyOfFinitePresentation q] [QuasiCompact q] [QuasiSeparated q]
    {X : Scheme} (f : X ⟶ Spec (.of R)) [Flat f] (w : X ⟶ Y)
    (h : IsPullback w f q ((specAdjoinFinsetCone R).π.app i)) :
    ∃ (j : (Finset R)ᵒᵖ) (g : j ⟶ i), Flat (pullback.snd q ((specAdjoinFinsetDiagram R).map g)) := by
  let D := specAdjoinFinsetDiagram R
  let c := specAdjoinFinsetCone R
  let Z : Over (D.obj i) := Over.mk q
  let T := Over.mk (𝟙 (D.obj i))
  let t : Z ⟶ T := Over.homMk Z.hom
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace Z.left := quasiSeparatedSpace_of_quasiSeparated q
  have : CompactSpace T.left := inferInstanceAs (CompactSpace (D.obj i))
  have : QuasiSeparatedSpace T.left := inferInstanceAs (QuasiSeparatedSpace (D.obj i))
  have : LocallyOfFinitePresentation t.left := inferInstanceAs (LocallyOfFinitePresentation q)
  have : Flat ((Over.pullback (c.π.app i)).map t).left := by
    apply (flat_overPullback_terminal_iff _ Z).mpr
    change Flat (pullback.snd q ((specAdjoinFinsetCone R).π.app i))
    have hh : Flat (h.isoPullback.inv ≫ f) := inferInstance
    rw [h.isoPullback_inv_snd] at hh
    exact hh
  obtain ⟨j,g,hg⟩ := exists_flat_baseChange_of_limitBaseChange D c i Z T t
    (isLimit_specAdjoinFinsetCone R)
  exact ⟨j,g,(flat_overPullback_terminal_iff _ Z).mp hg⟩


/-- The descended embedding need only be closed. Flatness can be arranged
at a later stage, without changing its prescribed fibre over K. -/
theorem descendAfterClosed {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {K : Type} [Field K] {C : Scheme} {a : C ⟶ P3 (.of K)}
    (r : R →+* K) {X : Scheme} (j : X ⟶ P3 (.of R)) [Flat (j ≫ structureMap (.of R))]
    (u : C ⟶ X) (hu : IsPullback u a j (ambientMap (CommRingCat.ofHom r)))
    (i : (Finset R)ᵒᵖ) {Y : Scheme}
    (l : Y ⟶ P3 (.of (Algebra.adjoin ℤ (i.unop : Set R)))) [IsClosedImmersion l]
    (w : X ⟶ Y)
    (hw : IsPullback w j l (ambientMap (CommRingCat.ofHom
      (Algebra.adjoin ℤ (i.unop : Set R)).val.toRingHom))) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A)
      (_ : IsNoetherianRing A) (b : A →+* K), HasFlatEmbeddedLift a (CommRingCat.ofHom b) := by
  let B := Algebra.adjoin ℤ (i.unop : Set R)
  let t := CommRingCat.ofHom B.val.toRingHom
  have hp : IsProper (structureMap (.of B)) := by
    rw [← projectiveModelIso_hom_structure]
    infer_instance
  let q := l ≫ structureMap (.of B)
  have hn : IsNoetherianRing B := isNoetherianRing_adjoinFinset_int R i.unop
  have hfp : LocallyOfFinitePresentation q := by
    apply LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    dsimp only [q]
    infer_instance
  have hqc : QuasiCompact q := by unfold q; infer_instance
  have hqs : QuasiSeparated q := by unfold q; infer_instance
  obtain ⟨m,g,hg⟩ := @flatStage R _ i Y q hfp hqc hqs X (j ≫ structureMap (.of R)) inferInstance w
    (hw.paste_vert (ambientMap_cartesian t))
  let A := Algebra.adjoin ℤ (m.unop : Set R)
  let s : CommRingCat.of B ⟶ CommRingCat.of A := (Algebra.adjoinFinsetDiagram ℤ R).map g.unop
  let b : A →+* K := r.comp A.val.toRingHom
  have hpb := (IsPullback.of_hasPullback l (ambientMap s)).paste_vert (ambientMap_cartesian s)
  have hf : Flat (pullback.snd l (ambientMap s) ≫ structureMap (.of A)) := by
    have hg' : Flat (pullback.snd q (Spec.map s)) := hg
    have hf' : Flat (hpb.isoPullback.hom ≫ pullback.snd q (Spec.map s)) := inferInstance
    change Flat (hpb.isoPullback.hom ≫ pullback.snd (l ≫ structureMap (.of B)) (Spec.map s)) at hf'
    rw [hpb.isoPullback_hom_snd] at hf'
    exact hf'
  refine ⟨A, inferInstance, inferInstance, inferInstance,
    isNoetherianRing_adjoinFinset_int R m.unop, b, ?_⟩
  have hb : IsPullback (u ≫ w) a l (ambientMap (CommRingCat.ofHom b) ≫ ambientMap s) := by
    rw [← ambientMap_comp]
    have h := hu.paste_horiz hw
    rw [← ambientMap_comp] at h
    exact h
  refine ⟨_, pullback.snd l (ambientMap s),
    pullback.lift (u ≫ w) (a ≫ ambientMap (CommRingCat.ofHom b))
      (by simpa only [Category.assoc] using hb.w), inferInstance, hf, ?_⟩
  exact embedded_pullback_special_fibre l (ambientMap s) _ a (u ≫ w) hb

end HartshorneC.Pilot
end

section
open AlgebraicGeometry CategoryTheory Stacks.ProjectiveCohomology

namespace HartshorneC.PrimeLocalLiftPilot

attribute [-instance] CategoryTheory.catToReflQuiver

instance structureMap_locallyOfFiniteType (R : CommRingCat) :
    LocallyOfFiniteType (structureMap R) := by
  rw [← projectiveModelIso_hom_structure]
  infer_instance

/-- A flat closed subscheme of projective space over a domain is locally of finite
presentation, both over the base and as a closed immersion. -/
theorem locallyOfFinitePresentation_of_flat {R : Type} [CommRing R] [IsDomain R]
    {X : Scheme} (j : X ⟶ P3 (.of R)) [IsClosedImmersion j]
    [Flat (j ≫ structureMap (.of R))] :
    LocallyOfFinitePresentation (j ≫ structureMap (.of R)) ∧
      LocallyOfFinitePresentation j := by
  let : LocallyOfFinitePresentation (j ≫ structureMap (.of R)) :=
    locallyOfFinitePresentation_of_flat_of_isIntegral _
  exact ⟨inferInstance, locallyOfFinitePresentation_of_comp j (structureMap (.of R))⟩


end HartshorneC.PrimeLocalLiftPilot
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.PrimeLocalLiftPilot

attribute [-instance] CategoryTheory.catToReflQuiver

/-- The mixed-characteristic local-domain obstruction with no Noetherian assumption. -/
def NoLocalLift {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K)
    (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
    (red : R →+* K), Function.Surjective red →
    ¬ HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom red)

/-- The flat embedded lift has a Noetherian model with the same prescribed fibre over `K`.
The model need not be local, and its coefficient map to `K` need not be surjective. -/
def FiniteFlatLiftStage {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K)
    (R : Type) [CommRing R] [IsDomain R] [CharZero R] (red : R →+* K),
    HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom red) →
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : CharZero B) (_ : IsNoetherianRing B)
      (a : B →+* K),
      HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom a)

/-- Given a finite model, the residue factorization allows the
existing Noetherian obstruction to apply without changing the special field. -/
theorem noLocalLift_of_finiteFlatLiftStage {k : Type} [Field k] {p : ℕ} [CharP k p]
    (hp : p.Prime) {C : Scheme} {i : C ⟶ P3 (.of k)} (h : NoCharZeroLift i)
    (hd : FiniteFlatLiftStage i) : NoLocalLift i := by
  intro K _ f R _ _ _ _ red _ hl
  obtain ⟨B, _, _, _, _, a, hstage⟩ := hd K f R red hl
  obtain ⟨A, _, _, _, _, _, b, s, _, hsurj, hs⟩ :=
    ResidueFactorPilot.exists_noetherian_localDomain_surjective_factor B K a
  apply h.no_noetherian_lift hp f s hsurj
  apply hstage.restrict (CommRingCat.ofHom b) (CommRingCat.ofHom s)
  rw [← CommRingCat.ofHom_comp, hs]

end HartshorneC.PrimeLocalLiftPilot
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HartshorneC.PrimeLocalLiftPilot

/-- Descend the closed embedding first, then its flatness. -/
theorem finiteFlatLiftStage {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) :
    FiniteFlatLiftStage i := by
  intro K _ f R _ _ _ red hlift
  obtain ⟨X,j,u,hj,hflat,hu⟩ := hlift
  have hfp : FinitePresentation j :=
    ⟨(locallyOfFinitePresentation_of_flat j).2, inferInstance, inferInstance⟩
  obtain ⟨m,Y,l,w,hl,hw⟩ := exists_closedImmersion_approximation j hfp
  exact Pilot.descendAfterClosed red j u hu m l w hw

/-- Every mixed-characteristic local domain is covered, including those
which are not Noetherian. -/
theorem noLocalLift {k : Type} [Field k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {C : Scheme} {i : C ⟶ P3 (.of k)} (h : NoCharZeroLift i) : NoLocalLift i :=
  noLocalLift_of_finiteFlatLiftStage hp h (finiteFlatLiftStage i)

end HartshorneC.PrimeLocalLiftPilot
end
