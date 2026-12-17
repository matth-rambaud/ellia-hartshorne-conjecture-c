module

public import Solution

/-! The local-domain and discrete-valuation-ring tests for embedded lifting. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace HartshorneC

variable {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}

/-- A flat embedded lift over a characteristic-zero local domain with residue field `k`. -/
def HasExactLocalLift (i : C ⟶ P3 (.of k)) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (_ : IsLocalRing R)
    (red : R →+* k), Function.Surjective red ∧ HasFlatEmbeddedLift i (CommRingCat.ofHom red)

/-- Condition (3), a lift over a local domain after extending the residue field. -/
def HasLocalLift (i : C ⟶ P3 (.of k)) : Prop :=
  ∃ (K : Type) (_ : Field K) (f : k →+* K)
    (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (_ : IsLocalRing R)
    (red : R →+* K), Function.Surjective red ∧
      HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom red)

/-- Condition (4), a lift over a Noetherian local domain with the prescribed residue field. -/
def HasNoetherianLocalLift (i : C ⟶ P3 (.of k)) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (_ : IsLocalRing R)
    (_ : IsNoetherianRing R) (red : R →+* k), Function.Surjective red ∧
      HasFlatEmbeddedLift i (CommRingCat.ofHom red)

/-- Condition (5), a lift over a DVR after extending the residue field. -/
def HasDVRLift (i : C ⟶ P3 (.of k)) : Prop :=
  ∃ (K : Type) (_ : Field K) (f : k →+* K)
    (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R)
    (_ : IsDiscreteValuationRing R) (red : R →+* K), Function.Surjective red ∧
      HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom red)

theorem ambientMap_id (R : CommRingCat) : ambientMap (𝟙 R) = 𝟙 (P3 R) := by
  apply pullback.hom_ext
  · rw [ambientMap_fst, Category.id_comp]
  · change ambientMap (𝟙 R) ≫ structureMap R = 𝟙 (P3 R) ≫ structureMap R
    simp [ambientMap_structure]

theorem HasFlatEmbeddedLift.extend_id {R : CommRingCat} {red : R ⟶ .of k}
    (h : HasFlatEmbeddedLift i red) :
    HasFlatEmbeddedLift (extended i (𝟙 (CommRingCat.of k))) red := by
  obtain ⟨X, j, u, hj, hflat, hu⟩ := h
  have hcart := (IsPullback.of_hasPullback i (ambientMap (𝟙 (CommRingCat.of k)))).paste_horiz hu
  have hcomp : ambientMap (𝟙 (CommRingCat.of k)) ≫ ambientMap red = ambientMap red := by
    rw [ambientMap_id, Category.id_comp]
  exact ⟨X, j, _, hj, hflat, hcomp ▸ hcart⟩

theorem HasExactLocalLift.hasLocalLift (h : HasExactLocalLift i) : HasLocalLift i := by
  obtain ⟨R, _, _, _, _, red, hred, hlift⟩ := h
  exact ⟨k, inferInstance, RingHom.id k, R, inferInstance, inferInstance, inferInstance,
    inferInstance, red, hred, hlift.extend_id⟩

/-- A Noetherian model with a map to `k` yields a lift with residue field exactly `k`. -/
theorem HasNoetherianLocalLift.of_model
    {A : Type} [CommRing A] [IsDomain A] [CharZero A] [IsNoetherianRing A]
    {a : A →+* k} (h : HasFlatEmbeddedLift i (CommRingCat.ofHom a)) :
    HasNoetherianLocalLift i := by
  obtain ⟨R, _, _, _, _, _, j, red, _, hred, hj⟩ :=
    ResidueFactorPilot.exists_noetherian_localDomain_surjective_factor A k a
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    red, hred, h.restrict (CommRingCat.ofHom j) (CommRingCat.ofHom red) ?_⟩
  rw [← CommRingCat.ofHom_comp, hj]

theorem HasNoetherianLocalLift.hasExactLocalLift (h : HasNoetherianLocalLift i) :
    HasExactLocalLift i := by
  obtain ⟨R, _, _, _, _, _, red, hred, hlift⟩ := h
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, red, hred, hlift⟩

/-- Condition (4) implies condition (3) by taking the identity field extension. -/
theorem HasNoetherianLocalLift.hasLocalLift (h : HasNoetherianLocalLift i) : HasLocalLift i :=
  h.hasExactLocalLift.hasLocalLift

/-- A lift over a Noetherian local domain induces one over a dominating DVR. -/
theorem HasFlatEmbeddedLift.hasDVRLift_of_noetherian
    {K : Type} [Field K] {f : k →+* K} {R : Type} [CommRing R] [IsDomain R]
    [CharZero R] [IsLocalRing R] [IsNoetherianRing R] {red : R →+* K}
    (h : HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom red))
    (hred : Function.Surjective red) (hnf : ¬ IsField R) : HasDVRLift i := by
  obtain ⟨B, _, _, hloc⟩ := exists_isDiscreteValuationRing_isFractionRing_of_not_isField
    (L := FractionRing R) (FractionRing R) hnf
  obtain ⟨g, hg⟩ := residue_factor red hred (algebraMap R B)
  refine ⟨ResidueField B, inferInstance, g.comp f, B, inferInstance, inferInstance,
    inferInstance, inferInstance, residue B, residue_surjective, ?_⟩
  apply h.changeBase (CommRingCat.ofHom g) (CommRingCat.ofHom (algebraMap R B))
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hg]

private theorem not_isField_of_special_char {R K : Type} [CommRing R] [CharZero R]
    [Field K] {p : ℕ} [CharP K p] (hp : p ≠ 0) (red : R →+* K) : ¬ IsField R := by
  intro hf
  let := hf.toField
  have hz : red (p : R) = red 0 := by
    rw [map_natCast, map_zero, CharP.cast_eq_zero K p]
  exact Nat.cast_ne_zero.mpr hp (red.injective hz)

/-- Condition (4) implies condition (5). -/
theorem HasNoetherianLocalLift.hasDVRLift {p : ℕ} [CharP k p] (hp : p ≠ 0)
    (h : HasNoetherianLocalLift i) : HasDVRLift i := by
  obtain ⟨R, _, _, _, _, _, red, hred, hlift⟩ := h
  exact hlift.extend_id.hasDVRLift_of_noetherian hred (not_isField_of_special_char hp red)

/-- Condition (5) implies condition (3). -/
theorem HasDVRLift.hasLocalLift (h : HasDVRLift i) : HasLocalLift i := by
  obtain ⟨K, _, f, R, _, _, _, _, red, hred, hlift⟩ := h
  exact ⟨K, inferInstance, f, R, inferInstance, inferInstance, inferInstance,
    inferInstance, red, hred, hlift⟩

/-- Condition (3) implies condition (5) by Noetherian approximation and specialization. -/
theorem HasLocalLift.hasDVRLift {p : ℕ} [CharP k p] (hp : p ≠ 0)
    (h : HasLocalLift i) : HasDVRLift i := by
  obtain ⟨K, _, f, R, _, _, _, _, red, _, hlift⟩ := h
  obtain ⟨A, _, _, _, _, a, hstage⟩ := PrimeLocalLiftPilot.finiteFlatLiftStage i K f R red hlift
  obtain ⟨B, _, _, _, _, _, j, s, _, hs, hj⟩ :=
    ResidueFactorPilot.exists_noetherian_localDomain_surjective_factor A K a
  have hB := hstage.restrict (CommRingCat.ofHom j) (CommRingCat.ofHom s) (by
    rw [← CommRingCat.ofHom_comp, hj])
  have hChar : CharP K p := charP_of_injective_ringHom f.injective p
  exact hB.hasDVRLift_of_noetherian hs (not_isField_of_special_char hp s)

/-- The arbitrary local-domain and DVR tests are equivalent in positive characteristic. -/
theorem HasLocalLift.iff_hasDVRLift {p : ℕ} [CharP k p] (hp : p ≠ 0) :
    HasLocalLift i ↔ HasDVRLift i :=
  ⟨HasLocalLift.hasDVRLift hp, HasDVRLift.hasLocalLift⟩

end HartshorneC
