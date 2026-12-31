module

public import RieszChaos.ProofsB.VarConc.VarConcK1
public import RieszChaos.ProofsB.Dense.CanonicalFlow

/-! # K5: exchangeability of the particle law under relabelling

For a permutation `σ` of `Fin N`, `concPerm σ Z = (Z (σ i))_i`.  The conjugated map
`Z ↦ concPerm σ⁻¹ (S t (concPerm σ Z))` is again a Riesz particle flow, so law uniqueness
gives invariance of `particleLaw S fin t` under relabelling. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal BoundedContinuousFunction

namespace RieszChaos.ProofsB

open RieszChaos

/-- Relabelling of particles: `(concPerm σ Z) i = Z (σ i)`. -/
def concPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) (Z : Config N) : Config N :=
  fun i => Z (σ i)

lemma conc_perm_inv_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (Z : Config N) :
    concPerm σ⁻¹ (concPerm σ Z) = Z := by
  funext i
  simp [concPerm]

lemma conc_perm_apply_inv {N : ℕ} (σ : Equiv.Perm (Fin N)) (Z : Config N) :
    concPerm σ (concPerm σ⁻¹ Z) = Z := by
  funext i
  simp [concPerm]

lemma conc_perm_measurable {N : ℕ} (σ : Equiv.Perm (Fin N)) : Measurable (concPerm σ) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)

lemma conc_perm_cf_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (Z : Config N) :
    IsCollisionFree (concPerm σ Z) ↔ IsCollisionFree Z := by
  constructor
  · intro h i j hij heq
    exact h (σ.symm i) (σ.symm j) (fun h' => hij (σ.symm.injective h'))
      (by simp only [concPerm, Equiv.apply_symm_apply]; exact heq)
  · intro h i j hij heq
    exact h (σ i) (σ j) (σ.injective.ne hij) heq

lemma conc_coll_meas (N : ℕ) : MeasurableSet (collisionSet N) := by
  have hpair : ∀ i j : Fin N,
      MeasurableSet {Z : Config N | i ≠ j ∧ position (Z i) = position (Z j)} := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · have hm1 : Measurable (fun Z : Config N => position (Z i)) :=
        measurable_fst.comp (measurable_pi_apply i)
      have hm2 : Measurable (fun Z : Config N => position (Z j)) :=
        measurable_fst.comp (measurable_pi_apply j)
      have heq : {Z : Config N | i ≠ j ∧ position (Z i) = position (Z j)} =
          {Z : Config N | position (Z i) = position (Z j)} := by
        ext Z
        simp [hij]
      rw [heq]
      exact measurableSet_eq_fun hm1 hm2
  have hU : collisionSet N = ⋃ i : Fin N, ⋃ j : Fin N,
      {Z : Config N | i ≠ j ∧ position (Z i) = position (Z j)} := by
    ext Z
    simp [collisionSet]
  rw [hU]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => hpair i j

lemma conc_perm_preimage_compl {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    concPerm σ ⁻¹' (collisionSet N)ᶜ = (collisionSet N)ᶜ := by
  ext Z
  simp only [mem_preimage, mem_compl_iff]
  rw [← isCollisionFree_iff_not_mem_collisionSet, ← isCollisionFree_iff_not_mem_collisionSet,
    conc_perm_cf_iff]

lemma conc_piCongrLeft_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) σ.symm : Config N → Config N) =
      concPerm σ := by
  funext Z i
  have h1 := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin N => Phase) σ.symm Z (σ i)
  simpa [MeasurableEquiv.piCongrLeft, concPerm] using h1

lemma conc_perm_mp {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (concPerm σ) (volume : Measure (Config N))
      (volume : Measure (Config N)) := by
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin N => Phase)
    (μ := fun _ : Fin N => (volume : Measure Phase)) σ.symm
  rw [conc_piCongrLeft_eq] at hmp
  exact hmp

lemma conc_perm_mp_restrict {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (concPerm σ) ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)
      ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ) := by
  have h := (conc_perm_mp σ).restrict_preimage (conc_coll_meas N).compl
  rwa [conc_perm_preimage_compl] at h

lemma conc_accel_perm {N : ℕ} (α : ℝ) (τ : Equiv.Perm (Fin N)) (Y : Config N) (i : Fin N) :
    rieszAcceleration α (concPerm τ Y) i = rieszAcceleration α Y (τ i) := by
  unfold rieszAcceleration
  congr 1
  refine Finset.sum_nbij' τ τ.symm ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
    exact τ.injective.ne ha
  · intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
    intro h
    apply ha
    rw [← h]
    simp
  · intro a _
    exact τ.symm_apply_apply a
  · intro a _
    exact τ.apply_symm_apply a
  · intro a _
    simp [configPosition, concPerm]

lemma conc_field_perm {N : ℕ} (α : ℝ) (τ : Equiv.Perm (Fin N)) (Y : Config N) :
    rieszParticleField α (concPerm τ Y) = concPerm τ (rieszParticleField α Y) := by
  funext i
  simp only [rieszParticleField]
  rw [conc_accel_perm]
  rfl

/-- The conjugated flow `Z ↦ concPerm σ⁻¹ (S t (concPerm σ Z))`. -/
def concConj {N : ℕ} (S : ℝ → Config N → Config N) (σ : Equiv.Perm (Fin N)) :
    ℝ → Config N → Config N :=
  fun t Z => concPerm σ⁻¹ (S t (concPerm σ Z))

lemma conc_conj_flow {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (σ : Equiv.Perm (Fin N)) : IsRieszParticleFlow 2 (concConj S σ) where
  zero := fun Z => by
    show concPerm σ⁻¹ (S 0 (concPerm σ Z)) = Z
    rw [hS.zero]
    exact conc_perm_inv_apply σ Z
  measurable := fun t =>
    (conc_perm_measurable σ⁻¹).comp ((hS.measurable t).comp (conc_perm_measurable σ))
  deriv := fun t Z hZ => by
    have hcf : IsCollisionFree (concPerm σ Z) := (conc_perm_cf_iff σ Z).2 hZ
    have hd := hS.deriv t (concPerm σ Z) hcf
    show HasDerivAt (fun s => concPerm σ⁻¹ (S s (concPerm σ Z)))
      (rieszParticleField 2 (concPerm σ⁻¹ (S t (concPerm σ Z)))) t
    rw [conc_field_perm]
    exact hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 hd) (σ⁻¹ i)
  preserves_collisionFree := fun t Z hZ =>
    (conc_perm_cf_iff σ⁻¹ _).2 (hS.preserves_collisionFree t _ ((conc_perm_cf_iff σ Z).2 hZ))
  flow_add := fun s t Z hZ => by
    have hcf : IsCollisionFree (concPerm σ Z) := (conc_perm_cf_iff σ Z).2 hZ
    show concPerm σ⁻¹ (S (s + t) (concPerm σ Z)) =
      concPerm σ⁻¹ (S s (concPerm σ (concPerm σ⁻¹ (S t (concPerm σ Z)))))
    rw [conc_perm_apply_inv, hS.flow_add s t _ hcf]
  volume_preserving := fun t =>
    ((conc_perm_mp_restrict σ⁻¹).comp (hS.volume_preserving t)).comp (conc_perm_mp_restrict σ)

lemma conc_initial_perm {N : ℕ} (fin : Phase → ℝ) (σ : Equiv.Perm (Fin N)) :
    (initialProductLaw fin N).map (concPerm σ) = initialProductLaw fin N := by
  unfold initialProductLaw productMeasure
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin N => Phase)
    (μ := fun _ : Fin N => oneParticleMeasure fin) σ.symm
  rw [conc_piCongrLeft_eq] at hmp
  exact hmp.map_eq

/-- Invariance of the particle law under the relabelling `concPerm σ⁻¹`. -/
lemma conc_particleLaw_perm_inv {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) (hN : 2 ≤ N) {fin : Phase → ℝ} (hfm : Measurable fin)
    (t : ℝ) (σ : Equiv.Perm (Fin N)) :
    (particleLaw S fin t).map (concPerm σ⁻¹) = particleLaw S fin t := by
  have hU := conc_conj_flow hS σ
  have hlaw : particleLaw (concConj S σ) fin t = particleLaw S fin t :=
    dense_riesz_particle_law_unique (by norm_num) hN hU hS hfm t
  unfold particleLaw pushforwardLaw at hlaw ⊢
  have hSt := hS.measurable t
  have hP := conc_perm_measurable σ
  have hPinv := conc_perm_measurable σ⁻¹
  have key : (initialProductLaw fin N).map (concConj S σ t) =
      (((initialProductLaw fin N).map (concPerm σ)).map (S t)).map (concPerm σ⁻¹) := by
    rw [Measure.map_map hSt hP, Measure.map_map hPinv (hSt.comp hP)]
    rfl
  calc ((initialProductLaw fin N).map (S t)).map (concPerm σ⁻¹)
      = (((initialProductLaw fin N).map (concPerm σ)).map (S t)).map (concPerm σ⁻¹) := by
        rw [conc_initial_perm fin σ]
    _ = (initialProductLaw fin N).map (concConj S σ t) := key.symm
    _ = (initialProductLaw fin N).map (S t) := hlaw

/-- Invariance of the particle law under relabelling of the particles (K5). -/
theorem conc_particleLaw_perm {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) (hN : 2 ≤ N) {fin : Phase → ℝ} (hfm : Measurable fin)
    (t : ℝ) (σ : Equiv.Perm (Fin N)) :
    (particleLaw S fin t).map (concPerm σ) = particleLaw S fin t := by
  have h := conc_particleLaw_perm_inv hS hN hfm t σ⁻¹
  rwa [inv_inv] at h

end RieszChaos.ProofsB
