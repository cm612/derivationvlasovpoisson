module

public import RieszChaos.ProofsB.PathwiseComparisonJoint
public import RieszChaos.ProofsB.Target2Closing

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m3p_measurable_densityRatio (hbase : PathLossProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    Measurable (densityRatio S f (f 0) s) := by
  unfold densityRatio jointDensity productDensity
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hfin : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hfs : Measurable (f s) := hbase.measurable_of_mem hs
  have hnum : Measurable (fun Z : Config N => ∏ i : Fin N, f 0 ((S (-s) Z) i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hfin.comp ((measurable_pi_apply i).comp (hS.measurable (-s)))
  have hden : Measurable (fun Z : Config N => ∏ i : Fin N, f s (Z i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hfs.comp (measurable_pi_apply i)
  exact hnum.div hden

lemma m3p_particleLaw_eq_withDensity (hbase : PathLossProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    particleLaw S (f 0) s =
      (referenceLaw f (fun _ => 0) N .gaussian s).withDensity
        (fun Z : Config N => ENNReal.ofReal (densityRatio S f (f 0) s Z)) := by
  let JOINT : Config N → ℝ := jointDensity S (f 0) s
  let QD : Config N → ℝ :=
    referenceProductDensity f (fun _ => 0) N .gaussian s
  let ratioR : Config N → ℝ := fun Z => JOINT Z / QD Z
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hfin : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hnn0 : ∀ z : Phase, 0 ≤ f 0 z := fun z =>
    le_of_lt (hbase.positive 0 h0mem z)
  have hqmeas : Measurable
      (referenceOneParticleDensity f (fun _ => 0) N .gaussian s) := by
    unfold referenceOneParticleDensity
    exact hbase.measurable_of_mem hs
  have hqnn : ∀ z : Phase,
      0 ≤ referenceOneParticleDensity f (fun _ => 0) N .gaussian s z := by
    intro z
    unfold referenceOneParticleDensity
    exact le_of_lt (hbase.positive s hs z)
  have hqpos : ∀ z : Phase,
      0 < referenceOneParticleDensity f (fun _ => 0) N .gaussian s z := by
    intro z
    unfold referenceOneParticleDensity
    exact hbase.positive s hs z
  have hJoint_meas : Measurable JOINT :=
    measurable_jointDensity S hfin s (hS.measurable (-s))
  have hQD_meas : Measurable QD := by
    dsimp [QD, referenceProductDensity]
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hqmeas.comp (measurable_pi_apply i)
  have hQD_nn : ∀ Z : Config N, 0 ≤ QD Z := by
    intro Z
    dsimp [QD, referenceProductDensity]
    exact Finset.prod_nonneg fun i _ => hqnn (Z i)
  have hQD_pos : ∀ Z : Config N, 0 < QD Z := by
    intro Z
    dsimp [QD, referenceProductDensity]
    exact Finset.prod_pos fun i _ => hqpos (Z i)
  have hratio_meas : Measurable (fun Z : Config N => ENNReal.ofReal (ratioR Z)) :=
    ENNReal.measurable_ofReal.comp (hJoint_meas.div hQD_meas)
  have hFQ : particleLaw S (f 0) s =
      (referenceLaw f (fun _ => 0) N .gaussian s).withDensity
        (fun Z : Config N => ENNReal.ofReal (ratioR Z)) := by
    rw [particleLaw_eq_withDensity_jointDensity_of_flow hS hfin hnn0 s]
    rw [referenceLaw_eq_withDensity_productDensity (f := f) (W := fun _ => 0)
      (N := N) (ref := .gaussian) (s := s) hqmeas hqnn]
    rw [← withDensity_mul (volume : Measure (Config N))
      (f := fun Z => ENNReal.ofReal (QD Z))
      (g := fun Z => ENNReal.ofReal (ratioR Z))
      (ENNReal.measurable_ofReal.comp hQD_meas) hratio_meas]
    congr 1
    funext Z
    change ENNReal.ofReal (JOINT Z) =
      ENNReal.ofReal (QD Z) * ENNReal.ofReal (ratioR Z)
    rw [← ENNReal.ofReal_mul (hQD_nn Z)]
    congr 1
    dsimp [ratioR]
    exact (mul_div_cancel₀ (JOINT Z) (hQD_pos Z).ne').symm
  rw [hFQ]
  rfl

lemma m3p_lintegral_change_measure (hbase : PathLossProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    {G : Config N → ℝ≥0∞} (hG : Measurable G)
    {h : Config N → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ Z0, G (S s Z0) * h Z0 ∂(initialProductLaw (f 0) N)
      = ∫⁻ z, G z * h (S (-s) z) * ENNReal.ofReal (densityRatio S f (f 0) s z)
          ∂(referenceLaw f (fun _ => 0) N .gaussian s) := by
  let μ0 := initialProductLaw (f 0) N
  let Q := referenceLaw f (fun _ => 0) N .gaussian s
  let φ : Config N → ℝ≥0∞ := fun z => G z * h (S (-s) z)
  have hφ : Measurable φ := hG.mul (hh.comp (hS.measurable (-s)))
  have h1 : ∫⁻ Z0, G (S s Z0) * h Z0 ∂μ0
      = ∫⁻ z, φ z ∂(particleLaw S (f 0) s) := by
    have hae : (fun Z0 => φ (S s Z0)) =ᵐ[μ0] fun Z0 => G (S s Z0) * h Z0 := by
      have hnull := initialProductLaw_collisionSet_eq_zero_of_profile hbase N
      filter_upwards [compl_mem_ae_iff.mpr hnull] with Z0 hZ0
      have hfree : IsCollisionFree Z0 :=
        (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
      dsimp [φ]
      rw [hS.flow_neg_apply s hfree]
    calc ∫⁻ Z0, G (S s Z0) * h Z0 ∂μ0
        = ∫⁻ Z0, φ (S s Z0) ∂μ0 := (lintegral_congr_ae hae).symm
      _ = ∫⁻ z, φ z ∂(Measure.map (S s) μ0) :=
          (lintegral_map hφ (hS.measurable s)).symm
      _ = ∫⁻ z, φ z ∂(particleLaw S (f 0) s) := rfl
  rw [h1]
  rw [m3p_particleLaw_eq_withDensity hbase hS hs]
  have hratio : Measurable (fun Z : Config N =>
      ENNReal.ofReal (densityRatio S f (f 0) s Z)) :=
    ENNReal.measurable_ofReal.comp (m3p_measurable_densityRatio hbase hS hs)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hratio.aemeasurable hφ.aemeasurable]
  refine lintegral_congr fun z => ?_
  dsimp [φ]
  ring_nf


section PathVN

lemma m3p_pathVN_integral_bound (hbase : PathLossProfile T f) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t τ γ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {Z0 : Config N} (hfree : IsCollisionFree Z0)
    (hH : pathVN S f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)) :
    ∫ s in (0 : ℝ)..τ, (pathReferenceRatio S f (fun _ => 0) .gaussian s Z0) ^ 2
      ≤ t * (N : ℝ) ^ (2 * γ) := by
  let R : ℝ → ℝ := fun s => pathReferenceRatio S f (fun _ => 0) .gaussian s Z0
  let I : ℝ → ℝ := fun u => ∫ s in Set.Ioc (0 : ℝ) u, (R s) ^ 2 ∂(volume : Measure ℝ)
  have hRcont : ContinuousOn R (profileTimeInterval T) :=
    continuousOn_pathReferenceRatio_of_profile (ref := .gaussian) hbase
      continuous_const (fun _ => le_rfl) hN hS hfree
  have hR2cont : ContinuousOn (fun s => (R s) ^ 2) (profileTimeInterval T) :=
    hRcont.pow 2
  have hsub_t : Set.Ioc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro s hs
    exact ⟨le_of_lt hs.1, by linarith [hs.2, htT, hbase.hT]⟩
  have hsub_τ : Set.Ioc (0 : ℝ) τ ⊆ profileTimeInterval T := by
    intro s hs
    exact ⟨le_of_lt hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩
  have hint_t : IntegrableOn (fun s => (R s) ^ 2) (Set.Ioc (0 : ℝ) t) (volume : Measure ℝ) := by
    have hIc : IntegrableOn (fun s => (R s) ^ 2) (Set.Icc (0 : ℝ) t) (volume : Measure ℝ) :=
      (hR2cont.mono (by
        intro s hs
        exact ⟨hs.1, by linarith [hs.2, htT, hbase.hT]⟩)).integrableOn_Icc
    exact hIc.mono_set Set.Ioc_subset_Icc_self
  have hint_τ : IntegrableOn (fun s => (R s) ^ 2) (Set.Ioc (0 : ℝ) τ) (volume : Measure ℝ) := by
    have hIc : IntegrableOn (fun s => (R s) ^ 2) (Set.Icc (0 : ℝ) τ) (volume : Measure ℝ) :=
      (hR2cont.mono (by
        intro s hs
        exact ⟨hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩)).integrableOn_Icc
    exact hIc.mono_set Set.Ioc_subset_Icc_self
  have hI_nonneg : 0 ≤ I t := by
    dsimp [I]
    refine setIntegral_nonneg measurableSet_Ioc ?_
    intro s hs
    exact sq_nonneg _
  have hIτ_nonneg : 0 ≤ I τ := by
    dsimp [I]
    refine setIntegral_nonneg measurableSet_Ioc ?_
    intro s hs
    exact sq_nonneg _
  have hmono : I τ ≤ I t := by
    dsimp [I]
    refine setIntegral_mono_set hint_t ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact sq_nonneg _
    · exact Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 hτt⟩
  have hnotmem : Z0 ∉ collisionSet N :=
    (isCollisionFree_iff_not_mem_collisionSet Z0).mp hfree
  have hVN : pathVN S f (fun _ => 0) .gaussian t Z0 =
      (1 / 2 : ℝ) * Real.log ((1 / t) * I t) := by
    unfold pathVN
    simp only [hnotmem, ite_false, I, R]
  let A : ℝ := (1 / t) * I t
  have hA_eq : A = (1 / t) * I t := rfl
  have hlog : Real.log A ≤ 2 * γ * Real.log (N : ℝ) := by
    have := hH
    rw [hVN] at this
    dsimp [A]
    linarith
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (one_div_nonneg.mpr ht0.le) hI_nonneg
  have hexp : Real.exp (2 * γ * Real.log (N : ℝ)) = (N : ℝ) ^ (2 * γ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  have hI_le : I t ≤ t * (N : ℝ) ^ (2 * γ) := by
    by_cases hA0 : A = 0
    · have hIt0 : I t = 0 := by
        have hmul : (1 / t) * I t = 0 := by simpa [A] using hA0
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h (by positivity)
        · exact h
      rw [hIt0]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      exact mul_nonneg ht0.le (Real.rpow_nonneg hNpos.le _)
    · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hAle : A ≤ (N : ℝ) ^ (2 * γ) := by
        have := (Real.log_le_iff_le_exp hApos).mp hlog
        rwa [hexp] at this
      have hIt : I t = t * A := by
        dsimp [A]
        field_simp [ht0.ne']
      rw [hIt]
      exact mul_le_mul_of_nonneg_left hAle ht0.le
  have hconv : ∫ s in (0 : ℝ)..τ, (R s) ^ 2
      = ∫ s in Set.Ioc (0 : ℝ) τ, (R s) ^ 2 ∂(volume : Measure ℝ) :=
    intervalIntegral.integral_of_le hτ0
  rw [hconv]
  exact hmono.trans hI_le

end PathVN

end RieszChaos.ProofsB
