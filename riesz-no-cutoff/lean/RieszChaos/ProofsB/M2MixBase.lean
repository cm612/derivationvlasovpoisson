module

public import RieszChaos.ProofsB.PathwiseComparisonTransport
public import RieszChaos.ProofsB.GaussianLossMain

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB.Mixture

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- One-particle reference density function of time for the mixture law. -/
noncomputable def mixDensity (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (N : ℕ) :
    ℝ → Phase → ℝ :=
  fun t => referenceOneParticleDensity f W N .mixture t

lemma mixDensity_apply (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (N : ℕ)
    (t : ℝ) (z : Phase) :
    mixDensity f W N t z =
      (1 - (N : ℝ)⁻¹) * f t z + (N : ℝ)⁻¹ * W z := rfl

lemma mixDensity_measurable {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {f : ℝ → Phase → ℝ} {N : ℕ} {s : ℝ} (hf : Measurable (f s)) :
    Measurable (mixDensity f W N s) := by
  rw [show mixDensity f W N s = fun z =>
      (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z from rfl]
  exact (measurable_const.mul hf).add (measurable_const.mul hW.continuous.measurable)

lemma mixDensity_nonneg {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {f : ℝ → Phase → ℝ} {N : ℕ} {s : ℝ} (hf : ∀ z : Phase, 0 ≤ f s z) :
    ∀ z : Phase, 0 ≤ mixDensity f W N s z := by
  intro z
  rw [mixDensity_apply]
  exact add_nonneg (mul_nonneg (one_sub_inv_natCast_nonneg N) (hf z))
    (mul_nonneg (inv_natCast_nonneg N) (hW.nonneg z))

lemma mixDensity_pos {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {f : ℝ → Phase → ℝ} {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hf : ∀ z : Phase, 0 < f s z) :
    ∀ z : Phase, 0 < mixDensity f W N s z := by
  intro z
  rw [mixDensity_apply]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (one_sub_inv_natCast_pos hN) (hf z))
    (mul_nonneg (inv_natCast_nonneg N) (hW.nonneg z))

/-- The particle density ratio with respect to the mixture reference law. -/
noncomputable def mixDensityRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (s : ℝ) (Z : Config N) : ℝ :=
  densityRatio S (mixDensity f W N) (f 0) s Z

lemma measurable_mixDensityRatio (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (fun Z0 : Config N => mixDensityRatio S f W s Z0) := by
  unfold mixDensityRatio densityRatio jointDensity productDensity
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hfin : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hq : Measurable (mixDensity f W N s) :=
    mixDensity_measurable hW (hbase.measurable_of_mem hs)
  have hnum : Measurable (fun Z : Config N => ∏ i : Fin N, f 0 ((S (-s) Z) i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hfin.comp ((measurable_pi_apply i).comp (hS.measurable (-s)))
  have hden : Measurable (fun Z : Config N => ∏ i : Fin N, mixDensity f W N s (Z i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hq.comp (measurable_pi_apply i)
  exact hnum.div hden

/-- The particle law has density `mixDensityRatio` with respect to the mixture
reference law. -/
lemma mixture_particleLaw_eq_withDensity (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    particleLaw S (f 0) s =
      (referenceLaw f W N .mixture s).withDensity
        (fun Z : Config N => ENNReal.ofReal (mixDensityRatio S f W s Z)) := by
  let JOINT : Config N → ℝ := jointDensity S (f 0) s
  let QD : Config N → ℝ := referenceProductDensity f W N .mixture s
  let ratioR : Config N → ℝ := fun Z => JOINT Z / QD Z
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hfin : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hnn0 : ∀ z : Phase, 0 ≤ f 0 z := fun z =>
    le_of_lt (hbase.positive 0 h0mem z)
  have hqmeas : Measurable (referenceOneParticleDensity f W N .mixture s) :=
    mixDensity_measurable (f := f) (N := N) hW (hbase.measurable_of_mem hs)
  have hqnn : ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N .mixture s z :=
    mixDensity_nonneg (f := f) (N := N) hW (fun z => le_of_lt (hbase.positive s hs z))
  have hqpos : ∀ z : Phase, 0 < referenceOneParticleDensity f W N .mixture s z :=
    mixDensity_pos (f := f) (N := N) hW hN (hbase.positive s hs)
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
      (referenceLaw f W N .mixture s).withDensity
        (fun Z : Config N => ENNReal.ofReal (ratioR Z)) := by
    rw [particleLaw_eq_withDensity_jointDensity_of_flow hS hfin hnn0 s]
    rw [referenceLaw_eq_withDensity_productDensity (f := f) (W := W)
      (N := N) (ref := .mixture) (s := s) hqmeas hqnn]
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

/-- Change of measure from the initial product law to the mixture reference law,
in lintegral form. -/
lemma mixture_lintegral_change_measure (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {G : Config N → ℝ≥0∞} (hG : Measurable G)
    {h : Config N → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ Z0, G (S s Z0) * h Z0 ∂(initialProductLaw (f 0) N)
      = ∫⁻ z, G z * h (S (-s) z) * ENNReal.ofReal (mixDensityRatio S f W s z)
          ∂(referenceLaw f W N .mixture s) := by
  let μ0 := initialProductLaw (f 0) N
  have hφ : Measurable (fun z : Config N => G z * h (S (-s) z)) :=
    hG.mul (hh.comp (hS.measurable (-s)))
  have h1 : ∫⁻ Z0, G (S s Z0) * h Z0 ∂μ0
      = ∫⁻ z, G z * h (S (-s) z) ∂(particleLaw S (f 0) s) := by
    have hae : (fun Z0 => G (S s Z0) * h (S (-s) (S s Z0))) =ᵐ[μ0]
        fun Z0 => G (S s Z0) * h Z0 := by
      have hnull := initialProductLaw_collisionSet_eq_zero_of_profile hbase N
      filter_upwards [compl_mem_ae_iff.mpr hnull] with Z0 hZ0
      have hfree : IsCollisionFree Z0 :=
        (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
      rw [hS.flow_neg_apply s hfree]
    calc ∫⁻ Z0, G (S s Z0) * h Z0 ∂μ0
        = ∫⁻ Z0, G (S s Z0) * h (S (-s) (S s Z0)) ∂μ0 :=
          lintegral_congr_ae hae.symm
      _ = ∫⁻ z, G z * h (S (-s) z) ∂(Measure.map (S s) μ0) :=
          (lintegral_map hφ (hS.measurable s)).symm
      _ = ∫⁻ z, G z * h (S (-s) z) ∂(particleLaw S (f 0) s) := rfl
  rw [h1, mixture_particleLaw_eq_withDensity hbase hW hN hS hs]
  have hratio : Measurable (fun Z : Config N =>
      ENNReal.ofReal (mixDensityRatio S f W s Z)) :=
    ENNReal.measurable_ofReal.comp (measurable_mixDensityRatio hbase hW hS hs)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hratio.aemeasurable hφ.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact mul_comm _ _

/-- Joint measurability of the mixture path ratio along the collision-modified flow. -/
noncomputable def mixPathRatioJoint {T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (W : Phase → ℝ) (S : ℝ → Config N → Config N) (p : ℝ × Config N) : ℝ := by
  classical
  exact if p.1 ∈ Set.Ioc 0 (T + 1) then
    pathReferenceRatio (m3pFlowMod S) f W .mixture p.1 p.2
  else 0

lemma measurable_mixPathRatioJoint (hbase : PathLossProfile T f)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) :
    Measurable (mixPathRatioJoint (T := T) (f := f) (N := N) W S) := by
  classical
  have hT0 : 0 ≤ T := le_of_lt hbase.hT
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hf0 : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hIoc : MeasurableSet {p : ℝ × Config N | p.1 ∈ Set.Ioc 0 (T + 1)} :=
    MeasurableSet.preimage measurableSet_Ioc measurable_fst
  have hSjoint : Measurable (m3pSJoint (T := T) S) := m3p_measurable_SJoint hS hT0
  let Num : ℝ × Config N → ℝ := fun p => ∏ i : Fin N, f 0 (p.2 i)
  have hNum : Measurable Num := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hf0.comp ((measurable_pi_apply i).comp measurable_snd)
  let Den : ℝ × Config N → ℝ := fun p =>
    ∏ i : Fin N,
      ((1 - (N : ℝ)⁻¹) * m3pFCompFlowMod (T := T) (f := f) S i p +
        (N : ℝ)⁻¹ * W (((m3pSJoint (T := T) S p)) i))
  have hDen : Measurable Den := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have h1 : Measurable (fun p : ℝ × Config N =>
        (1 - (N : ℝ)⁻¹) * m3pFCompFlowMod (T := T) (f := f) S i p) :=
      measurable_const.mul (m3p_measurable_f_comp_flowMod hbase hS i)
    have h2 : Measurable (fun p : ℝ × Config N =>
        (N : ℝ)⁻¹ * W (((m3pSJoint (T := T) S p)) i)) :=
      measurable_const.mul (hW.continuous.measurable.comp
        ((measurable_pi_apply i).comp hSjoint))
    exact h1.add h2
  have hquot : Measurable (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc 0 (T + 1) then Num p / Den p else 0) :=
    Measurable.ite hIoc (hNum.div hDen) measurable_const
  have hfun : (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc 0 (T + 1) then Num p / Den p else 0) =
      mixPathRatioJoint (T := T) (f := f) (N := N) W S := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioc 0 (T + 1)
    · have hprof : p.1 ∈ profileTimeInterval T := ⟨le_of_lt hp.1, hp.2⟩
      have hDenVal : Den p =
          ∏ i : Fin N, mixDensity f W N p.1 (m3pFlowMod S p.1 p.2 i) := by
        dsimp [Den, mixDensity]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hfm : m3pFlowMod S p.1 p.2 = m3pSJoint (T := T) S p := by
          dsimp [m3pSJoint]
          rw [ite_eq_left hp]
        have hfi : f p.1 (m3pFlowMod S p.1 p.2 i) =
            f p.1 (m3pSJoint (T := T) S p i) := by
          rw [hfm]
        have hWi : W (m3pFlowMod S p.1 p.2 i) = W (m3pSJoint (T := T) S p i) := by
          rw [hfm]
        dsimp [m3pFCompFlowMod]
        rw [ite_eq_left hp, referenceOneParticleDensity_mixture, hfi, hWi]
      have hpr : mixPathRatioJoint (T := T) (f := f) (N := N) W S p = Num p / Den p := by
        dsimp [mixPathRatioJoint]
        rw [ite_eq_left hp]
        unfold pathReferenceRatio
        rw [hDenVal]
        simp [Num, mixDensity]
      rw [hpr]
      simp [hp]
    · simp [mixPathRatioJoint, hp]
  rwa [hfun] at hquot

end RieszChaos.ProofsB.Mixture
