module

public import RieszChaos.ProofsB.GenSupport

/-!
# Generic change-of-measure and Hölder estimates

Reference-law parametric versions of the density-ratio change of measure and
the fixed-time Hölder estimate, extracted from `PathwiseComparisonTransport`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}


lemma measurable_densityRatio_ref {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {W : Phase → ℝ} (hWc : Continuous W)
    (ref : PathLossReference) :
    Measurable (densityRatio S
      (fun t => referenceOneParticleDensity f W N ref t) (f 0) s) := by
  unfold densityRatio jointDensity productDensity
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hfin : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hqs : Measurable (referenceOneParticleDensity f W N ref s) :=
    measurable_referenceOneParticleDensity (hbase.measurable_of_mem hs) hWc
  have hnum : Measurable (fun Z : Config N => ∏ i : Fin N, f 0 ((S (-s) Z) i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hfin.comp ((measurable_pi_apply i).comp (hS.measurable (-s)))
  have hden : Measurable (fun Z : Config N =>
      ∏ i : Fin N, referenceOneParticleDensity f W N ref s (Z i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hqs.comp (measurable_pi_apply i)
  exact hnum.div hden

lemma m3p_particleLaw_eq_withDensity_ref (hbase : PathLossProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {W : Phase → ℝ} (hWc : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) (hN : 2 ≤ N) {ref : PathLossReference} :
    particleLaw S (f 0) s =
      (referenceLaw f W N ref s).withDensity
        (fun Z : Config N => ENNReal.ofReal (densityRatio S (fun t => referenceOneParticleDensity f W N ref t) (f 0) s Z)) := by
  let JOINT : Config N → ℝ := jointDensity S (f 0) s
  let QD : Config N → ℝ :=
    referenceProductDensity f W N ref s
  let ratioR : Config N → ℝ := fun Z => JOINT Z / QD Z
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hfin : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hnn0 : ∀ z : Phase, 0 ≤ f 0 z := fun z =>
    le_of_lt (hbase.positive 0 h0mem z)
  have hqmeas : Measurable
      (referenceOneParticleDensity f W N ref s) :=
    measurable_referenceOneParticleDensity (hbase.measurable_of_mem hs) hWc
  have hqnn : ∀ z : Phase,
      0 ≤ referenceOneParticleDensity f W N ref s z := fun z =>
    referenceOneParticleDensity_nonneg (fun z => le_of_lt (hbase.positive s hs z)) hWnn z
  have hqpos : ∀ z : Phase,
      0 < referenceOneParticleDensity f W N ref s z := by
    intro z
    cases ref with
    | gaussian => exact hbase.positive s hs z
    | mixture =>
        exact referenceOneParticleDensity_pos_mixture hN (hbase.positive s hs) hWnn z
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
      (referenceLaw f W N ref s).withDensity
        (fun Z : Config N => ENNReal.ofReal (ratioR Z)) := by
    rw [particleLaw_eq_withDensity_jointDensity_of_flow hS hfin hnn0 s]
    rw [referenceLaw_eq_withDensity_productDensity (f := f) (W := W)
      (N := N) (ref := ref) (s := s) hqmeas hqnn]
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

lemma m3p_lintegral_change_measure_ref (hbase : PathLossProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {W : Phase → ℝ} (hWc : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) (hN : 2 ≤ N) {ref : PathLossReference}
    {G : Config N → ℝ≥0∞} (hG : Measurable G)
    {h : Config N → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ Z0, G (S s Z0) * h Z0 ∂(initialProductLaw (f 0) N)
      = ∫⁻ z, G z * h (S (-s) z) * ENNReal.ofReal (densityRatio S (fun t => referenceOneParticleDensity f W N ref t) (f 0) s z)
          ∂(referenceLaw f W N ref s) := by
  let μ0 := initialProductLaw (f 0) N
  let Q := referenceLaw f W N ref s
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
  rw [m3p_particleLaw_eq_withDensity_ref hbase hS hs hWc hWnn hN (ref := ref)]
  have hratio : Measurable (fun Z : Config N =>
      ENNReal.ofReal (densityRatio S (fun t => referenceOneParticleDensity f W N ref t) (f 0) s Z)) :=
    ENNReal.measurable_ofReal.comp (measurable_densityRatio_ref hbase hS hs hWc ref)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hratio.aemeasurable hφ.aemeasurable]
  refine lintegral_congr fun z => ?_
  dsimp [φ]
  ring_nf



lemma m3p_holder_fixed_s_gen (hbase : PathLossProfile T f) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference}
    {H : Set (Config N)} (hHmeas : MeasurableSet H)
    {g : Config N → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hgint : Integrable (fun Z => |g Z| ^ (3 / 2 : ℝ))
      (referenceLaw f W N ref s))
    (hgbound : (∫ Z : Config N, |g Z| ^ (3 / 2 : ℝ)
        ∂(referenceLaw f W N ref s)) ≤ β ^ (3 / 2 : ℝ)) :
    (∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
        ENNReal.ofReal (|g (S s Z0)|) ∂(initialProductLaw (f 0) N))
      ≤ ENNReal.ofReal β *
        (∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
          ENNReal.ofReal
            ((pathReferenceRatio S f W ref s Z0) ^ 2)
            ∂(initialProductLaw (f 0) N)) ^ (1 / 3 : ℝ) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  let Q := referenceLaw f W N ref s
  let hH : Config N → ℝ≥0∞ := Set.indicator H (fun _ => 1)
  let R : Config N → ℝ := densityRatio S (fun t => referenceOneParticleDensity f W N ref t) (f 0) s
  let Rpath : Config N → ℝ := fun Z0 =>
    pathReferenceRatio S f W ref s Z0
  let v : Config N → ℝ := fun z => |g z|
  have hHmeas' : Measurable hH := measurable_const.indicator hHmeas
  have hRmeas : Measurable R := measurable_densityRatio_ref hbase hS hs hWc ref
  have hRnn : ∀ z, 0 ≤ R z := by
    intro z
    dsimp [R, densityRatio]
    refine div_nonneg ?_ ?_
    · have hnn0 : ∀ w : Phase, 0 ≤ f 0 w := fun w =>
        le_of_lt (hbase.positive 0 (m3_mem_profile_zero hbase) w)
      exact jointDensity_nonneg (S := S) hnn0 s z
    · exact Finset.prod_nonneg fun i _ =>
        referenceOneParticleDensity_nonneg (fun z => le_of_lt (hbase.positive s hs z)) hWnn (z i)
  -- a.e. measurable representative of `v = |g|` with respect to `Q`
  have hv_aeStrong : AEStronglyMeasurable v Q := by
    have h1 : AEStronglyMeasurable (fun Z : Config N => |g Z| ^ (3 / 2 : ℝ)) Q :=
      hgint.aestronglyMeasurable
    have h2 : AEMeasurable
        (fun Z : Config N => (|g Z| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) Q := by
      exact (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2/3)).measurable.comp_aemeasurable
        h1.aemeasurable
    have hfun : (fun Z : Config N => (|g Z| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) = v := by
      funext Z
      dsimp [v]
      rw [← Real.rpow_mul (abs_nonneg (g Z))]
      norm_num
    rw [hfun] at h2
    exact h2.aestronglyMeasurable
  let w : Config N → ℝ := fun z => |hv_aeStrong.aemeasurable.mk v z|
  have hwmeas : Measurable w :=
    continuous_abs.measurable.comp hv_aeStrong.aemeasurable.measurable_mk
  have hwnn : ∀ z, 0 ≤ w z := fun z => abs_nonneg _
  have hv_ae_w : v =ᵐ[Q] w := by
    filter_upwards [hv_aeStrong.aemeasurable.ae_eq_mk] with z hz
    dsimp [w, v]
    rw [← hz]
    exact (abs_of_nonneg (abs_nonneg (g z))).symm
  -- push the a.e. equality forward along `S s`
  have hFs_ac : particleLaw S (f 0) s ≪ Q := by
    rw [m3p_particleLaw_eq_withDensity_ref hbase hS hs hWc hWnn hN (ref := ref)]
    exact withDensity_absolutelyContinuous Q _
  have hQnull : Q {z | v z ≠ w z} = 0 := ae_iff.mp hv_ae_w
  obtain ⟨Nset, hsubN, hNmeas, hNQ⟩ := exists_measurable_superset_of_null hQnull
  have hFN : particleLaw S (f 0) s Nset = 0 := hFs_ac hNQ
  have hμpre : μ0 (S s ⁻¹' Nset) = 0 := by
    rw [← Measure.map_apply (hS.measurable s) hNmeas]
    exact hFN
  have hpull_ae : (fun Z0 => v (S s Z0)) =ᵐ[μ0] fun Z0 => w (S s Z0) := by
    filter_upwards [compl_mem_ae_iff.mpr hμpre] with Z0 hZ0
    have hz : S s Z0 ∉ Nset := fun h => hZ0 h
    by_contra hne
    exact hz (hsubN hne)
  have hJ_replace : (∫⁻ Z0, hH Z0 * ENNReal.ofReal (v (S s Z0)) ∂μ0)
      = ∫⁻ Z0, hH Z0 * ENNReal.ofReal (w (S s Z0)) ∂μ0 := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpull_ae] with Z0 hZ0
    rw [hZ0]
  -- change of measure at time `s`
  let G : Config N → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  have hGmeas : Measurable G := ENNReal.measurable_ofReal.comp hwmeas
  have hcm := m3p_lintegral_change_measure_ref (hbase := hbase) (hS := hS) (hs := hs)
    hWc hWnn hN (ref := ref)
    (G := G) hGmeas hHmeas'
  have hJ_cm : (∫⁻ Z0, hH Z0 * ENNReal.ofReal (w (S s Z0)) ∂μ0)
      = ∫⁻ z, G z * hH (S (-s) z) * ENNReal.ofReal (R z) ∂Q := by
    have hcomm : (∫⁻ Z0, hH Z0 * ENNReal.ofReal (w (S s Z0)) ∂μ0)
        = ∫⁻ Z0, G (S s Z0) * hH Z0 ∂μ0 := by
      refine lintegral_congr fun Z0 => ?_
      dsimp [G]
      rw [mul_comm]
    rw [hcomm, hcm]
  -- Hölder in probability
  let hsH : Config N → ℝ≥0∞ := fun z => hH (S (-s) z)
  have hhsHmeas : Measurable hsH := hHmeas'.comp (hS.measurable (-s))
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq
    hGmeas.aemeasurable (hhsHmeas.mul (ENNReal.measurable_ofReal.comp hRmeas)).aemeasurable
  have hJ_holder : (∫⁻ Z0, hH Z0 * ENNReal.ofReal (w (S s Z0)) ∂μ0)
      ≤ (∫⁻ z, G z ^ (3 / 2 : ℝ) ∂Q) ^ (2 / 3 : ℝ) *
        (∫⁻ z, (hsH z * ENNReal.ofReal (R z)) ^ (3 : ℝ) ∂Q) ^ (1 / 3 : ℝ) := by
    have hfun : (fun z : Config N => G z * (hsH z * ENNReal.ofReal (R z)))
        = fun z => G z * hH (S (-s) z) * ENNReal.ofReal (R z) := by
      funext z
      ring
    rw [hJ_cm]
    calc ∫⁻ z, G z * hH (S (-s) z) * ENNReal.ofReal (R z) ∂Q
        = ∫⁻ z, G z * (hsH z * ENNReal.ofReal (R z)) ∂Q := by
          refine lintegral_congr fun z => ?_
          dsimp [hsH]
          ring
      _ ≤ (∫⁻ z, G z ^ (3 / 2 : ℝ) ∂Q) ^ (1 / (3 / 2 : ℝ)) *
            (∫⁻ z, (hsH z * ENNReal.ofReal (R z)) ^ (3 : ℝ) ∂Q) ^ (1 / (3 : ℝ)) :=
          hholder
      _ = (∫⁻ z, G z ^ (3 / 2 : ℝ) ∂Q) ^ (2 / 3 : ℝ) *
            (∫⁻ z, (hsH z * ENNReal.ofReal (R z)) ^ (3 : ℝ) ∂Q) ^ (1 / 3 : ℝ) := by
          norm_num
  -- first factor: the truncated `L^{3/2}` bound
  have hv32_eq : (fun z : Config N => v z ^ (3 / 2 : ℝ))
      = fun z => |g z| ^ (3 / 2 : ℝ) := rfl
  have hint_v32 : Integrable (fun z : Config N => v z ^ (3 / 2 : ℝ)) Q := by
    rw [hv32_eq]
    exact hgint
  have hint_w32 : Integrable (fun z : Config N => w z ^ (3 / 2 : ℝ)) Q :=
    hint_v32.congr (by
      filter_upwards [hv_ae_w] with z hz
      rw [hz])
  have hw32_nonneg : ∀ z : Config N, 0 ≤ w z ^ (3 / 2 : ℝ) := fun z =>
    Real.rpow_nonneg (hwnn z) _
  have hG_eq_ofReal : (fun z : Config N => G z ^ (3 / 2 : ℝ))
      = fun z => ENNReal.ofReal (w z ^ (3 / 2 : ℝ)) := by
    funext z
    dsimp [G]
    rw [ENNReal.ofReal_rpow_of_nonneg (hwnn z) (by norm_num)]
  have hfirst_lin : (∫⁻ z, G z ^ (3 / 2 : ℝ) ∂Q)
      = ENNReal.ofReal (∫ z : Config N, w z ^ (3 / 2 : ℝ) ∂Q) := by
    rw [hG_eq_ofReal]
    exact (ofReal_integral_eq_lintegral_ofReal hint_w32
      (Filter.Eventually.of_forall hw32_nonneg)).symm
  have hw32_le : (∫ z : Config N, w z ^ (3 / 2 : ℝ) ∂Q) ≤ β ^ (3 / 2 : ℝ) := by
    have heq : (∫ z : Config N, w z ^ (3 / 2 : ℝ) ∂Q)
        = ∫ z : Config N, |g z| ^ (3 / 2 : ℝ) ∂Q := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae_w] with z hz
      rw [← hz]
    rw [heq]
    exact hgbound
  have hfirst : (∫⁻ z, G z ^ (3 / 2 : ℝ) ∂Q) ^ (2 / 3 : ℝ)
      ≤ ENNReal.ofReal β := by
    rw [hfirst_lin]
    calc (ENNReal.ofReal (∫ z : Config N, w z ^ (3 / 2 : ℝ) ∂Q)) ^ (2 / 3 : ℝ)
        = ENNReal.ofReal ((∫ z : Config N, w z ^ (3 / 2 : ℝ) ∂Q) ^ (2 / 3 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hw32_nonneg) (by norm_num)]
      _ ≤ ENNReal.ofReal β := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (∫ z : Config N, w z ^ (3 / 2 : ℝ) ∂Q) ^ (2 / 3 : ℝ)
              ≤ (β ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
                Real.rpow_le_rpow (integral_nonneg hw32_nonneg) hw32_le (by norm_num)
            _ = β := by
                rw [← Real.rpow_mul hβ]
                norm_num
  -- second factor: reverse change of measure
  have hRpow_meas : Measurable (fun z : Config N => R z ^ 2) :=
    hRmeas.pow measurable_const
  have hsH_pow : ∀ z : Config N, hsH z ^ (3 : ℕ) = hsH z := by
    intro z
    dsimp [hsH, hH, Set.indicator]
    by_cases hz : S (-s) z ∈ H <;> simp [hz]
  have hsecond_eq : (∫⁻ z, (hsH z * ENNReal.ofReal (R z)) ^ (3 : ℝ) ∂Q)
      = ∫⁻ Z0, hH Z0 * ENNReal.ofReal ((Rpath Z0) ^ 2) ∂μ0 := by
    have hpt : ∀ z : Config N, (hsH z * ENNReal.ofReal (R z)) ^ (3 : ℝ)
        = hsH z * ENNReal.ofReal (R z ^ 3) := by
      intro z
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, mul_pow,
        hsH_pow z]
      rw [← ENNReal.ofReal_pow (hRnn z) 3]
    rw [lintegral_congr hpt]
    have hrev := m3p_lintegral_change_measure_ref (hbase := hbase) (hS := hS) (hs := hs)
      hWc hWnn hN (ref := ref)
      (G := fun z : Config N => ENNReal.ofReal (R z ^ 2))
      (hG := ENNReal.measurable_ofReal.comp hRpow_meas) hHmeas'
    have hL : (∫⁻ Z0, ENNReal.ofReal (R (S s Z0) ^ 2) * hH Z0 ∂μ0)
        = ∫⁻ Z0, hH Z0 * ENNReal.ofReal ((Rpath Z0) ^ 2) ∂μ0 := by
      refine lintegral_congr_ae ?_
      have hnull := initialProductLaw_collisionSet_eq_zero_of_profile hbase N
      filter_upwards [compl_mem_ae_iff.mpr hnull] with Z0 hZ0
      have hfree : IsCollisionFree Z0 :=
        (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
      have hRP : Rpath Z0 = R (S s Z0) := by
        dsimp [Rpath, R]
        rw [pathReferenceRatio_eq_densityRatio S f W ref s Z0
          (hS.flow_neg_apply s hfree)]
      rw [hRP, mul_comm]
    have hRpt : ∀ z : Config N,
        ENNReal.ofReal (R z ^ 2) * hsH z * ENNReal.ofReal (R z)
          = hsH z * ENNReal.ofReal (R z ^ 3) := by
      intro z
      have hcube : R z ^ 2 * R z = R z ^ 3 := by ring
      have hmul : ENNReal.ofReal (R z ^ 2) * ENNReal.ofReal (R z)
          = ENNReal.ofReal (R z ^ 3) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg (R z)), hcube]
      calc ENNReal.ofReal (R z ^ 2) * hsH z * ENNReal.ofReal (R z)
          = (ENNReal.ofReal (R z ^ 2) * ENNReal.ofReal (R z)) * hsH z := by ring
        _ = ENNReal.ofReal (R z ^ 3) * hsH z := by rw [hmul]
        _ = hsH z * ENNReal.ofReal (R z ^ 3) := by ring
    calc ∫⁻ z, hsH z * ENNReal.ofReal (R z ^ 3) ∂Q
        = ∫⁻ z, ENNReal.ofReal (R z ^ 2) * hsH z * ENNReal.ofReal (R z) ∂Q :=
            (lintegral_congr hRpt).symm
      _ = ∫⁻ Z0, ENNReal.ofReal (R (S s Z0) ^ 2) * hH Z0 ∂μ0 := hrev.symm
      _ = ∫⁻ Z0, hH Z0 * ENNReal.ofReal (Rpath Z0 ^ 2) ∂μ0 := hL
  -- combine
  have hkey : (∫⁻ Z0, hH Z0 * ENNReal.ofReal (v (S s Z0)) ∂μ0)
      ≤ ENNReal.ofReal β *
        (∫⁻ Z0, hH Z0 * ENNReal.ofReal ((Rpath Z0) ^ 2) ∂μ0) ^ (1 / 3 : ℝ) := by
    rw [hJ_replace]
    refine le_trans hJ_holder ?_
    rw [hsecond_eq]
    exact mul_le_mul_left hfirst _
  simpa [hH, Rpath, v] using hkey

end

end RieszChaos.ProofsB
