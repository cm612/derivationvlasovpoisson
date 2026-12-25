module

public import RieszChaos.ProofsB.M2MixBase

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB.Mixture

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m2mix_pathVN_integral_bound (hbase : PathLossProfile T f) {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t τ γ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {Z0 : Config N} (hfree : IsCollisionFree Z0)
    (hH : pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)) :
    ∫ s in (0 : ℝ)..τ, (pathReferenceRatio S f W .mixture s Z0) ^ 2
      ≤ t * (N : ℝ) ^ (2 * γ) := by
  let R : ℝ → ℝ := fun s => pathReferenceRatio S f W .mixture s Z0
  let I : ℝ → ℝ := fun u => ∫ s in Set.Ioc (0 : ℝ) u, (R s) ^ 2 ∂(volume : Measure ℝ)
  have hRcont : ContinuousOn R (profileTimeInterval T) :=
    continuousOn_pathReferenceRatio_of_profile (ref := .mixture) hbase
      hW.continuous hW.nonneg hN hS hfree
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
  have hVN : pathVN S f W .mixture t Z0 =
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


lemma m2mix_holder_fixed_s (hbase : PathLossProfile T f) {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    {H : Set (Config N)} (hHmeas : MeasurableSet H)
    {g : Config N → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hgint : Integrable (fun Z => |g Z| ^ (3 / 2 : ℝ))
      (referenceLaw f W N .mixture s))
    (hgbound : (∫ Z : Config N, |g Z| ^ (3 / 2 : ℝ)
        ∂(referenceLaw f W N .mixture s)) ≤ β ^ (3 / 2 : ℝ)) :
    (∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
        ENNReal.ofReal (|g (S s Z0)|) ∂(initialProductLaw (f 0) N))
      ≤ ENNReal.ofReal β *
        (∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
          ENNReal.ofReal
            ((pathReferenceRatio S f W .mixture s Z0) ^ 2)
            ∂(initialProductLaw (f 0) N)) ^ (1 / 3 : ℝ) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  let Q := referenceLaw f W N .mixture s
  let hH : Config N → ℝ≥0∞ := Set.indicator H (fun _ => 1)
  let R : Config N → ℝ := mixDensityRatio S f W s
  let Rpath : Config N → ℝ := fun Z0 =>
    pathReferenceRatio S f W .mixture s Z0
  let v : Config N → ℝ := fun z => |g z|
  have hHmeas' : Measurable hH := measurable_const.indicator hHmeas
  have hRmeas : Measurable R := measurable_mixDensityRatio hbase hW hS hs
  have hRnn : ∀ z, 0 ≤ R z := by
    intro z
    dsimp [R, densityRatio]
    refine div_nonneg ?_ ?_
    · have hnn0 : ∀ w : Phase, 0 ≤ f 0 w := fun w =>
        le_of_lt (hbase.positive 0 (m3_mem_profile_zero hbase) w)
      exact jointDensity_nonneg (S := S) hnn0 s z
    · exact Finset.prod_nonneg fun i _ => mixDensity_nonneg hW (fun z => le_of_lt (hbase.positive s hs z)) (z i)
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
    rw [mixture_particleLaw_eq_withDensity hbase hW hN hS hs]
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
  have hcm := mixture_lintegral_change_measure hbase hW hN hS hs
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
    have hrev := mixture_lintegral_change_measure hbase hW hN hS hs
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
        rw [pathReferenceRatio_eq_densityRatio S f W .mixture s Z0
          (hS.flow_neg_apply s hfree)]
        unfold densityRatio jointDensity productDensity
        congr 2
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


end RieszChaos.ProofsB.Mixture
