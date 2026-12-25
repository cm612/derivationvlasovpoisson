module

public import RieszChaos.ProofsB.PathwiseComparisonMeasure

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m3p_configLpNorm_nonneg {N : ℕ} (μ : Measure (Config N)) (p : ℝ)
    (g : Config N → ℝ) : 0 ≤ configLpNorm μ p g := by
  unfold configLpNorm
  exact Real.rpow_nonneg
    (integral_nonneg fun Z => Real.rpow_nonneg (abs_nonneg (g Z)) p) _

lemma m3p_configLpNorm_rpow_eq {N : ℕ} (μ : Measure (Config N)) {p : ℝ} (hp : 0 < p)
    (g : Config N → ℝ) :
    (configLpNorm μ p g) ^ p = ∫ Z : Config N, |g Z| ^ p ∂μ := by
  unfold configLpNorm
  have hA : 0 ≤ ∫ Z : Config N, |g Z| ^ p ∂μ :=
    integral_nonneg fun Z => Real.rpow_nonneg (abs_nonneg (g Z)) p
  rw [← Real.rpow_mul hA]
  rw [one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- The fixed-time Hölder estimate: a nonnegative test function `g` with
truncated `L^{3/2}(Q_s)` second-moment bound `β` has its `H`-weighted first
moment along the flow bounded by `β` times the cube root of the `H`-weighted
second moment of the likelihood ratio. -/
lemma m3p_holder_fixed_s (hbase : PathLossProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    {H : Set (Config N)} (hHmeas : MeasurableSet H)
    {g : Config N → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hgint : Integrable (fun Z => |g Z| ^ (3 / 2 : ℝ))
      (referenceLaw f (fun _ => 0) N .gaussian s))
    (hgbound : (∫ Z : Config N, |g Z| ^ (3 / 2 : ℝ)
        ∂(referenceLaw f (fun _ => 0) N .gaussian s)) ≤ β ^ (3 / 2 : ℝ)) :
    (∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
        ENNReal.ofReal (|g (S s Z0)|) ∂(initialProductLaw (f 0) N))
      ≤ ENNReal.ofReal β *
        (∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
          ENNReal.ofReal
            ((pathReferenceRatio S f (fun _ => 0) .gaussian s Z0) ^ 2)
            ∂(initialProductLaw (f 0) N)) ^ (1 / 3 : ℝ) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  let Q := referenceLaw f (fun _ => 0) N .gaussian s
  let hH : Config N → ℝ≥0∞ := Set.indicator H (fun _ => 1)
  let R : Config N → ℝ := densityRatio S f (f 0) s
  let Rpath : Config N → ℝ := fun Z0 =>
    pathReferenceRatio S f (fun _ => 0) .gaussian s Z0
  let v : Config N → ℝ := fun z => |g z|
  have hHmeas' : Measurable hH := measurable_const.indicator hHmeas
  have hRmeas : Measurable R := m3p_measurable_densityRatio hbase hS hs
  have hRnn : ∀ z, 0 ≤ R z := by
    intro z
    dsimp [R, densityRatio]
    refine div_nonneg ?_ ?_
    · have hnn0 : ∀ w : Phase, 0 ≤ f 0 w := fun w =>
        le_of_lt (hbase.positive 0 (m3_mem_profile_zero hbase) w)
      exact jointDensity_nonneg (S := S) hnn0 s z
    · exact Finset.prod_nonneg fun i _ => le_of_lt (hbase.positive s hs (z i))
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
    rw [m3p_particleLaw_eq_withDensity hbase hS hs]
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
  have hcm := m3p_lintegral_change_measure (hbase := hbase) (hS := hS) (hs := hs)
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
    have hrev := m3p_lintegral_change_measure (hbase := hbase) (hS := hS) (hs := hs)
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
        rw [pathReferenceRatio_eq_densityRatio S f (fun _ => 0) .gaussian s Z0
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


section JointMeasurabilityAlongFlow

variable {T : ℝ} {f : ℝ → Phase → ℝ}
variable {Φ : ℝ → ℝ → Phase → Phase}

noncomputable def m3pDerivAbsJoint {N : ℕ}
    (T : ℝ) (S : ℝ → Config N → Config N) (Φ : ℝ → ℝ → Phase → Phase)
    (a : ℝ → Phase → ℝ) (τ : ℝ) (p : ℝ × Config N) : ℝ := by
  classical
  exact if p.2 ∈ collisionSet N then (0 : ℝ)
    else if p.1 ∈ Set.Ioc 0 τ then
      |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) p.1 (S p.1 p.2)|
    else 0

noncomputable def m3pTruncAbsJoint {N : ℕ}
    (T : ℝ) (S : ℝ → Config N → Config N) (Φ : ℝ → ℝ → Phase → Phase)
    (a : ℝ → Phase → ℝ) (m : ℕ) (τ : ℝ) (p : ℝ × Config N) : ℝ := by
  classical
  exact if p.2 ∈ collisionSet N then (0 : ℝ)
    else if p.1 ∈ Set.Ioc 0 τ then
      |pathLossTruncatedTransportField T S Φ a m p.1 (S p.1 p.2)|
    else 0

lemma m3p_measurable_deriv_fieldObs_along_flow
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a) :
    Measurable (m3pDerivAbsJoint (N := N) T S Φ a τ) := by
  classical
  let Fj : ℝ × Config N → ℝ := m3pFieldObsJoint (T := T) (Φ := Φ) S a
  have hFj : Measurable Fj := m3p_measurable_fieldObs_joint hbase hframe hS ha
  let hn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hhn_pos : ∀ n : ℕ, 0 < hn n := by
    intro n; dsimp [hn]; positivity
  have hhn_le : ∀ n : ℕ, hn n ≤ 1 / 2 := by
    intro n
    dsimp [hn]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hhn_nonzero : ∀ n : ℕ, hn n ≠ 0 := fun n => (hhn_pos n).ne'
  have hhn_tendsto : Tendsto hn atTop (𝓝 0) := by
    have hlow : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hup : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup ?_ ?_
    · intro n; dsimp [hn]; positivity
    · intro n
      have hle : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
      exact one_div_le_one_div_of_le (by positivity) hle
  let Dq : ℕ → ℝ × Config N → ℝ := fun n p =>
    if p.2 ∈ collisionSet N then 0
    else if p.1 ∈ Set.Ioc 0 τ then
      (Fj (p.1 + hn n, p.2) - Fj (p.1, p.2)) / hn n
    else 0
  have hDq_meas : ∀ n : ℕ, Measurable (Dq n) := by
    intro n
    have hcoll : MeasurableSet {p : ℝ × Config N | p.2 ∈ collisionSet N} :=
      MeasurableSet.preimage (pathLoss_measurableSet_collisionSet N) measurable_snd
    have hIoc : MeasurableSet {p : ℝ × Config N | p.1 ∈ Set.Ioc 0 τ} :=
      MeasurableSet.preimage measurableSet_Ioc measurable_fst
    have hshift : Measurable (fun p : ℝ × Config N => (p.1 + hn n, p.2)) :=
      Measurable.prodMk (measurable_fst.add measurable_const) measurable_snd
    have hF1 : Measurable (fun p : ℝ × Config N => Fj (p.1 + hn n, p.2)) :=
      hFj.comp hshift
    have hF2 : Measurable (fun p : ℝ × Config N => Fj (p.1, p.2)) :=
      hFj.comp (Measurable.prodMk measurable_fst measurable_snd)
    have hquot : Measurable (fun p : ℝ × Config N =>
        (Fj (p.1 + hn n, p.2) - Fj (p.1, p.2)) / hn n) :=
      (hF1.sub hF2).div measurable_const
    have hinner : Measurable (fun p : ℝ × Config N =>
        if p.1 ∈ Set.Ioc 0 τ then
          (Fj (p.1 + hn n, p.2) - Fj (p.1, p.2)) / hn n
        else 0) :=
      Measurable.ite hIoc hquot measurable_const
    exact Measurable.ite hcoll measurable_const hinner
  let Dlim : ℝ × Config N → ℝ := m3pDerivAbsJoint (N := N) T S Φ a τ
  have hconv : ∀ p : ℝ × Config N,
      Tendsto (fun n : ℕ => |Dq n p|) atTop (𝓝 (Dlim p)) := by
    intro p
    by_cases hcoll : p.2 ∈ collisionSet N
    · have hzero : ∀ n : ℕ, |Dq n p| = 0 := by
        intro n
        have h0 : Dq n p = 0 := by
          dsimp [Dq]; rw [if_pos hcoll]
        rw [h0, abs_zero]
      have hlim0 : Dlim p = 0 := by
        dsimp [Dlim, m3pDerivAbsJoint]; rw [if_pos hcoll]
      rw [hlim0]
      have hfun : (fun n : ℕ => |Dq n p|) = fun _ => (0 : ℝ) := by
        funext n; exact hzero n
      rw [hfun]
      exact tendsto_const_nhds
    · by_cases hIoc : p.1 ∈ Set.Ioc 0 τ
      · have hfree : IsCollisionFree p.2 :=
          (isCollisionFree_iff_not_mem_collisionSet p.2).mpr hcoll
        have hs0 : 0 < p.1 := hIoc.1
        have hsT : p.1 ≤ T := le_trans hIoc.2 hτT
        have hderiv := m3_pathLossFieldObservable_hasDerivAt hbase hframe hS hfree ha hs0 hsT
        have hslope := hderiv.tendsto_slope_zero
        have hFn : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
            Fj (p.1 + t, p.2) = pathLossFieldObservable Φ a (p.1 + t) (S (p.1 + t) p.2) := by
          intro t ht0 htle
          have hmem : p.1 + t ∈ Set.Ioc 0 (T + 1) := by
            refine ⟨by linarith, by linarith [hIoc.2, hτT, htle]⟩
          dsimp [Fj, m3pFieldObsJoint]
          rw [if_pos hmem]
          congr 1
          dsimp [m3pFlowMod]
          rw [if_neg hcoll]
        have hF0 : Fj (p.1, p.2) =
            pathLossFieldObservable Φ a p.1 (S p.1 p.2) := by
          have hmem : p.1 ∈ Set.Ioc 0 (T + 1) := by
            refine ⟨hIoc.1, by linarith [hIoc.2, hτT, hbase.hT]⟩
          dsimp [Fj, m3pFieldObsJoint]
          rw [if_pos hmem]
          congr 1
          dsimp [m3pFlowMod]
          rw [if_neg hcoll]
        have hDq_eq_slope : ∀ n : ℕ, Dq n p =
            (fun t : ℝ => t⁻¹ • (pathLossFieldObservable Φ a (p.1 + t)
                (S (p.1 + t) p.2) - pathLossFieldObservable Φ a p.1 (S p.1 p.2))) (hn n) := by
          intro n
          have hDq_val : Dq n p =
              (Fj (p.1 + hn n, p.2) - Fj (p.1, p.2)) / hn n := by
            dsimp [Dq]
            rw [if_neg hcoll, if_pos hIoc]
          rw [hDq_val, hFn (hn n) (hhn_pos n) (hhn_le n), hF0]
          simp [smul_eq_mul, div_eq_inv_mul]
        have hlim1 : Tendsto (fun n : ℕ =>
            (fun t : ℝ => t⁻¹ • (pathLossFieldObservable Φ a (p.1 + t)
              (S (p.1 + t) p.2) - pathLossFieldObservable Φ a p.1 (S p.1 p.2))) (hn n))
            atTop (𝓝 (pathLossTransportDerivative T S (pathLossFieldObservable Φ a)
              p.1 (S p.1 p.2))) := by
          have hmem_nhds : Tendsto hn atTop (𝓝[≠] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨hhn_tendsto, ?_⟩
            filter_upwards with n using hhn_nonzero n
          exact hslope.comp hmem_nhds
        have hlimabs : Tendsto (fun n : ℕ => |Dq n p|) atTop
            (𝓝 |pathLossTransportDerivative T S (pathLossFieldObservable Φ a)
              p.1 (S p.1 p.2)|) := by
          have := hlim1.abs
          simpa [hDq_eq_slope] using this
        have hDlim_val : Dlim p =
            |pathLossTransportDerivative T S (pathLossFieldObservable Φ a)
              p.1 (S p.1 p.2)| := by
          dsimp [Dlim, m3pDerivAbsJoint]
          rw [if_neg hcoll, if_pos hIoc]
        rw [hDlim_val]
        exact hlimabs
      · have hzero : ∀ n : ℕ, |Dq n p| = 0 := by
          intro n
          have h0 : Dq n p = 0 := by
            dsimp [Dq]; rw [if_neg hcoll, if_neg hIoc]
          rw [h0, abs_zero]
        have hlim0 : Dlim p = 0 := by
          dsimp [Dlim, m3pDerivAbsJoint]
          rw [if_neg hcoll, if_neg hIoc]
        rw [hlim0]
        have hfun : (fun n : ℕ => |Dq n p|) = fun _ => (0 : ℝ) := by
          funext n; exact hzero n
        rw [hfun]
        exact tendsto_const_nhds
  have hDlim_meas : Measurable Dlim := by
    have hstep : ∀ n : ℕ, Measurable (fun p : ℝ × Config N => |Dq n p|) :=
      fun n => continuous_abs.measurable.comp (hDq_meas n)
    have hlim : Tendsto (fun n : ℕ => fun p : ℝ × Config N => |Dq n p|) atTop (𝓝 Dlim) := by
      rw [tendsto_pi_nhds]
      intro p
      exact hconv p
    exact measurable_of_tendsto_metrizable hstep hlim
  exact hDlim_meas

lemma m3p_measurable_truncatedField_along_flow
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a) {m : ℕ} :
    Measurable (m3pTruncAbsJoint (N := N) T S Φ a m τ) := by
  classical
  let Dlim : ℝ × Config N → ℝ := m3pDerivAbsJoint (N := N) T S Φ a τ
  have hDlim : Measurable Dlim :=
    m3p_measurable_deriv_fieldObs_along_flow hbase hframe hS hτ0 hτT ha
  have hT0 : 0 ≤ T := le_of_lt hbase.hT
  have hSjoint : Measurable (m3pSJoint (T := T) S) := m3p_measurable_SJoint hS hT0
  have hsepMeas : MeasurableSet {Z : Config N |
      minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) Z} :=
    m16T2_measurableSet_minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ)))
  let E : Set (ℝ × Config N) :=
    {p | p.2 ∉ collisionSet N} ∩ {p | p.1 ∈ Set.Ioc 0 τ} ∩
      {p | minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (m3pSJoint (T := T) S p)}
  have hcoll : MeasurableSet {p : ℝ × Config N | p.2 ∈ collisionSet N} :=
    MeasurableSet.preimage (pathLoss_measurableSet_collisionSet N) measurable_snd
  have hIoc : MeasurableSet {p : ℝ × Config N | p.1 ∈ Set.Ioc 0 τ} :=
    MeasurableSet.preimage measurableSet_Ioc measurable_fst
  have hE : MeasurableSet E := by
    refine (hcoll.compl.inter hIoc).inter ?_
    exact MeasurableSet.preimage hsepMeas hSjoint
  have hEq : m3pTruncAbsJoint (N := N) T S Φ a m τ = E.indicator Dlim := by
    funext p
    by_cases hcollp : p.2 ∈ collisionSet N
    · have hnotE : p ∉ E := fun hp => hp.1.1 hcollp
      have htrunc0 : m3pTruncAbsJoint (N := N) T S Φ a m τ p = 0 := by
        dsimp [m3pTruncAbsJoint]; rw [if_pos hcollp]
      rw [htrunc0, Set.indicator_of_notMem hnotE]
    · by_cases hIocp : p.1 ∈ Set.Ioc 0 τ
      · have hSval : m3pSJoint (T := T) S p = S p.1 p.2 := by
          have hmem : p.1 ∈ Set.Ioc 0 (T + 1) := by
            refine ⟨hIocp.1, by linarith [hIocp.2, hτT, hbase.hT]⟩
          dsimp [m3pSJoint, m3pFlowMod]
          rw [if_pos hmem]
          rw [if_neg hcollp]
        by_cases hsep : minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S p.1 p.2)
        · have hpE : p ∈ E := by
            refine ⟨⟨hcollp, hIocp⟩, ?_⟩
            show minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (m3pSJoint (T := T) S p)
            rw [hSval]
            exact hsep
          have htrunc : pathLossTruncatedTransportField T S Φ a m p.1 (S p.1 p.2)
              = pathLossTransportDerivative T S (pathLossFieldObservable Φ a) p.1 (S p.1 p.2) := by
            unfold pathLossTruncatedTransportField
            rw [if_pos hsep]
          have hL : m3pTruncAbsJoint (N := N) T S Φ a m τ p =
              |pathLossTransportDerivative T S (pathLossFieldObservable Φ a)
                p.1 (S p.1 p.2)| := by
            dsimp [m3pTruncAbsJoint]
            rw [if_neg hcollp, if_pos hIocp, htrunc]
          have hR : Dlim p =
              |pathLossTransportDerivative T S (pathLossFieldObservable Φ a)
                p.1 (S p.1 p.2)| := by
            dsimp [Dlim, m3pDerivAbsJoint]
            rw [if_neg hcollp, if_pos hIocp]
          rw [hL, Set.indicator_of_mem hpE]
          exact hR.symm
        · have hnotE : p ∉ E := by
            intro hp
            have h2 : minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ)))
                (m3pSJoint (T := T) S p) := hp.2
            rw [hSval] at h2
            exact hsep h2
          have htrunc : pathLossTruncatedTransportField T S Φ a m p.1 (S p.1 p.2) = 0 := by
            unfold pathLossTruncatedTransportField
            rw [if_neg hsep]
          have hL : m3pTruncAbsJoint (N := N) T S Φ a m τ p = 0 := by
            dsimp [m3pTruncAbsJoint]
            rw [if_neg hcollp, if_pos hIocp, htrunc, abs_zero]
          rw [hL, Set.indicator_of_notMem hnotE]
      · have hnotE : p ∉ E := fun hp => hIocp hp.1.2
        have hL : m3pTruncAbsJoint (N := N) T S Φ a m τ p = 0 := by
          dsimp [m3pTruncAbsJoint]
          rw [if_neg hcollp, if_neg hIocp]
        rw [hL, Set.indicator_of_notMem hnotE]
  rw [hEq]
  exact hDlim.indicator hE

end JointMeasurabilityAlongFlow

end RieszChaos.ProofsB
