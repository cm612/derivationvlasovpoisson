module

public import RieszChaos.ProofsB.SoftReverse.SdfjA
public import RieszChaos.ProofsB.SoftReverse.SdtCross

/-! # Fibre bounds for `A_t, B_t` on `μ.prod μ` (prefix `sdfj_`)

Time-Fubini on `[0,t]`, boundedness and measurability of `A_t, B_t`, the single and the cross
fibre bounds (from `sdt_row`, `sdt_row3`, `sdt_cross`), and the elementary bounds
`d (1 + log(1/d)) ≤ 2`, `√d (1 + log(1/d)) ≤ 3`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- Time-Fubini on `[0,t]`: a uniformly bounded family whose `μ`-integrals are at most `c` for every
`r ∈ [0,t]` has `∫_0^t` of its `μ`-integral at most `c t`. -/
lemma sdfj_fub_le {μ : Measure Phase} [IsProbabilityMeasure μ] {H : ℝ → Phase → ℝ} {t B c : ℝ}
    (ht : 0 ≤ t)
    (hH : Measurable (fun q : ℝ × Phase => H (max 0 (min t q.1)) q.2))
    (hB : ∀ r ∈ Icc (0:ℝ) t, ∀ z, |H r z| ≤ B)
    (hc : ∀ r ∈ Icc (0:ℝ) t, ∫ z, H r z ∂μ ≤ c) :
    ∫ z, (∫ r in (0:ℝ)..t, H r z) ∂μ ≤ c * t := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  set Hc : ℝ → Phase → ℝ := fun r z => H (max 0 (min t r)) z with hHc
  have hclamp : ∀ r ∈ Icc (0:ℝ) t, ∀ z, Hc r z = H r z := by
    intro r hr z
    simp only [hHc, min_eq_right hr.2, max_eq_right hr.1]
  have hcl : ∀ r ∈ Icc (0:ℝ) t, ∀ z, |Hc r z| ≤ B := by
    intro r hr z
    have hm : max 0 (min t r) ∈ Icc (0:ℝ) t :=
      ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
    exact hB _ hm z
  have hcl_all : ∀ r : ℝ, ∀ z, |Hc r z| ≤ B := by
    intro r z
    exact hB _ ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩ z
  have hBd : ∀ z, ∫ r in (0:ℝ)..t, H r z = ∫ r in (0:ℝ)..t, Hc r z := by
    intro z
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [Set.uIcc_of_le ht] at hr
    exact (hclamp r hr z).symm
  simp only [hBd]
  have hcm : Measurable (fun q : ℝ × Phase => Hc q.1 q.2) := hH
  have hmeas : Measurable (fun q : Phase × ℝ => Hc q.2 q.1) := hcm.comp measurable_swap
  have hint : Integrable (fun q : Phase × ℝ => Hc q.2 q.1)
      (μ.prod (volume.restrict (Ioc (0:ℝ) t))) :=
    sdfcov_integrable_of_bdd hmeas (fun q => hcl_all q.2 q.1)
  have hI1 : IntegrableOn (fun r => ∫ z, Hc r z ∂μ) (Ioc (0:ℝ) t) :=
    hint.integral_prod_right
  simp only [intervalIntegral.integral_of_le ht]
  rw [integral_integral_swap (f := fun z r => Hc r z) hint]
  calc ∫ r in Ioc (0:ℝ) t, ∫ z, Hc r z ∂μ
      ≤ ∫ _r in Ioc (0:ℝ) t, c := by
        refine setIntegral_mono_on hI1 (integrableOn_const (by simp)) measurableSet_Ioc
          (fun r hr => ?_)
        have hr' : r ∈ Icc (0:ℝ) t := ⟨hr.1.le, hr.2⟩
        have hfun : (fun z => Hc r z) = fun z => H r z := funext fun z => hclamp r hr' z
        simp only [hfun]
        exact hc r hr'
    _ = c * t := by simp [ht, mul_comm]

/-- `d (1 + log(1/d)) ≤ 1`. -/
lemma sdfj_dlog {d : ℝ} (hd : 0 < d) : d * (1 + Real.log (1 / d)) ≤ 1 := by
  have h1 : Real.log (1 / d) ≤ 1 / d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : d * (1 + Real.log (1 / d)) ≤ d * (1 + (1 / d - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd.le
  have h3 : d * (1 + (1 / d - 1)) = 1 := by
    have : (1:ℝ) + (1 / d - 1) = 1 / d := by ring
    rw [this, mul_one_div_cancel hd.ne']
  linarith

/-- `√d (1 + log(1/d)) ≤ 3` for `0 < d ≤ 1`. -/
lemma sdfj_sqlog {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    Real.sqrt d * (1 + Real.log (1 / d)) ≤ 3 := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hss : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
  have hsle : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr hd1
  have hlog : Real.log (1 / d) = 2 * Real.log (1 / Real.sqrt d) := by
    have e : (1 / d) = (1 / Real.sqrt d) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hd.le]
    rw [e, Real.log_pow]
    norm_num
  have hl1 : Real.log (1 / Real.sqrt d) ≤ 1 / Real.sqrt d - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.sqrt d * Real.log (1 / Real.sqrt d) ≤ 1 := by
    have h4 : Real.sqrt d * (1 / Real.sqrt d - 1) = 1 - Real.sqrt d := by
      rw [mul_sub, mul_one_div_cancel hs.ne', mul_one]
    have h5 := mul_le_mul_of_nonneg_left hl1 hs.le
    linarith
  rw [hlog]
  have e2 : Real.sqrt d * (1 + 2 * Real.log (1 / Real.sqrt d)) =
      Real.sqrt d + 2 * (Real.sqrt d * Real.log (1 / Real.sqrt d)) := by ring
  rw [e2]
  linarith

lemma sdfj_A_bdd {T t d : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {K : Pos → Pos} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) (hd : 0 < d)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    sdfj_Bdd (sdfj_A d Φ t) :=
  ⟨sdfj_A_meas hfr hd ht htT, d ^ (-(2:ℝ)) * t,
    fun p => sdfj_time_bound ht (fun r _ => sdfj_E_bound (by norm_num) hd _)⟩

lemma sdfj_B_bdd {T t d : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {K : Pos → Pos} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) (hd : 0 < d)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    sdfj_Bdd (sdfj_B d Φ t) :=
  ⟨sdfj_B_meas hfr hd ht htT, (d * d ^ (-(3:ℝ))) * t, fun p =>
    sdfj_time_bound ht (fun r _ => by
      rw [abs_mul, abs_of_pos hd]
      exact mul_le_mul_of_nonneg_left (sdfj_E_bound (by norm_num) hd _) hd.le)⟩

/-- Single-time fibre bound for `A_t`, integrating over the second mark. -/
lemma sdfj_A_fib (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ z : Phase,
      ∫ z', sdfj_A d Φ t (z, z') ∂(vlasovMeasure g 0) ≤ K * t := by
  obtain ⟨C2, hC2, hrow⟩ := sdt_row 2 (by norm_num) (by norm_num) C
  refine ⟨C2, hC2, ?_⟩
  intro d T χ g Φ hD t ht htT z
  have hd := hD.d_pos
  have hrowS : ∀ r ∈ Icc (0:ℝ) t, ∫ z', sdyE 2 d (sdyX Φ r z z') ∂(vlasovMeasure g 0) ≤ C2 :=
    fun r hr => hrow d T χ g Φ hD r ⟨hr.1, hr.2.trans htT⟩ z
  have hjoint : Measurable (fun q : ℝ × Phase => sdyE 2 d (sdyX Φ (max 0 (min t q.1)) z q.2)) :=
    ((sdfcov_clamp_cont hD.frame 2 hd ht htT).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).measurable
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  exact sdfj_fub_le (μ := vlasovMeasure g 0) (H := fun r z' => sdyE 2 d (sdyX Φ r z z')) ht hjoint
    (fun r _ z' => sdfj_E_bound (by norm_num) hd _) hrowS

/-- Single-time fibre bound for `B_t`, integrating over the second mark. -/
lemma sdfj_B_fib (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ z : Phase,
      ∫ z', sdfj_B d Φ t (z, z') ∂(vlasovMeasure g 0) ≤ K * t := by
  obtain ⟨C3, hC3, hrow⟩ := sdt_row3 C
  refine ⟨2 * C3, by linarith, ?_⟩
  intro d T χ g Φ hD t ht htT z
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hrowS : ∀ r ∈ Icc (0:ℝ) t,
      ∫ z', d * sdyE 3 d (sdyX Φ r z z') ∂(vlasovMeasure g 0) ≤ 2 * C3 := by
    intro r hr
    have h := hrow d T χ g Φ hD r ⟨hr.1, hr.2.trans htT⟩ z
    rw [integral_const_mul]
    have hl := sdfj_dlog hd
    calc d * ∫ z', sdyE 3 d (sdyX Φ r z z') ∂(vlasovMeasure g 0)
        ≤ d * (C3 * (1 + Real.log (1 / d))) := mul_le_mul_of_nonneg_left h hd.le
      _ = C3 * (d * (1 + Real.log (1 / d))) := by ring
      _ ≤ C3 * 1 := mul_le_mul_of_nonneg_left hl hC3
      _ ≤ 2 * C3 := by linarith
  have hjoint : Measurable (fun q : ℝ × Phase =>
      d * sdyE 3 d (sdyX Φ (max 0 (min t q.1)) z q.2)) :=
    (((sdfcov_clamp_cont hD.frame 3 hd ht htT).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).const_mul d).measurable
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  exact sdfj_fub_le (μ := vlasovMeasure g 0) (H := fun r z' => d * sdyE 3 d (sdyX Φ r z z')) ht hjoint
    (fun r _ z' => by
      rw [abs_mul, abs_of_pos hd]
      exact mul_le_mul_of_nonneg_left (sdfj_E_bound (by norm_num) hd _) hd.le) hrowS

end RieszChaos.ProofsB
