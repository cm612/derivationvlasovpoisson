module

public import ChaosF.Final.Proofs.SgfK
public import ChaosF.Final.Proofs.SgfB
public import ChaosF.Setting.Basic

/-! # Part B (sgf), phase-level helpers for `sgf_phase` (density of `g` w.r.t. `f dz`).
Kernel integrability and measurability (vector kernel `K = coulombKernel 1`), the density identities
`int G dg = int (s f) G dz` with `s = dg/dnu`, `nu = f dz`, the spatial density of the first marginal,
and two real-analysis inequalities (Cauchy-Schwarz in discriminant form, weighted AM-GM). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

/-- The reference measure `f dz` on the phase space. -/
noncomputable def sgpNu (f : Phase → ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

lemma sgp_Km (x : Pos) : Measurable (fun y : Pos => CoulombCutoff.coulombKernel 1 (x - y)) := by
  have h1 : Measurable (fun y : Pos => x - y) := measurable_const.sub measurable_id
  have h2 : Measurable (fun y : Pos => ‖x - y‖) := h1.norm
  have h3 : Measurable (fun y : Pos => 1 * (‖x - y‖ ^ 3)⁻¹) := ((h2.pow_const 3).inv).const_mul 1
  unfold CoulombCutoff.coulombKernel
  exact h3.smul h1

lemma sgp_kmeasV : Measurable (fun p : Pos × Pos => CoulombCutoff.coulombKernel 1 (p.1 - p.2)) := by
  have h1 : Measurable (fun p : Pos × Pos => p.1 - p.2) := measurable_fst.sub measurable_snd
  have h3 : Measurable (fun p : Pos × Pos => 1 * (‖p.1 - p.2‖ ^ 3)⁻¹) :=
    ((h1.norm.pow_const 3).inv).const_mul 1
  unfold CoulombCutoff.coulombKernel
  exact h3.smul h1

/-- Integrability of `y ↦ |K(x-y)| w(y)` for `0 <= w <= M` a.e., `w` integrable. -/
lemma sgp_kint_ae (x : Pos) (w : Pos → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w) (M : ℝ)
    (hwM : ∀ᵐ y ∂(volume : Measure Pos), w y ≤ M) :
    Integrable (fun y => ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y) := by
  have hK : Measurable (fun y : Pos => ‖CoulombCutoff.coulombKernel 1 (x - y)‖) := by
    simp_rw [flx_kernel_norm]
    exact ((measurable_const.sub measurable_id).norm.pow_const 2).inv
  have hsym : (fun y => flx_G 1 (x - y)) = fun y => flx_G 1 (y - x) :=
    funext fun y => by unfold flx_G; rw [norm_sub_rev x y]
  have hint_i : Integrable (fun y => flx_G 1 (x - y)) := by
    rw [hsym]; exact Integrable.comp_sub_right (flx_G_integrable 1) x
  have hsum : Integrable (fun y => M * flx_G 1 (x - y) + (1 : ℝ)⁻¹ ^ 2 * w y) :=
    (hint_i.const_mul M).add (hwi.const_mul _)
  refine Integrable.mono' hsum (hK.aestronglyMeasurable.mul hwi.aestronglyMeasurable) ?_
  filter_upwards [hwM] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw0 y))]
  exact flx_pointwise 1 M (w y) one_pos (x - y) (hw0 y) hy

/-- Integrability of `y ↦ c(y) K(x-y)` (vector valued) for `0 <= c <= M` a.e., `c` integrable. -/
lemma sgp_smul_ae (x : Pos) (c : Pos → ℝ) (hc0 : ∀ y, 0 ≤ c y) (hci : Integrable c) (M : ℝ)
    (hcM : ∀ᵐ y ∂(volume : Measure Pos), c y ≤ M) :
    Integrable (fun y => c y • CoulombCutoff.coulombKernel 1 (x - y)) := by
  refine Integrable.mono' (sgp_kint_ae x c hc0 hci M hcM)
    (hci.aestronglyMeasurable.smul (sgp_Km x).aestronglyMeasurable) ?_
  refine ae_of_all _ fun y => ?_
  rw [norm_smul, Real.norm_of_nonneg (hc0 y)]
  exact le_of_eq (mul_comm _ _)

lemma sgp_fst_withDensity (g : Pos × Pos → ℝ≥0∞) (hg : Measurable g) :
    (volume.withDensity g).map Prod.fst = volume.withDensity (fun x : Pos => ∫⁻ v, g (x, v)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs), Measure.volume_eq_prod,
    lintegral_prod _ (hg.indicator (measurable_fst hs)).aemeasurable]
  rw [← lintegral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · simp [hx, Set.indicator]
  · simp [hx, Set.indicator]

/-- `dg/dnu < infinity` `volume`-a.e. when `g` has a density wrt `f dz` and `f > 0`. -/
lemma sgp_rn_ne_top (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)] (hf : Measurable f) (hfpos : ∀ z, 0 < f z) :
    ∀ᵐ z ∂(volume : Measure Phase), g.rnDeriv (sgpNu f) z ≠ ⊤ := by
  have h := Measure.rnDeriv_lt_top g (sgpNu f)
  unfold sgpNu at h
  rw [ae_withDensity_iff (f := fun z => ENNReal.ofReal (f z)) (ENNReal.measurable_ofReal.comp hf)] at h
  filter_upwards [h] with z hz
  exact (hz (ENNReal.ofReal_pos.2 (hfpos z)).ne').ne

/-- `int G dg = int (s f) G dz` where `s = dg/d(f dz)`. -/
lemma sgp_int_dg (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)] (hf : Measurable f)
    (hfpos : ∀ z, 0 < f z) (hac : g ≪ sgpNu f) (G : Phase → ℝ) :
    ∫ z, G z ∂g = ∫ z, ((g.rnDeriv (sgpNu f) z).toReal * f z) * G z := by
  have hfm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf
  have h1 := integral_withDensity_eq_integral_toReal_smul (μ := sgpNu f)
    (Measure.measurable_rnDeriv g (sgpNu f)) (Measure.rnDeriv_lt_top g (sgpNu f)) G
  rw [Measure.withDensity_rnDeriv_eq g (sgpNu f) hac] at h1
  rw [h1]
  have h2 : ∫ x, (g.rnDeriv (sgpNu f) x).toReal • G x ∂(sgpNu f) =
      ∫ x, (ENNReal.ofReal (f x)).toReal • ((g.rnDeriv (sgpNu f) x).toReal • G x) ∂volume :=
    integral_withDensity_eq_integral_toReal_smul hfm (ae_of_all _ fun z => ENNReal.ofReal_lt_top) _
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hfpos z).le, smul_eq_mul]
  ring

/-- `int G dnu = int f G dz`. -/
lemma sgp_int_nu (f : Phase → ℝ) (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (G : Phase → ℝ) :
    ∫ z, G z ∂(sgpNu f) = ∫ z, f z * G z := by
  have hfm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf
  unfold sgpNu
  rw [integral_withDensity_eq_integral_toReal_smul hfm (ae_of_all _ fun z => ENNReal.ofReal_lt_top) G]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hfpos z).le, smul_eq_mul]

/-- `s f` is integrable on the phase space. -/
lemma sgp_Sf_int (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)] (hf : Measurable f)
    (hfpos : ∀ z, 0 < f z) :
    Integrable (fun z => (g.rnDeriv (sgpNu f) z).toReal * f z) volume := by
  have hfm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf
  have hrn : Measurable (g.rnDeriv (sgpNu f)) := Measure.measurable_rnDeriv g _
  have e : ∫⁻ z, g.rnDeriv (sgpNu f) z ∂(sgpNu f) = ∫⁻ z, ENNReal.ofReal (f z) * g.rnDeriv (sgpNu f) z ∂volume :=
    lintegral_withDensity_eq_lintegral_mul volume hfm hrn
  have hle : ∫⁻ z, g.rnDeriv (sgpNu f) z ∂(sgpNu f) ≤ g Set.univ := Measure.lintegral_rnDeriv_le
  have hl : ∫⁻ z, g.rnDeriv (sgpNu f) z * ENNReal.ofReal (f z) ∂volume ≠ ⊤ := by
    have h2 : ∫⁻ z, g.rnDeriv (sgpNu f) z * ENNReal.ofReal (f z) ∂volume =
        ∫⁻ z, ENNReal.ofReal (f z) * g.rnDeriv (sgpNu f) z ∂volume :=
      lintegral_congr fun z => mul_comm _ _
    rw [h2, ← e]
    exact ne_top_of_le_ne_top (measure_ne_top g _) hle
  refine (integrable_toReal_of_lintegral_ne_top (hrn.mul hfm).aemeasurable hl).congr
    (ae_of_all _ fun z => ?_)
  simp only [Pi.mul_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hfpos z).le]

/-- The spatial density of the first marginal, a.e., is the integral of `s f` over the fibre. -/
lemma sgp_marg (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)] (hf : Measurable f)
    (hfpos : ∀ z, 0 < f z) (hac : g ≪ sgpNu f) :
    ∀ᵐ y ∂(volume : Measure Pos),
      ((g.map Prod.fst).rnDeriv volume y).toReal = ∫ v, (g.rnDeriv (sgpNu f) (y, v)).toReal * f (y, v) := by
  have hfm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf
  have hrn : Measurable (g.rnDeriv (sgpNu f)) := Measure.measurable_rnDeriv g _
  have hG : g = volume.withDensity ((fun z => ENNReal.ofReal (f z)) * g.rnDeriv (sgpNu f)) :=
    (Measure.withDensity_rnDeriv_eq g (sgpNu f) hac).symm.trans (withDensity_mul volume hfm hrn).symm
  have hmap : g.map Prod.fst = volume.withDensity
      (fun y : Pos => ∫⁻ v, ((fun z => ENNReal.ofReal (f z)) * g.rnDeriv (sgpNu f)) (y, v)) := by
    conv_lhs => rw [hG]
    exact sgp_fst_withDensity _ (hfm.mul hrn)
  have hH : Measurable (fun y : Pos => ∫⁻ v, ((fun z => ENNReal.ofReal (f z)) * g.rnDeriv (sgpNu f)) (y, v)) :=
    (hfm.mul hrn).lintegral_prod_right'
  have hrnd : (g.map Prod.fst).rnDeriv volume =ᵐ[volume]
      (fun y : Pos => ∫⁻ v, ((fun z => ENNReal.ofReal (f z)) * g.rnDeriv (sgpNu f)) (y, v)) := by
    rw [hmap]; exact Measure.rnDeriv_withDensity volume hH
  have hae := Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
    (p := fun z => g.rnDeriv (sgpNu f) z ≠ ⊤)
    (by rw [← Measure.volume_eq_prod]; exact sgp_rn_ne_top g f hf hfpos)
  filter_upwards [hrnd, hae] with y hy hy2
  rw [hy, integral_eq_lintegral_of_nonneg_ae (f := fun v => (g.rnDeriv (sgpNu f) (y, v)).toReal * f (y, v))
      (ae_of_all _ fun v => mul_nonneg ENNReal.toReal_nonneg (hfpos _).le)
      (((hrn.comp measurable_prodMk_left).ennreal_toReal.mul
        (hf.comp measurable_prodMk_left)).aestronglyMeasurable)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hy2] with v hv
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv, mul_comm]

/-- An integrable-type bound on the real integral of a nonnegative function from a lintegral bound. -/
lemma sgp_int_le_of_lint {h : Phase → ℝ} (h0 : ∀ z, 0 ≤ h z) (hm : Measurable h) (μ : Measure Phase)
    {c : ℝ} (hc : 0 ≤ c) (hl : ∫⁻ z, ENNReal.ofReal (h z) ∂μ ≤ ENNReal.ofReal c) : ∫ z, h z ∂μ ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hc hl

/-- Entropy bound for the excess: `int f * (s 1{s>2}) dz <= 6 D`. -/
lemma sgp_excess_le (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) (hf : Measurable f)
    (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) {D : ℝ} (hD : 0 < D)
    (hKL : klDiv g (sgpNu f) ≤ ENNReal.ofReal D) :
    ∫ z, f z * (if 2 < (g.rnDeriv (sgpNu f) z).toReal then (g.rnDeriv (sgpNu f) z).toReal else 0) ≤ 6 * D := by
  haveI : IsFiniteMeasure (sgpNu f) := isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  have hac : g ≪ sgpNu f := (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL)).1
  have hS : MeasurableSet {z | 2 < (g.rnDeriv (sgpNu f) z).toReal} :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv g (sgpNu f)).ennreal_toReal
  have hb := sgf_ent_gt hac hKL
  have hI : ∫⁻ z, ENNReal.ofReal (if 2 < (g.rnDeriv (sgpNu f) z).toReal then (g.rnDeriv (sgpNu f) z).toReal else 0)
      ∂(sgpNu f) ≤ ENNReal.ofReal (6 * D) := by
    have e : (fun z => ENNReal.ofReal (if 2 < (g.rnDeriv (sgpNu f) z).toReal then
        (g.rnDeriv (sgpNu f) z).toReal else 0)) =
        {z | 2 < (g.rnDeriv (sgpNu f) z).toReal}.indicator (fun z => ENNReal.ofReal (g.rnDeriv (sgpNu f) z).toReal) := by
      funext z
      by_cases h : 2 < (g.rnDeriv (sgpNu f) z).toReal <;> simp [h, Set.indicator]
    rw [e, lintegral_indicator hS]
    refine hb.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hnn : ∀ z, 0 ≤ (if 2 < (g.rnDeriv (sgpNu f) z).toReal then (g.rnDeriv (sgpNu f) z).toReal else 0) := by
    intro z; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hm : Measurable (fun z => (if 2 < (g.rnDeriv (sgpNu f) z).toReal then
      (g.rnDeriv (sgpNu f) z).toReal else 0)) :=
    Measurable.ite hS (Measure.measurable_rnDeriv g (sgpNu f)).ennreal_toReal measurable_const
  have := sgp_int_le_of_lint hnn hm (sgpNu f) (c := 6 * D) (by linarith) hI
  rw [sgp_int_nu f hf hfpos] at this
  exact this

/-- Entropy bound for the small-density part: `int f * (s-1)^2 1{s<=2} dz <= 6 D`. -/
lemma sgp_small_le (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) (hf : Measurable f)
    (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) {D : ℝ} (hD : 0 < D)
    (hKL : klDiv g (sgpNu f) ≤ ENNReal.ofReal D) :
    ∫ z, f z * (if (g.rnDeriv (sgpNu f) z).toReal ≤ 2 then ((g.rnDeriv (sgpNu f) z).toReal - 1) ^ 2 else 0)
      ≤ 6 * D := by
  have hac : g ≪ sgpNu f := (klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL)).1
  haveI : IsFiniteMeasure (sgpNu f) := isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  have hS : MeasurableSet {z | (g.rnDeriv (sgpNu f) z).toReal ≤ 2} :=
    measurableSet_le (Measure.measurable_rnDeriv g (sgpNu f)).ennreal_toReal measurable_const
  have hb := sgf_ent_le hac hKL
  have hI : ∫⁻ z, ENNReal.ofReal (if (g.rnDeriv (sgpNu f) z).toReal ≤ 2 then
      ((g.rnDeriv (sgpNu f) z).toReal - 1) ^ 2 else 0) ∂(sgpNu f) ≤ ENNReal.ofReal (6 * D) := by
    have e : (fun z => ENNReal.ofReal (if (g.rnDeriv (sgpNu f) z).toReal ≤ 2 then
        ((g.rnDeriv (sgpNu f) z).toReal - 1) ^ 2 else 0)) =
        {z | (g.rnDeriv (sgpNu f) z).toReal ≤ 2}.indicator
          (fun z => ENNReal.ofReal (((g.rnDeriv (sgpNu f) z).toReal - 1) ^ 2)) := by
      funext z
      by_cases h : (g.rnDeriv (sgpNu f) z).toReal ≤ 2 <;> simp [h, Set.indicator]
    rw [e, lintegral_indicator hS]
    refine hb.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hnn : ∀ z, 0 ≤ (if (g.rnDeriv (sgpNu f) z).toReal ≤ 2 then
      ((g.rnDeriv (sgpNu f) z).toReal - 1) ^ 2 else 0) := by
    intro z; split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hm : Measurable (fun z => (if (g.rnDeriv (sgpNu f) z).toReal ≤ 2 then
      ((g.rnDeriv (sgpNu f) z).toReal - 1) ^ 2 else 0)) :=
    Measurable.ite hS (((Measure.measurable_rnDeriv g (sgpNu f)).ennreal_toReal.sub measurable_const).pow_const 2)
      measurable_const
  have := sgp_int_le_of_lint hnn hm (sgpNu f) (c := 6 * D) (by linarith) hI
  rw [sgp_int_nu f hf hfpos] at this
  exact this

/-- Cauchy-Schwarz in discriminant form on a probability-type fibre. -/
lemma sgp_cs {u q j p : Pos → ℝ} (hu0 : ∀ v, 0 ≤ u v) (hq0 : ∀ v, 0 ≤ q v) (hj0 : ∀ v, 0 ≤ j v)
    (hui : Integrable u) (hqi : Integrable q) (hji : Integrable j) (hpi : Integrable p)
    (hjp : ∀ v, j v ≤ p v) (hP : 0 < ∫ v, p v)
    (hpt : ∀ c : ℝ, 0 ≤ c → ∀ v, 2 * c * u v ≤ q v + c ^ 2 * j v) :
    (∫ v, u v) ^ 2 ≤ (∫ v, p v) * ∫ v, q v := by
  have hJP : ∫ v, j v ≤ ∫ v, p v := integral_mono hji hpi hjp
  have hU0 : 0 ≤ ∫ v, u v := integral_nonneg hu0
  set P := ∫ v, p v with hPdef
  set U := ∫ v, u v with hUdef
  set Q := ∫ v, q v with hQdef
  set J := ∫ v, j v with hJdef
  set c := U / P with hc
  have hc0 : 0 ≤ c := div_nonneg hU0 hP.le
  have hc' : c * P = U := by rw [hc]; field_simp
  have h1 : 2 * c * U ≤ Q + c ^ 2 * J := by
    have hI : Integrable (fun v => q v + c ^ 2 * j v) := hqi.add (hji.const_mul _)
    have := integral_mono (hui.const_mul (2 * c)) hI (fun v => hpt c hc0 v)
    rw [integral_const_mul, integral_add hqi (hji.const_mul _), integral_const_mul] at this
    linarith
  have h2 : c ^ 2 * J ≤ c ^ 2 * P := mul_le_mul_of_nonneg_left hJP (sq_nonneg c)
  have hcU : c * U ≤ Q := by
    have e1 : c ^ 2 * P = c * U := by rw [← hc']; ring
    linarith
  have e2 : U ^ 2 = P * (c * U) := by rw [← hc']; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left hcU hP.le

/-- Pointwise `|t| <= (lam/2) t^2 + 1/(2 lam)`. -/
lemma sgp_absle (t lam : ℝ) (hl : 0 < lam) : |t| ≤ lam / 2 * t ^ 2 + 1 / (2 * lam) := by
  have e : lam / 2 * t ^ 2 + 1 / (2 * lam) = (lam ^ 2 * t ^ 2 + 1) / (2 * lam) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (lam * |t| - 1), sq_abs t]

/-- Weighted AM-GM for integrals. -/
lemma sgp_amgm {u q j : Pos → ℝ} (lam : ℝ) (hl : 0 < lam) (hui : Integrable u) (hqi : Integrable q)
    (hji : Integrable j) (hpt : ∀ v, u v ≤ lam / 2 * q v + 1 / (2 * lam) * j v) :
    (∫ v, u v) ≤ lam / 2 * (∫ v, q v) + 1 / (2 * lam) * (∫ v, j v) := by
  have hI : Integrable (fun v => lam / 2 * q v + 1 / (2 * lam) * j v) :=
    (hqi.const_mul _).add (hji.const_mul _)
  have := integral_mono hui hI hpt
  rw [integral_add (hqi.const_mul _) (hji.const_mul _), integral_const_mul, integral_const_mul] at this
  linarith

end ChaosF.Proofs
