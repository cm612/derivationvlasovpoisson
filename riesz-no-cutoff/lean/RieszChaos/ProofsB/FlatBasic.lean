module

public import RieszChaos.ProofsB.FlatVlasovFrame
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.Mass

/-!
# Flat-profile basic estimates

Nonnegativity, score identities, propagated first-derivative flatness,
uniform `L²` score bounds and decay/integrability facts for `FlatProfile`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.FlatM4

namespace RieszChaos.FlatM4

/-- Integrals against `f_t dz` as Lebesgue integrals for a flat profile. -/
theorem flat_vlasov_integral {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (flat_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (h.nonnegative t ht z)]

/-- Integrability against `f_t dz` as weighted Lebesgue integrability. -/
theorem flat_vlasov_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔
      Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (flat_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) =
      fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (h.nonnegative t ht z)]
  rw [e]

/-- For a flat profile, `f_t ψ_t = ∂_v f_t` everywhere, including at zeros. -/
theorem flat_score_inner {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  by_cases hz : f t z = 0
  · have hnn : ∀ y : Phase, 0 ≤ f t y := fun y => h.nonnegative t ht y
    have hmin : IsLocalMin (f t) z := by
      filter_upwards with y
      simpa [hz] using hnn y
    have hfd : fderiv ℝ (f t) z = 0 := hmin.fderiv_eq_zero
    rw [hz, zero_mul, hfd]
    simp
  · have hpos : 0 < f t z := lt_of_le_of_ne (h.nonnegative t ht z) (Ne.symm hz)
    have hd : Differentiable ℝ (f t) := (h.schwartz.contDiff t ht).differentiable (by simp)
    have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
        ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
      (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
    have hlog := hg.log (by simpa using hz)
    have hval : velocityScore f t z =
        (InnerProductSpace.toDual ℝ Pos).symm
          (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
      unfold velocityScore gradient
      rw [if_neg hz]
    rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
    change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
    field_simp

/-- First-derivative flatness propagates to every time slice along the frame. -/
theorem flat_fderiv_time_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) (D : FlatVlasovFrameData α T f)
    {ell : ℝ} (hell : ell ∈ Set.Ioo 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * (f t z) ^ (1 - ell) := by
  obtain ⟨C0, hC0, hC0b⟩ := h.flat 1 (by norm_num) ell hell
  have hC0b' : ∀ z : Phase, ‖fderiv ℝ (f 0) z‖ ≤ C0 * (f 0 z) ^ (1 - ell) := by
    intro z
    have := hC0b z
    rwa [norm_iteratedFDeriv_one] at this
  obtain ⟨L, hL0, hLback, _hLfwd⟩ := D.deriv_bound
  refine ⟨C0 * L, mul_nonneg hC0 hL0, fun t ht z => ?_⟩
  let z' : Phase := D.Φ 0 t z
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hft_eq : f t = fun y : Phase => f 0 (D.Φ 0 t y) := by
    funext y
    exact (D.density_backward t ht y).symm
  have hback : ContDiffOn ℝ 1 (fun y : Phase => D.Φ 0 t y) (Set.univ : Set Phase) := by
    have hmap : ContDiffOn ℝ 1 (fun y : Phase => ((t : ℝ), y)) (Set.univ : Set Phase) :=
      contDiffOn_const.prodMk contDiffOn_id
    have hcomp := D.frame.characteristics.contDiffOn_backward.comp hmap
      (fun y _ => (⟨ht, mem_univ y⟩ : (t, y) ∈ profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    simpa [Function.comp_def] using hcomp
  have hdiff_back : DifferentiableAt ℝ (fun y : Phase => D.Φ 0 t y) z := by
    have hd : DifferentiableOn ℝ (fun y : Phase => D.Φ 0 t y) (Set.univ : Set Phase) :=
      hback.differentiableOn (by norm_num)
    exact (differentiableOn_univ.mp hd) z
  have hdiff0 : DifferentiableAt ℝ (f 0) z' :=
    ((h.schwartz.contDiff 0 h0).differentiable (by simp)) z'
  have hcomp : HasFDerivAt (fun y : Phase => f 0 (D.Φ 0 t y))
      ((fderiv ℝ (f 0) z').comp (fderiv ℝ (fun y : Phase => D.Φ 0 t y) z)) z :=
    hdiff0.hasFDerivAt.comp z hdiff_back.hasFDerivAt
  have hfd : fderiv ℝ (f t) z =
      (fderiv ℝ (f 0) z').comp (fderiv ℝ (fun y : Phase => D.Φ 0 t y) z) := by
    rw [hft_eq]
    exact hcomp.fderiv
  calc ‖fderiv ℝ (f t) z‖
      = ‖(fderiv ℝ (f 0) z').comp (fderiv ℝ (fun y : Phase => D.Φ 0 t y) z)‖ := by
          rw [hfd]
    _ ≤ ‖fderiv ℝ (f 0) z'‖ * ‖fderiv ℝ (fun y : Phase => D.Φ 0 t y) z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C0 * (f 0 z') ^ (1 - ell)) * L :=
          mul_le_mul (hC0b' z') (hLback t ht z) (norm_nonneg _)
            (mul_nonneg hC0 (Real.rpow_nonneg (h.nonnegative 0 h0 z') _))
    _ = (C0 * L) * (f t z) ^ (1 - ell) := by
          have hdens : f 0 z' = f t z := D.density_backward t ht z
          rw [hdens]
          ring

/-- Uniform weighted score bound `|ψ_t| ≤ C f_t^{-1/4}` for flat profiles. -/
theorem flat_score_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) (D : FlatVlasovFrameData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ C * (f t z) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C0, hC0, hC0b⟩ := flat_fderiv_time_bound h hα D
    (ell := 1 / 4) (by constructor <;> norm_num)
  refine ⟨C0, hC0, fun t ht z => ?_⟩
  by_cases hz : f t z = 0
  · have h1 : velocityScore f t z = 0 := velocityScore_of_zero f t z hz
    rw [h1, norm_zero, hz]
    have hzr : (0 : ℝ) ^ (-(1 / 4 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    rw [hzr, mul_zero]
  · have hpos : 0 < f t z := lt_of_le_of_ne (h.nonnegative t ht z) (Ne.symm hz)
    have hinner := flat_score_inner h ht z (velocityScore f t z)
    have hself : ⟪velocityScore f t z, velocityScore f t z⟫_ℝ =
        ‖velocityScore f t z‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [hself] at hinner
    have hfd := hC0b t ht z
    have hvec : ‖(((0 : Pos), velocityScore f t z) : Phase)‖ =
        ‖velocityScore f t z‖ := by
      simp [Prod.norm_def]
    have hle : |fderiv ℝ (f t) z (0, velocityScore f t z)| ≤
        ‖fderiv ℝ (f t) z‖ * ‖velocityScore f t z‖ := by
      have h := ContinuousLinearMap.le_opNorm (fderiv ℝ (f t) z)
        (((0 : Pos), velocityScore f t z) : Phase)
      rw [hvec] at h
      exact h
    have habs : |fderiv ℝ (f t) z (0, velocityScore f t z)| =
        fderiv ℝ (f t) z (0, velocityScore f t z) := by
      rw [abs_of_nonneg]
      rw [← hinner]
      exact mul_nonneg hpos.le (sq_nonneg _)
    have h1 : f t z * ‖velocityScore f t z‖ ^ 2 ≤
        (C0 * (f t z) ^ (1 - 1 / 4 : ℝ)) * ‖velocityScore f t z‖ := by
      calc f t z * ‖velocityScore f t z‖ ^ 2
          = fderiv ℝ (f t) z (0, velocityScore f t z) := hinner
        _ ≤ |fderiv ℝ (f t) z (0, velocityScore f t z)| := by
              rw [habs]
        _ ≤ ‖fderiv ℝ (f t) z‖ * ‖velocityScore f t z‖ := hle
        _ ≤ (C0 * (f t z) ^ (1 - 1 / 4 : ℝ)) * ‖velocityScore f t z‖ :=
              mul_le_mul_of_nonneg_right hfd (norm_nonneg _)
    have hrw : (f t z) ^ (1 - 1 / 4 : ℝ) =
        f t z * (f t z) ^ (-(1 / 4 : ℝ)) := by
      have h1' : (1 - 1 / 4 : ℝ) = 1 + (-(1 / 4 : ℝ)) := by norm_num
      rw [h1', Real.rpow_add hpos, Real.rpow_one]
    have h2 : f t z * ‖velocityScore f t z‖ ^ 2 ≤
        f t z * ((C0 * (f t z) ^ (-(1 / 4 : ℝ))) * ‖velocityScore f t z‖) := by
      calc f t z * ‖velocityScore f t z‖ ^ 2
          ≤ (C0 * (f t z) ^ (1 - 1 / 4 : ℝ)) * ‖velocityScore f t z‖ := h1
        _ = (C0 * (f t z * (f t z) ^ (-(1 / 4 : ℝ)))) * ‖velocityScore f t z‖ := by
              rw [hrw]
        _ = f t z * ((C0 * (f t z) ^ (-(1 / 4 : ℝ))) * ‖velocityScore f t z‖) := by ring
    have h3 : ‖velocityScore f t z‖ ^ 2 ≤
        (C0 * (f t z) ^ (-(1 / 4 : ℝ))) * ‖velocityScore f t z‖ :=
      (mul_le_mul_iff_of_pos_left hpos).mp h2
    by_cases hψ : ‖velocityScore f t z‖ = 0
    · rw [hψ]
      exact mul_nonneg hC0 (Real.rpow_nonneg hpos.le _)
    · have hψpos : 0 < ‖velocityScore f t z‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hψ)
      have h4 : ‖velocityScore f t z‖ * ‖velocityScore f t z‖ ≤
          ‖velocityScore f t z‖ * (C0 * (f t z) ^ (-(1 / 4 : ℝ))) := by
        rw [sq] at h3
        nlinarith [h3, mul_comm (C0 * (f t z) ^ (-(1 / 4 : ℝ))) ‖velocityScore f t z‖]
      exact (mul_le_mul_iff_of_pos_left hψpos).mp h4

/-- Integrability of a power `f_t^p` for `p ≥ 1/2`, uniformly in `t`, via
Schwartz decay.  (Used for `p = 1/2` and `p = 3/4`.) -/
theorem flat_value_rpow_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {p : ℝ} (hp : (1 / 2 : ℝ) ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      Integrable (fun z : Phase => (f t z) ^ p) (volume : Measure Phase) ∧
        ∫ z, (f t z) ^ p ∂(volume : Measure Phase) ≤ C := by
  obtain ⟨C0, hC0, hC0b⟩ := h.schwartz.bound 0 16
  have hjbpos : ∀ z : Phase, 0 < japaneseBracket z := by
    intro z
    unfold japaneseBracket
    exact Real.sqrt_pos.mpr (by linarith [phaseNormSq_nonneg z])
  have hdecay : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C0 * japaneseBracket z ^ (-(16 : ℝ)) := by
    intro t ht z
    have hb := hC0b t ht z
    rw [norm_iteratedFDeriv_zero] at hb
    have hb' : japaneseBracket z ^ (16 : ℕ) * ‖f t z‖ ≤ C0 := by
      simpa using hb
    have hpos := hjbpos z
    have h16 : japaneseBracket z ^ (16 : ℝ) = japaneseBracket z ^ (16 : ℕ) :=
      Real.rpow_natCast (japaneseBracket z) 16
    rw [← h16] at hb'
    have hpow : japaneseBracket z ^ (-(16 : ℝ)) =
        (japaneseBracket z ^ (16 : ℝ))⁻¹ := by
      rw [Real.rpow_neg hpos.le]
    rw [hpow]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos 16)).2 (by simpa [mul_comm] using hb')
  -- choose an integrable majorant for `f^p`
  let r : ℝ := 16 * p
  have hr6 : 6 < r := by
    dsimp [r]
    nlinarith
  let g : Phase → ℝ := fun z => (C0 ^ p) * japaneseBracket z ^ (-r)
  have hgI : Integrable g := (pr_jb_rpow_integrable hr6).const_mul (C0 ^ p)
  have hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      0 ≤ (f t z) ^ p ∧ (f t z) ^ p ≤ g z := by
    intro t ht z
    have hnn := h.nonnegative t ht z
    have hle := hdecay t ht z
    have hnorm : ‖f t z‖ = f t z := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm] at hle
    constructor
    · exact Real.rpow_nonneg hnn _
    · calc (f t z) ^ p
          ≤ (C0 * japaneseBracket z ^ (-(16 : ℝ))) ^ p :=
              Real.rpow_le_rpow hnn hle (by linarith)
        _ = C0 ^ p * (japaneseBracket z ^ (-(16 : ℝ))) ^ p :=
              Real.mul_rpow hC0 (Real.rpow_nonneg (le_of_lt (hjbpos z)) _)
        _ = C0 ^ p * japaneseBracket z ^ (-r) := by
              congr 1
              have hjbpos : 0 < japaneseBracket z := by
                unfold japaneseBracket
                exact Real.sqrt_pos.mpr (by linarith [phaseNormSq_nonneg z])
              rw [← Real.rpow_mul hjbpos.le]
              congr 1
              dsimp [r]; ring
  -- measurability
  have hmeas : ∀ t ∈ profileTimeInterval T,
      AEStronglyMeasurable (fun z : Phase => (f t z) ^ p) (volume : Measure Phase) := by
    intro t ht
    have hcont : Continuous (fun z : Phase => (f t z) ^ p) :=
      (h.schwartz.contDiff t ht).continuous.rpow_const (fun _ => Or.inr (by linarith))
    exact hcont.aestronglyMeasurable
  refine ⟨∫ z, g z ∂(volume : Measure Phase), ?_, fun t ht => ?_⟩
  · refine integral_nonneg fun z => ?_
    dsimp [g]
    exact mul_nonneg (Real.rpow_nonneg hC0 _) (Real.rpow_nonneg (le_of_lt (hjbpos z)) _)
  have hI : Integrable (fun z : Phase => (f t z) ^ p) (volume : Measure Phase) :=
    hgI.mono' (hmeas t ht) (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt t ht z).1]
      exact (hpt t ht z).2)
  refine ⟨hI, ?_⟩
  exact integral_mono hI hgI (fun z => (hpt t ht z).2)

/-- Measurability of the velocity score for a flat profile. -/
theorem flat_score_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => velocityScore f t z) := by
  have hcont : Continuous (fun z : Phase => f t z) :=
    (h.schwartz.contDiff t ht).continuous
  have hDcont : Continuous (fun z : Phase =>
      (fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    ((h.schwartz.contDiff t ht).continuous_fderiv (by simp)).clm_comp continuous_const
  let cand : Phase → Pos := fun z =>
    if f t z = 0 then 0 else
      (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))
  have hcand : Measurable cand := by
    have hset : MeasurableSet {z : Phase | f t z = 0} :=
      hcont.measurable (measurableSet_singleton (0 : ℝ))
    have hbranch : Measurable (fun z : Phase =>
        (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))) := by
      have hinv : Measurable (fun z : Phase => (f t z)⁻¹) := hcont.measurable.inv
      have hdual : Measurable (fun z : Phase =>
          (InnerProductSpace.toDual ℝ Pos).symm
            ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))) :=
        (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp hDcont.measurable
      exact hinv.smul hdual
    exact Measurable.ite hset measurable_const hbranch
  have heq : cand = fun z : Phase => velocityScore f t z := by
    funext z
    by_cases hz : f t z = 0
    · simp [cand, hz, velocityScore_of_zero f t z hz]
    · have hpos : 0 < f t z := lt_of_le_of_ne (h.nonnegative t ht z) (Ne.symm hz)
      apply ext_inner_right ℝ
      intro w
      have h1 := flat_score_inner h ht z w
      have h2 : ⟪cand z, w⟫_ℝ =
          (f t z)⁻¹ * fderiv ℝ (f t) z (0, w) := by
        have hc : cand z = (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
            ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
          simp [cand, hz]
        rw [hc, inner_smul_left, InnerProductSpace.toDual_symm_apply]
        simp [real_inner_comm]
      rw [h2, ← h1]
      field_simp
  rw [← heq]
  exact hcand

/-- Uniform bound on the `L²` norm of the velocity score against `f_t dz`. -/
theorem flat_score_sq_integral_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) (D : FlatVlasovFrameData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      ∫ z : Phase, ‖velocityScore f t z‖ ^ 2 ∂(vlasovMeasure f t) ≤ C := by
  obtain ⟨Cψ, hCψ, hCψb⟩ := flat_score_bound h hα D
  obtain ⟨Cint, hCint, hCintb⟩ := flat_value_rpow_integrable h (p := 1 / 2) (by norm_num)
  refine ⟨Cψ ^ 2 * Cint, mul_nonneg (sq_nonneg _) hCint, fun t ht => ?_⟩
  have hint := hCintb t ht
  have hrew : ∫ z : Phase, ‖velocityScore f t z‖ ^ 2 ∂(vlasovMeasure f t) =
      ∫ z : Phase, f t z * ‖velocityScore f t z‖ ^ 2 ∂(volume : Measure Phase) := by
    rw [flat_vlasov_integral h ht (fun z => ‖velocityScore f t z‖ ^ 2)]
    simp [smul_eq_mul]
  rw [hrew]
  have hscore_meas : Measurable (fun z : Phase => velocityScore f t z) :=
    flat_score_measurable h ht
  have hfcont : Continuous (fun z : Phase => f t z) :=
    (h.schwartz.contDiff t ht).continuous
  have hmeas : AEStronglyMeasurable
      (fun z : Phase => f t z * ‖velocityScore f t z‖ ^ 2) (volume : Measure Phase) :=
    (hfcont.measurable.mul (hscore_meas.norm.pow_const 2)).aestronglyMeasurable
  have hdom : ∀ z : Phase, ‖f t z * ‖velocityScore f t z‖ ^ 2‖ ≤
      Cψ ^ 2 * (f t z) ^ (1 / 2 : ℝ) := by
    intro z
    by_cases hz : f t z = 0
    · simp [hz]
    · have hpos : 0 < f t z := lt_of_le_of_ne (h.nonnegative t ht z) (Ne.symm hz)
      have hsb := hCψb t ht z
      have hsq : ‖velocityScore f t z‖ ^ 2 ≤
          (Cψ ^ 2) * ((f t z) ^ (-(1 / 4 : ℝ))) ^ 2 := by
        calc
          ‖velocityScore f t z‖ ^ 2 ≤
              (Cψ * (f t z) ^ (-(1 / 4 : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hsb 2
          _ = Cψ ^ 2 * ((f t z) ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
      have hrpow : ((f t z) ^ (-(1 / 4 : ℝ))) ^ 2 =
          (f t z) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (((f t z) ^ (-(1 / 4 : ℝ))) : ℝ) 2,
          ← Real.rpow_mul hpos.le]
        congr 1
        norm_num
      have hhalf : f t z * (f t z) ^ (-(1 / 2 : ℝ)) = (f t z) ^ (1 / 2 : ℝ) := by
        calc
          f t z * (f t z) ^ (-(1 / 2 : ℝ)) =
              (f t z) ^ (1 : ℝ) * (f t z) ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_one]
          _ = (f t z) ^ (1 + -(1 / 2 : ℝ)) := by rw [← Real.rpow_add hpos]
          _ = (f t z) ^ (1 / 2 : ℝ) := by congr 1; norm_num
      have hprod : f t z * ‖velocityScore f t z‖ ^ 2 ≤
          f t z * (Cψ ^ 2 * (f t z) ^ (-(1 / 2 : ℝ))) := by
        rw [hrpow] at hsq
        exact mul_le_mul_of_nonneg_left hsq hpos.le
      have heq : f t z * (Cψ ^ 2 * (f t z) ^ (-(1 / 2 : ℝ))) =
          Cψ ^ 2 * (f t z) ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, mul_comm (f t z) (Cψ ^ 2), mul_assoc, hhalf]
      have hle : f t z * ‖velocityScore f t z‖ ^ 2 ≤
          Cψ ^ 2 * (f t z) ^ (1 / 2 : ℝ) := by
        calc
          f t z * ‖velocityScore f t z‖ ^ 2 ≤
              f t z * (Cψ ^ 2 * (f t z) ^ (-(1 / 2 : ℝ))) := hprod
          _ = Cψ ^ 2 * (f t z) ^ (1 / 2 : ℝ) := heq
      have hnn : 0 ≤ f t z * ‖velocityScore f t z‖ ^ 2 :=
        mul_nonneg hpos.le (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
  have hdom' : ∀ z : Phase, f t z * ‖velocityScore f t z‖ ^ 2 ≤
      Cψ ^ 2 * (f t z) ^ (1 / 2 : ℝ) := by
    intro z
    have hnn : 0 ≤ f t z * ‖velocityScore f t z‖ ^ 2 :=
      mul_nonneg (h.nonnegative t ht z) (sq_nonneg _)
    have h := hdom z
    rwa [Real.norm_eq_abs, abs_of_nonneg hnn] at h
  have hIconst : Integrable (fun z : Phase => Cψ ^ 2 * (f t z) ^ (1 / 2 : ℝ))
      (volume : Measure Phase) := hint.1.const_mul (Cψ ^ 2)
  have hI : Integrable (fun z : Phase => f t z * ‖velocityScore f t z‖ ^ 2)
      (volume : Measure Phase) := by
    refine hIconst.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ f t z * ‖velocityScore f t z‖ ^ 2 :=
      mul_nonneg (h.nonnegative t ht z) (sq_nonneg _)
    have hnnc : 0 ≤ Cψ ^ 2 * (f t z) ^ (1 / 2 : ℝ) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (h.nonnegative t ht z) _)
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg hnnc] using hdom z
  calc ∫ z : Phase, f t z * ‖velocityScore f t z‖ ^ 2
      ≤ ∫ z : Phase, Cψ ^ 2 * (f t z) ^ (1 / 2 : ℝ) :=
        integral_mono hI hIconst (fun z => hdom' z)
    _ = Cψ ^ 2 * ∫ z : Phase, (f t z) ^ (1 / 2 : ℝ) := by
        rw [integral_const_mul]
    _ ≤ Cψ ^ 2 * Cint := mul_le_mul_of_nonneg_left hint.2 (sq_nonneg _)

end RieszChaos.FlatM4
