module

public import RieszChaos.ProofsB.Zero.ZlgG
public import RieszChaos.ProofsB.Zero.ZlgScore
public import RieszChaos.ProofsB.Zero.ZlgDisp
public import RieszChaos.ProofsB.FlatPullbackAux

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- The Riesz exponent `α = 2`. -/
theorem zov_riesz_two : IsRieszExponent 2 := by
  norm_num [IsRieszExponent]

/-- Measurability in `x` of the Riesz field of a continuous density (the proof of
`m2_flat_rieszField_measurable` with only continuity of the slice used). -/
theorem zz_rieszField_meas (α : ℝ) (G : ℝ → Phase → ℝ) {t : ℝ} (hc : Continuous (G t)) :
    Measurable (fun x : Pos => rieszField α G t x) := by
  have hρ : StronglyMeasurable (fun y : Pos => spatialDensity G t y) :=
    (((hc.stronglyMeasurable : StronglyMeasurable (G t)) :
      StronglyMeasurable (fun z : Pos × Pos => G t z))).integral_prod_right'
  have hK : Measurable (fun p : Pos × Pos => rieszKernel α (p.1 - p.2)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_snd)
  have hF : StronglyMeasurable (fun p : Pos × Pos =>
      spatialDensity G t p.2 • rieszKernel α (p.1 - p.2)) :=
    (hρ.comp_measurable measurable_snd).smul (hK.stronglyMeasurable)
  have hmeas : Measurable (fun x : Pos => ∫ y : Pos,
      spatialDensity G t y • rieszKernel α (x - y) ∂(volume : Measure Pos)) :=
    (hF.integral_prod_right' (ν := (volume : Measure Pos))).measurable
  exact hmeas

/-- Measurability of the velocity score of a positive `C^∞` density. -/
theorem zz_score_meas {G : ℝ → Phase → ℝ} {t : ℝ} (hC : ContDiff ℝ (⊤ : ℕ∞) (G t))
    (hpos : ∀ z, 0 < G t z) : Measurable (fun z : Phase => velocityScore G t z) := by
  have hC2 : ContDiff ℝ 2 (G t) := hC.of_le (WithTop.coe_le_coe.mpr le_top)
  have hlog : ContDiff ℝ 2 (fun u : Phase => Real.log (G t u)) :=
    hC2.log (fun z => (hpos z).ne')
  have hD : Continuous (fun z : Phase => fderiv ℝ (fun u : Phase => Real.log (G t u)) z) :=
    hlog.continuous_fderiv (by norm_num)
  have hcl : Continuous (fun z : Phase =>
      (fderiv ℝ (fun u : Phase => Real.log (G t u)) z).comp
        (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    hD.clm_comp continuous_const
  have heq : (fun z : Phase => velocityScore G t z) = fun z : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun u : Phase => Real.log (G t u)) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    funext fun z => zlg_vs_eq G t hC2 hpos z
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hcl).measurable

/-- `1 + ‖z‖ ≤ 2 ⟨z⟩` for the Japanese bracket on phase space. -/
theorem zz_norm_le_jb (z : Phase) : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
  have hjb := japaneseBracket_sq z
  have hj1 := one_le_japaneseBracket z
  have hu : ‖z‖ ^ 2 ≤ phaseNormSq z := by
    unfold phaseNormSq
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]
      nlinarith [norm_nonneg z.1, norm_nonneg z.2]
    · rw [max_eq_left h]
      nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have key : (1 + ‖z‖) ^ 2 ≤ (2 * japaneseBracket z) ^ 2 := by
    nlinarith [norm_nonneg z]
  nlinarith [key, norm_nonneg z, hj1]

/-- Order-`28` weighted decay of a flat profile, uniformly on `[0, T+1]`. -/
theorem zz_f_decay28 {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ 28 * f t z ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.schwartz.bound 0 28
  refine ⟨2 ^ 28 * C, by positivity, fun t ht z => ?_⟩
  have h1 := hC t ht z
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (h.nonnegative t ht z)] at h1
  have h2 : (1 + ‖z‖) ^ 28 ≤ (2 * japaneseBracket z) ^ 28 :=
    pow_le_pow_left₀ (by positivity) (zz_norm_le_jb z) 28
  rw [mul_pow] at h2
  have hf0 := h.nonnegative t ht z
  calc (1 + ‖z‖) ^ 28 * f t z ≤ ((2:ℝ) ^ 28 * japaneseBracket z ^ 28) * f t z :=
        mul_le_mul_of_nonneg_right h2 hf0
    _ = 2 ^ 28 * (japaneseBracket z ^ 28 * f t z) := by ring
    _ ≤ 2 ^ 28 * C := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Order-`28` weighted decay of the transported envelope `G_t`, uniformly on `[0, T+1]`. -/
theorem zz_G_decay28 {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ 28 * zlgG hα h g0 t z ≤ C := by
  obtain ⟨C28, hC28⟩ := hE.decay 0 28
  have hg28 : ∀ w : Phase, g0 w * (1 + ‖w‖) ^ 28 ≤ C28 := fun w => by
    have := hC28 w
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hE.pos w).le, mul_comm] at this
    exact this
  have hC28nn : 0 ≤ C28 := le_trans (by have := hE.pos 0; positivity) (hg28 0)
  obtain ⟨Cd, hCd0, hCd⟩ := zlg_disp hα h (zlgPhi_spec hα h).2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  refine ⟨(1 + Cd) ^ 28 * C28, by positivity, fun t ht z => ?_⟩
  have hcomp : zlgPhi hα h t 0 (zlgPhi hα h 0 t z) = z := by
    have := (zlgPhi_spec hα h).1.composition t ht 0 h0 t ht z
    rw [(zlgPhi_spec hα h).1.identity t ht z] at this
    exact this
  have hz1 : 1 + ‖z‖ ≤ (1 + Cd) * (1 + ‖zlgPhi hα h 0 t z‖) := by
    have := hCd t ht (zlgPhi hα h 0 t z)
    rw [hcomp] at this
    nlinarith [norm_nonneg (zlgPhi hα h 0 t z)]
  have hpow : (1 + ‖z‖) ^ 28 ≤ (1 + Cd) ^ 28 * (1 + ‖zlgPhi hα h 0 t z‖) ^ 28 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz1 28
  show (1 + ‖z‖) ^ 28 * g0 (zlgPhi hα h 0 t z) ≤ (1 + Cd) ^ 28 * C28
  calc (1 + ‖z‖) ^ 28 * g0 (zlgPhi hα h 0 t z)
      ≤ ((1 + Cd) ^ 28 * (1 + ‖zlgPhi hα h 0 t z‖) ^ 28) * g0 (zlgPhi hα h 0 t z) :=
        mul_le_mul_of_nonneg_right hpow (hE.pos _).le
    _ = (1 + Cd) ^ 28 * (g0 (zlgPhi hα h 0 t z) * (1 + ‖zlgPhi hα h 0 t z‖) ^ 28) := by ring
    _ ≤ (1 + Cd) ^ 28 * C28 := mul_le_mul_of_nonneg_left (hg28 _) (by positivity)

end RieszChaos.ProofsB
