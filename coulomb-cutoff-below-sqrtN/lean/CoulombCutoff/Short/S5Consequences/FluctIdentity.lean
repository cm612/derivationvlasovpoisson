module

public import CoulombCutoff.Short.S5Consequences.Adjoint
public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Short.S2Log.Centring
public import CoulombCutoff.Short.S2Log.FieldError
public import CoulombCutoff.Short.S2Log.Bootstrap
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.VP.Transport
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Remark 7, steps (2) and (3): the derivative identity

Realises steps (2) and (3) of the sketch of Remark 7 (rev4 L809-820, R4.5.3, Q3; node A.S5.10):
with `ψ_s = ∇_v b_s`, the adjoint equation cancels the linear terms and
`√N d/ds ⟨𝒵_N(s), b_s⟩ = ½ ∬ h^{K_ε}_s 𝒵_N(s,dz) 𝒵_N(s,dz') + O(N ε²)` (oddness of `K_ε`,
`eq:centred`), and the quadratic term equals `-𝓡 + O(1)` (expansion, diagonal bounded after
centring), where `𝓡 = -(1/N) ∑_{i<j} U^{K_ε}_s(z_i, z_j)` is `Rcal` for `ψ = vGrad b`.

Lean form: with `fluctSum N b s Z = ∑_i (b_s(z_i) - ∫ b_s dμ_s) = √N ⟨𝒵_N(s), b_s⟩` and
`fluctPairing = N^{-1/2} fluctSum`, the combined identity (`fluct_derivative_identity`): along
the particle flow the derivative `d` of `s ↦ fluctSum N b s` (in the sense of `HasDNDerivAt`)
exists at every `(s, Z)`, `s ∈ [0, T]`, and `|d + 𝓡(s, Z)| ≤ C (1 + N ε²)` (`Nε² = N^{-1/50}`).
Q3 (sign): the paper has `+𝓡` in `eq:centred` and `-𝓡` here, because `eq:centred` defines
`𝓡 = -(1/N) ∑_{i<j} U`, while here the quadratic form is `+(1/N) ∑_{i<j} U + O(1)`; the Lean
statement is the displayed `-𝓡 + O(1)` and will report STATEMENT_ISSUE if the sign is wrong.
Differs from the paper: the two steps are combined into one deterministic inequality (the
paper's intermediate quadratic form is not displayed as a Lean object); the constant depends
on `ω, T, c, M, B` and the `C²_b` bound of `b`.

Proof route (DECOMPOSE, harness/notes/A.S5.9-11.md): the explicit derivative `fluctDeriv`
(per particle: chain rule and the adjoint equation, `hasDerivAt_adjoint_particle`; mean term:
transport of `μ_s` and differentiation under the integral, `hasDerivAt_integral_adjoint`,
`integral_adjointSource_eq`), then the Hoeffding decomposition of the pair sum
(`sum_inner_force_eq_pairs`), the projections for `ψ = ∇_v b` (`projSecond_hQ_vGrad`,
`integral_projSecond_hQ_vGrad`; here `Π₁Π₂ h ≠ 0`, unlike `eq:centred`) and the `O(ε²)` cutoff
errors (`selfField_sub_cutoff_le`, `adjointSource_sub_cutoff_le`, "applied also to
`∫ f_s ψ_s dv`"); `fluctDeriv_add_Rcal_le` is the arithmetic.
Two local deviations from the notes: the derivative of the mean term only uses the uniform bound
`|A_u| ≤ Λ |ω| (4π ‖ρ_u‖_∞ + 1)` (from `eq:bounds`, not `adjointSource_C2b`) as dominating
constant; the cutoff error of the source is bounded velocity by velocity (oddness of `K - K_ε`
against the Lipschitz field `y ↦ f_s(y,w) ∇_v b_s(y,w)`, `abs_integral_inner_kernelDefect_le`),
then integrated in `w`, instead of componentwise `field_sub_cutoff_aux` on the current `j`.

Main declarations: `fluctSum`, `fluctPairing`, `fluct_derivative_identity`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `√N ⟨𝒵_N(s), φ⟩ = ∑_i (φ(z_i) - ∫ φ dμ_s)` (rev4 notation §2, Remark 7; A.S5.10). -/
noncomputable def fluctSum (f : ℝ → Phase → ℝ) {N : ℕ} (φ : ℝ → Phase → ℝ) (s : ℝ)
    (Z : Config N) : ℝ :=
  ∑ i, (φ s (Z i) - ∫ z, φ s z ∂(vlasovMeasure f s))

/-- The fluctuation pairing `⟨𝒵_N(s), φ⟩ = N^{-1/2} ∑_i (φ(z_i) - ∫ φ dμ_s)` for a fixed test
function `φ` (rev4 Remark 7; A.S5.10, A.S5.11). -/
noncomputable def fluctPairing (f : ℝ → Phase → ℝ) {N : ℕ} (φ : Phase → ℝ) (s : ℝ)
    (Z : Config N) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ)) * fluctSum f (fun _ => φ) s Z

/-- The cutoff field `E^ε_s = K_ε ∗ ρ_s`, `ε = N^{-51/100}` (A.S5.10 helper). -/
noncomputable def cutoffSelfField (ω : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (s : ℝ) (x : Pos) : Pos :=
  ∫ y, spatialDensity f s y • maxCutoffKernel ω (shortCutoff N) (x - y)

/-- The adjoint source for a general kernel `Q`: `∫ Q(y - x)·∇_w b_s(y,w) f_s(y,w) dy dw`
(`adjointSource ω = adjointSourceQ (coulombKernel ω)`; A.S5.10 helper). -/
noncomputable def adjointSourceQ (Q : Pos → Pos) (f b : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : ℝ :=
  ∫ z', inner ℝ (Q (z'.1 - x)) (vGrad b s z') * f s z'

/-- The explicit derivative of `s ↦ ∑_i (b_s(z_i) - ∫ b_s dμ_s)` along the particle flow:
`∑_i (-A_s(x_i) + ∇_v b_s(z_i)·ΔF_i + ∫ ∇_v b_s · E_s dμ_s)` (A.S5.10 helper). -/
noncomputable def fluctDeriv (ω : ℝ) (f b : ℝ → Phase → ℝ) {N : ℕ} (s : ℝ) (Z : Config N) : ℝ :=
  ∑ i, (-adjointSource ω f b s (Z i).1 + inner ℝ (vGrad b s (Z i)) (forceDefect ω f s Z i) +
    ∫ z, inner ℝ (vGrad b s z) (selfField ω f s z.1) ∂(vlasovMeasure f s))

section Helpers

variable {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ}

/-- `μ_s = f_s dz` is a probability measure under `VPBounds` (A.S5.10 helper). -/
theorem VPBounds.isProbabilityMeasure_vlasovMeasure (hb : VPBounds ω f s c' C) :
    IsProbabilityMeasure (vlasovMeasure f s) := by
  refine ⟨?_⟩
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hb.integrable_f
      (Filter.Eventually.of_forall fun z => (hb.pos z).le), hb.integral_eq_one]
  simp

/-- `∫ ρ_s = 1` (A.S5.10 helper). -/
theorem VPBounds.integral_spatialDensity (hb : VPBounds ω f s c' C) :
    ∫ x, spatialDensity f s x = 1 := by
  rw [← hb.integral_eq_one, Measure.volume_eq_prod,
    integral_prod _ (by simpa [Measure.volume_eq_prod] using hb.integrable_f)]
  rfl

/-- Integration of a function of `x` against `f_s` (vector-valued, integrability included):
if `ρ_s ‖G‖` is integrable then `f_s(z) ‖G(x)‖` is integrable on phase space (A.S5.10 helper). -/
theorem VPBounds.integrable_f_mul_norm_fst (hb : VPBounds ω f s c' C) (hc' : 0 < c')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : Pos → E}
    (hGm : StronglyMeasurable G)
    (hGi : Integrable (fun x => spatialDensity f s x * ‖G x‖)) :
    Integrable (fun z : Phase => f s z * ‖G z.1‖) := by
  have hm : AEStronglyMeasurable (fun z : Phase => f s z * ‖G z.1‖)
      ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    (hb.continuous_f.measurable.mul
      (hGm.norm.measurable.comp measurable_fst)).aestronglyMeasurable
  rw [Measure.volume_eq_prod, integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun x => (hb.integrable_f_slice hc' x).mul_const ‖G x‖, ?_⟩
  refine hGi.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [spatialDensity, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb.pos _).le (norm_nonneg _))]

/-- `∫ f_s(z) G(x) dz = ∫ ρ_s(x) G(x) dx` (vector-valued; A.S5.10 helper). -/
theorem VPBounds.integral_f_smul_fst (hb : VPBounds ω f s c' C) (hc' : 0 < c')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : Pos → E}
    (hGm : StronglyMeasurable G)
    (hGi : Integrable (fun x => spatialDensity f s x * ‖G x‖)) :
    ∫ z : Phase, f s z • G z.1 = ∫ x, spatialDensity f s x • G x := by
  have hI : Integrable (fun z : Phase => f s z • G z.1) := by
    refine (hb.integrable_f_mul_norm_fst hc' hGm hGi).mono'
      (hb.continuous_f.aestronglyMeasurable.smul
        (hGm.comp_measurable measurable_fst).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.pos _).le]
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hI)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [spatialDensity]
  rw [integral_smul_const]

/-- A function of `x` with `ρ_s ‖G‖` integrable is `μ_s`-integrable (A.S5.10 helper). -/
theorem VPBounds.integrable_vlasovMeasure_fst (hb : VPBounds ω f s c' C) (hc' : 0 < c')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : Pos → E}
    (hGm : StronglyMeasurable G)
    (hGi : Integrable (fun x => spatialDensity f s x * ‖G x‖)) :
    Integrable (fun z : Phase => G z.1) (vlasovMeasure f s) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (f := fun z => ENNReal.ofReal (f s z))
    (ENNReal.measurable_ofReal.comp hb.continuous_f.measurable)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hb.integrable_f_mul_norm_fst hc' hGm hGi).mono' ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact ((ENNReal.measurable_ofReal.comp hb.continuous_f.measurable).ennreal_toReal.aestronglyMeasurable).smul
      (hGm.comp_measurable measurable_fst).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, ENNReal.toReal_ofReal (hb.pos _).le,
      abs_of_nonneg (hb.pos _).le]

/-- `∫ G(x) dμ_s(z) = ∫ ρ_s(x) G(x) dx` (A.S5.10 helper). -/
theorem VPBounds.integral_vlasovMeasure_fst (hb : VPBounds ω f s c' C) (hc' : 0 < c')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : Pos → E}
    (hGm : StronglyMeasurable G)
    (hGi : Integrable (fun x => spatialDensity f s x * ‖G x‖)) :
    ∫ z, G z.1 ∂(vlasovMeasure f s) = ∫ x, spatialDensity f s x • G x := by
  rw [integral_vlasovMeasure_eq_smul hb]
  exact hb.integral_f_smul_fst hc' hGm hGi

/-- `y ↦ ρ_s(y) ‖K(x - y)‖` is integrable (A.S5.10 helper). -/
theorem VPBounds.integrable_rho_mul_norm_coulombKernel (hb : VPBounds ω f s c' C) (hc' : 0 < c')
    (x : Pos) : Integrable (fun y => spatialDensity f s y * ‖coulombKernel ω (x - y)‖) := by
  refine (integrable_kernelConv_integrand ω hb.integrable_rho
    (R := C * ∫ v : Pos, Real.exp (-(c' * ‖v‖)))
    (fun y => by rw [abs_of_nonneg (hb.rho_nonneg y)]; exact hb.rho_le hc' y) x).norm.congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.rho_nonneg y)]

/-- `∫ ρ_s(y) ‖K(x - y)‖ dy ≤ |ω| (4π R + 1)` with `R = C ∫ e^{-c'|v|} dv` the bound of `ρ_s`
(near/far split at radius one, as in `norm_kernelConv_le`; A.S5.10 helper). -/
theorem VPBounds.integral_rho_mul_norm_coulombKernel_le (hb : VPBounds ω f s c' C)
    (hc' : 0 < c') (x : Pos) :
    ∫ y, spatialDensity f s y * ‖coulombKernel ω (x - y)‖ ≤
      |ω| * (4 * Real.pi * (C * ∫ v : Pos, Real.exp (-(c' * ‖v‖))) + 1) := by
  set R := C * ∫ v : Pos, Real.exp (-(c' * ‖v‖)) with hRdef
  have hR : ∀ y, |spatialDensity f s y| ≤ R := fun y => by
    rw [abs_of_nonneg (hb.rho_nonneg y)]; exact hb.rho_le hc' y
  have hb2 : Integrable (fun y => |ω| * ((1 : ℝ) ^ 2)⁻¹ * |spatialDensity f s y|) :=
    hb.integrable_rho.norm.const_mul _
  have hbd : Integrable (fun y => R * (‖coulombKernel ω (x - y)‖ *
      (Metric.ball x 1).indicator 1 y) + |ω| * ((1 : ℝ) ^ 2)⁻¹ * |spatialDensity f s y|) :=
    ((aux_near_int ω one_pos x).const_mul R).add hb2
  have habs : ∫ y, |spatialDensity f s y| = 1 := by
    rw [← hb.integral_spatialDensity]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => abs_of_nonneg (hb.rho_nonneg y))
  calc ∫ y, spatialDensity f s y * ‖coulombKernel ω (x - y)‖
      ≤ ∫ y, (R * (‖coulombKernel ω (x - y)‖ * (Metric.ball x 1).indicator 1 y) +
          |ω| * ((1 : ℝ) ^ 2)⁻¹ * |spatialDensity f s y|) := by
        refine integral_mono (hb.integrable_rho_mul_norm_coulombKernel hc' x) hbd fun y => ?_
        have h := aux_pointwise ω hR one_pos x y
        rw [norm_smul, Real.norm_eq_abs] at h
        calc _ = |spatialDensity f s y| * ‖coulombKernel ω (x - y)‖ := by
              rw [abs_of_nonneg (hb.rho_nonneg y)]
          _ ≤ _ := h
    _ = |ω| * (4 * Real.pi * R + 1) := by
        rw [integral_add ((aux_near_int ω one_pos x).const_mul R) hb2, integral_const_mul,
          integral_const_mul, aux_near_integral ω one_pos x, habs]
        ring

/-- `∇_v b_s = velGrad (∇ b_s)` where `b_s` is differentiable (A.S5.10 helper). -/
theorem vGrad_eq_velGrad_of_differentiableAt {b : ℝ → Phase → ℝ} {s : ℝ} {z : Phase}
    (h : DifferentiableAt ℝ (b s) z) : vGrad b s z = velGrad (fderiv ℝ (b s) z) :=
  gradient_slice_eq h

/-- `∇_v b_s` is continuous for `b_s ∈ C²` (A.S5.10 helper). -/
theorem continuous_vGrad_of_contDiff_two {b : ℝ → Phase → ℝ} {s : ℝ}
    (hb : ContDiff ℝ 2 (b s)) : Continuous (vGrad b s) := by
  have e : vGrad b s = fun z => velGrad (fderiv ℝ (b s) z) :=
    funext fun z => vGrad_eq_velGrad_of_differentiableAt (hb.differentiable (by norm_num) z)
  rw [e]
  exact velGrad.continuous.comp (hb.continuous_fderiv (by norm_num))

/-- `‖∇_v b_s‖ ≤ Λ` under `AdjointC2b T Λ b`, `s ∈ [-1, T+1]` (A.S5.10 helper). -/
theorem AdjointC2b.norm_vGrad_le_of_mem {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hbC : AdjointC2b T Λ b)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) (z : Phase) : ‖vGrad b s z‖ ≤ Λ := by
  rw [vGrad_eq_velGrad_of_differentiableAt ((hbC.contDiff s hs).differentiable (by norm_num) z)]
  refine (norm_velGrad_le _).trans ?_
  simpa [norm_iteratedFDeriv_one] using hbC.bound s hs 1 (by norm_num) z

/-- `0 ≤ Λ` under `AdjointC2b T Λ b` (A.S5.10 helper). -/
theorem AdjointC2b.nonneg_of_mem {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hbC : AdjointC2b T Λ b)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) : 0 ≤ Λ :=
  (norm_nonneg _).trans (hbC.bound s hs 0 (by norm_num) 0)

/-- `∇_v b_s` is `Λ`-Lipschitz under `AdjointC2b T Λ b` (`‖∇² b_s‖ ≤ Λ`; A.S5.10 helper). -/
theorem AdjointC2b.norm_vGrad_sub_le_of_mem {T Λ : ℝ} {b : ℝ → Phase → ℝ}
    (hbC : AdjointC2b T Λ b) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) (z z' : Phase) :
    ‖vGrad b s z - vGrad b s z'‖ ≤ Λ * ‖z - z'‖ := by
  have hC2 := hbC.contDiff s hs
  have hD : ContDiff ℝ 1 (fderiv ℝ (b s)) := hC2.fderiv_right (m := 1) (by norm_num)
  have hdiff : ∀ y, DifferentiableAt ℝ (fderiv ℝ (b s)) y := fun y =>
    hD.differentiable (by norm_num) y
  have hbd : ∀ y ∈ (Set.univ : Set Phase), ‖fderiv ℝ (fderiv ℝ (b s)) y‖ ≤ Λ := fun y _ => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hbC.bound s hs 2 le_rfl y
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => hdiff y) hbd
    convex_univ (Set.mem_univ z') (Set.mem_univ z)
  rw [vGrad_eq_velGrad_of_differentiableAt (hC2.differentiable (by norm_num) z),
    vGrad_eq_velGrad_of_differentiableAt (hC2.differentiable (by norm_num) z'), ← map_sub]
  exact (norm_velGrad_le _).trans hmv

/-- Fubini for the adjoint source with a general kernel `Q` (A.S5.10 helper): if
`x ↦ ρ_s(x) ‖Q(y - x)‖` is integrable with integral `≤ C_Q` for every `y`, then
`∫ A^Q_s(x) dμ_s = ∫ ψ_s · (Q ∗ ρ_s) dμ_s`, `ψ_s = ∇_v b_s` bounded and continuous. -/
theorem VPBounds.integral_adjointSourceQ_eq (hb : VPBounds ω f s c' C) (hc' : 0 < c')
    {Q : Pos → Pos} (hQm : Measurable Q) {CQ : ℝ}
    (hQi : ∀ y, Integrable (fun x => spatialDensity f s x * ‖Q (y - x)‖))
    (hQb : ∀ y, ∫ x, spatialDensity f s x * ‖Q (y - x)‖ ≤ CQ)
    {b : ℝ → Phase → ℝ} {Λ : ℝ} (hψc : Continuous (vGrad b s))
    (hψ : ∀ z, ‖vGrad b s z‖ ≤ Λ) :
    ∫ z, adjointSourceQ Q f b s z.1 ∂(vlasovMeasure f s) =
      ∫ z, inner ℝ (vGrad b s z) (∫ x, spatialDensity f s x • Q (z.1 - x))
        ∂(vlasovMeasure f s) := by
  set μ := vlasovMeasure f s with hμ
  have := hb.isProbabilityMeasure_vlasovMeasure
  set ψ := vGrad b s with hψdef
  have hQy : ∀ y : Pos, StronglyMeasurable (fun x : Pos => Q (y - x)) := fun y =>
    (hQm.comp (measurable_const.sub measurable_id)).stronglyMeasurable
  have hQμ : ∀ y : Pos, Integrable (fun z : Phase => Q (y - z.1)) μ := fun y =>
    hb.integrable_vlasovMeasure_fst hc' (hQy y) (hQi y)
  have hQμn : ∀ y : Pos, ∫ z, ‖Q (y - z.1)‖ ∂μ ≤ CQ := fun y => by
    rw [hb.integral_vlasovMeasure_fst hc' (G := fun x => ‖Q (y - x)‖) (hQy y).norm
      (by simpa using hQi y)]
    simpa [smul_eq_mul] using hQb y
  set F : Phase → Phase → ℝ := fun z z' => inner ℝ (Q (z'.1 - z.1)) (ψ z') * f s z' with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.mul (Measurable.inner ?_ ?_) ?_
    · exact hQm.comp ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))
    · exact hψc.measurable.comp measurable_snd
    · exact hb.continuous_f.measurable.comp measurable_snd
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψ 0)
  have hFb : ∀ z z', ‖F z z'‖ ≤ Λ * f s z' * ‖Q (z'.1 - z.1)‖ := by
    intro z z'
    simp only [hF]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb.pos z').le]
    calc |inner ℝ (Q (z'.1 - z.1)) (ψ z')| * f s z' ≤ (‖Q (z'.1 - z.1)‖ * Λ) * f s z' :=
          mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hψ z') (norm_nonneg _))) (hb.pos z').le
      _ = _ := by ring
  have hint : Integrable (Function.uncurry F) (μ.prod volume) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun z' => ?_
      refine ((hQμ z'.1).norm.const_mul (Λ * f s z')).mono'
        (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      exact hFb z z'
    · refine (hb.integrable_f.const_mul (Λ * CQ)).mono'
        (hFm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ z, ‖Function.uncurry F (z, z')‖ ∂μ ≤ ∫ z, Λ * f s z' * ‖Q (z'.1 - z.1)‖ ∂μ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((hQμ z'.1).norm.const_mul _) (Filter.Eventually.of_forall fun z => hFb z z')
        _ = Λ * f s z' * ∫ z, ‖Q (z'.1 - z.1)‖ ∂μ := integral_const_mul _ _
        _ ≤ Λ * f s z' * CQ :=
            mul_le_mul_of_nonneg_left (hQμn z'.1) (mul_nonneg hΛ (hb.pos z').le)
        _ = Λ * CQ * f s z' := by ring
  calc ∫ z, adjointSourceQ Q f b s z.1 ∂μ = ∫ z, (∫ z', F z z') ∂μ := rfl
    _ = ∫ z', ∫ z, F z z' ∂μ := integral_integral_swap hint
    _ = ∫ z', f s z' • inner ℝ (ψ z') (∫ x, spatialDensity f s x • Q (z'.1 - x)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
        simp only [hF]
        rw [integral_mul_const, smul_eq_mul, mul_comm]
        congr 1
        rw [← hb.integral_vlasovMeasure_fst hc' (hQy z'.1) (hQi z'.1),
          ← integral_inner (hQμ z'.1)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => real_inner_comm _ _)
    _ = _ := (integral_vlasovMeasure_eq_smul hb _).symm

/-- For bounded measurable `G`, `ρ_s ‖G‖` is integrable (A.S5.10 helper). -/
theorem VPBounds.integrable_rho_mul_norm_of_le (hb : VPBounds ω f s c' C)
    {E : Type*} [NormedAddCommGroup E] {G : Pos → E} (hGm : AEStronglyMeasurable G)
    {CG : ℝ} (hG : ∀ y, ‖G y‖ ≤ CG) :
    Integrable (fun y => spatialDensity f s y * ‖G y‖) := by
  refine (hb.integrable_rho.mul_const CG).mono' (hb.integrable_rho.aestronglyMeasurable.mul
    hGm.norm) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb.rho_nonneg y) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hG y) (hb.rho_nonneg y)

/-- For bounded measurable `G`, `∫ ρ_s ‖G‖ ≤ sup ‖G‖` (A.S5.10 helper). -/
theorem VPBounds.integral_rho_mul_norm_le (hb : VPBounds ω f s c' C)
    {E : Type*} [NormedAddCommGroup E] {G : Pos → E} (hGm : AEStronglyMeasurable G)
    {CG : ℝ} (hG : ∀ y, ‖G y‖ ≤ CG) :
    ∫ y, spatialDensity f s y * ‖G y‖ ≤ CG := by
  calc ∫ y, spatialDensity f s y * ‖G y‖ ≤ ∫ y, spatialDensity f s y * CG :=
        integral_mono (hb.integrable_rho_mul_norm_of_le hGm hG) (hb.integrable_rho.mul_const CG)
          fun y => mul_le_mul_of_nonneg_left (hG y) (hb.rho_nonneg y)
    _ = CG := by rw [integral_mul_const, hb.integral_spatialDensity, one_mul]

/-- `K_ε` is odd (A.S5.10 helper). -/
theorem maxCutoffKernel_neg_apply (ω ε : ℝ) (x : Pos) :
    maxCutoffKernel ω ε (-x) = -maxCutoffKernel ω ε x := by
  simp [maxCutoffKernel]

/-- The cutoff field `E^ε_s` is strongly measurable (A.S5.10 helper). -/
theorem VPBounds.stronglyMeasurable_cutoffSelfField (hb : VPBounds ω f s c' C) (hc' : 0 < c')
    {N : ℕ} (hε : 0 < shortCutoff N) : StronglyMeasurable (cutoffSelfField ω f N s) := by
  have hm : StronglyMeasurable (fun p : Pos × Pos =>
      spatialDensity f s p.2 • maxCutoffKernel ω (shortCutoff N) (p.1 - p.2)) := by
    refine Measurable.stronglyMeasurable ?_
    exact ((hb.continuous_rho hc').measurable.comp measurable_snd).smul
      ((continuous_maxCutoffKernel_of_pos ω hε).measurable.comp (measurable_fst.sub measurable_snd))
  exact hm.integral_prod_right' (ν := (volume : Measure Pos))

/-- `‖E^ε_s‖ ≤ ε^{-2}` (A.S5.10 helper). -/
theorem VPBounds.norm_cutoffSelfField_le (hb : VPBounds ω f s c' C) (hω : ω ∈ ({1, -1} : Set ℝ))
    {N : ℕ} (hε : 0 < shortCutoff N) (x : Pos) :
    ‖cutoffSelfField ω f N s x‖ ≤ (shortCutoff N ^ 2)⁻¹ := by
  unfold cutoffSelfField
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := hb.integral_rho_mul_norm_le (G := fun y => maxCutoffKernel ω (shortCutoff N) (x - y))
    ((continuous_maxCutoffKernel_of_pos ω hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
    (fun y => norm_maxCutoffKernel_le hω hε _)
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)) h
  simp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.rho_nonneg y)]

/-- The adjoint source for a measurable kernel is strongly measurable (A.S5.10 helper). -/
theorem stronglyMeasurable_adjointSourceQ {Q : Pos → Pos} (hQm : Measurable Q)
    {b : ℝ → Phase → ℝ} (hψc : Continuous (vGrad b s)) (hfc : Continuous (f s)) :
    StronglyMeasurable (adjointSourceQ Q f b s) := by
  have hm : StronglyMeasurable (fun p : Pos × Phase =>
      inner ℝ (Q (p.2.1 - p.1)) (vGrad b s p.2) * f s p.2) := by
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.mul (Measurable.inner ?_ ?_) ?_
    · exact hQm.comp ((measurable_fst.comp measurable_snd).sub measurable_fst)
    · exact hψc.measurable.comp measurable_snd
    · exact hfc.measurable.comp measurable_snd
  exact hm.integral_prod_right' (ν := (volume : Measure Phase))

/-- `|A^Q_s(x)| ≤ Λ ∫ f_s(z') ‖Q(z'.1 - x)‖` (A.S5.10 helper). -/
theorem VPBounds.abs_adjointSourceQ_le (hb : VPBounds ω f s c' C) {Q : Pos → Pos}
    {b : ℝ → Phase → ℝ} {Λ : ℝ} (hψ : ∀ z, ‖vGrad b s z‖ ≤ Λ) (x : Pos)
    (hi : Integrable (fun z' : Phase => f s z' * ‖Q (z'.1 - x)‖)) :
    |adjointSourceQ Q f b s x| ≤ Λ * ∫ z' : Phase, f s z' * ‖Q (z'.1 - x)‖ := by
  unfold adjointSourceQ
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul Λ) (Filter.Eventually.of_forall fun z' => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb.pos z').le]
  calc |inner ℝ (Q (z'.1 - x)) (vGrad b s z')| * f s z' ≤ (‖Q (z'.1 - x)‖ * Λ) * f s z' :=
        mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hψ z') (norm_nonneg _))) (hb.pos z').le
    _ = _ := by ring

/-- The integrand of `A^Q_s(x)` is integrable when `f_s ‖Q(· - x)‖` is (A.S5.10 helper). -/
theorem VPBounds.integrable_adjointSourceQ_integrand (hb : VPBounds ω f s c' C) {Q : Pos → Pos}
    (hQm : Measurable Q) {b : ℝ → Phase → ℝ} {Λ : ℝ} (hψc : Continuous (vGrad b s))
    (hψ : ∀ z, ‖vGrad b s z‖ ≤ Λ) (x : Pos)
    (hi : Integrable (fun z' : Phase => f s z' * ‖Q (z'.1 - x)‖)) :
    Integrable (fun z' : Phase => inner ℝ (Q (z'.1 - x)) (vGrad b s z') * f s z') := by
  refine (hi.const_mul Λ).mono' ?_ (Filter.Eventually.of_forall fun z' => ?_)
  · exact ((Measurable.inner (hQm.comp (measurable_fst.sub_const x)) hψc.measurable).mul
      hb.continuous_f.measurable).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb.pos z').le]
    calc |inner ℝ (Q (z'.1 - x)) (vGrad b s z')| * f s z' ≤ (‖Q (z'.1 - x)‖ * Λ) * f s z' :=
          mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hψ z') (norm_nonneg _))) (hb.pos z').le
      _ = _ := by ring

/-- Oddness estimate for a vector field (vector version of `field_sub_cutoff_aux`):
`|∫ (K - K_ε)(y - x) · g(y) dy| ≤ 3 L |B₁| ε²` for `g` continuous and `L`-Lipschitz
(A.S5.10 helper). -/
theorem abs_integral_inner_kernelDefect_le {ω ε : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε)
    {g : Pos → Pos} (hgc : Continuous g) {L : ℝ}
    (hL : ∀ a b, ‖g a - g b‖ ≤ L * ‖a - b‖) (x : Pos) :
    |∫ y, inner ℝ (kernelDefect ω ε (y - x)) (g y)| ≤
      (3 * L * (volume : Measure Pos).real (Metric.ball 0 1)) * ε ^ 2 := by
  set G := kernelDefect ω ε with hG
  have hGi : Integrable G := integrable_kernelDefect hω hε
  have hGm : Measurable G := measurable_kernelDefect ω ε
  have h1 : ∫ y, inner ℝ (G (y - x)) (g y) = ∫ z, inner ℝ (G z) (g (z + x)) := by
    rw [← integral_sub_right_eq_self (fun z => inner ℝ (G z) (g (z + x))) x]
    simp
  set h : Pos → ℝ := fun z => (Set.Iio ε).indicator (fun r : ℝ => r⁻¹) ‖z‖ with hh
  have hhi : Integrable h := radial_inv_integrable
  have hbd : ∀ z, ‖inner ℝ (G z) (g (z + x) - g x)‖ ≤ (2 * L) * h z := by
    intro z
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := hL (z + x) x
    have h2 := kernelDefect_norm_le hω hε z
    simp only [add_sub_cancel_right] at h1
    by_cases hz : ‖z‖ < ε
    · rw [Set.indicator_of_mem (by exact hz)] at h2
      simp only [hh, Set.indicator_of_mem (by exact hz : ‖z‖ ∈ Set.Iio ε)]
      calc ‖G z‖ * ‖g (z + x) - g x‖ ≤ (2 * ‖z‖⁻¹ ^ 2) * (L * ‖z‖) :=
            mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
        _ = 2 * L * ‖z‖⁻¹ := by
            rcases eq_or_ne ‖z‖ 0 with h0 | h0
            · simp [h0]
            · field_simp
    · have : G z = 0 := kernelDefect_eq_zero (not_lt.1 hz)
      simp [hh, this, Set.indicator_of_notMem (by exact hz : ‖z‖ ∉ Set.Iio ε)]
  have hmeas : AEStronglyMeasurable (fun z => inner ℝ (G z) (g (z + x) - g x)) volume :=
    hGm.aestronglyMeasurable.inner
      (((hgc.comp (continuous_id.add continuous_const)).sub continuous_const).aestronglyMeasurable)
  have hi1 : Integrable (fun z => inner ℝ (G z) (g (z + x) - g x)) :=
    Integrable.mono' (hhi.const_mul (2 * L)) hmeas (Filter.Eventually.of_forall hbd)
  have hi2 : Integrable (fun z => inner ℝ (G z) (g x)) := hGi.inner_const (g x)
  have h0 : ∫ z, inner ℝ (G z) (g x) = 0 := by
    calc ∫ z, inner ℝ (G z) (g x) = ∫ z, inner ℝ (g x) (G z) :=
          integral_congr_ae (Filter.Eventually.of_forall fun z => real_inner_comm _ _)
      _ = inner ℝ (g x) (∫ z, G z) := integral_inner hGi (g x)
      _ = 0 := by rw [hG, integral_kernelDefect, inner_zero_right]
  have h3 : ∫ z, inner ℝ (G z) (g (z + x)) = ∫ z, inner ℝ (G z) (g (z + x) - g x) := by
    have : ∀ z, inner ℝ (G z) (g (z + x)) =
        inner ℝ (G z) (g (z + x) - g x) + inner ℝ (G z) (g x) := fun z => by
      rw [← inner_add_right, sub_add_cancel]
    simp_rw [this]
    rw [integral_add hi1 hi2, h0, add_zero]
  rw [h1, h3, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hhi.const_mul (2 * L))
    (Filter.Eventually.of_forall hbd)).trans (le_of_eq ?_)
  rw [integral_const_mul, hh, radial_inv_integral hε]
  ring

/-- `y ↦ f_s(y, w) ∇_v b_s(y, w)` is Lipschitz with constant `(C² + C) Λ e^{-c'|w|}`
(`|∇_x f_s| ≤ C f_s ≤ C² e^{-c'|w|}`, `‖∇² b_s‖ ≤ Λ`; A.S5.10 helper). -/
theorem VPBounds.norm_f_smul_vGrad_sub_le (hb : VPBounds ω f s c' C) {T Λ : ℝ}
    {b : ℝ → Phase → ℝ} (hbC : AdjointC2b T Λ b) (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (w y y' : Pos) :
    ‖f s (y, w) • vGrad b s (y, w) - f s (y', w) • vGrad b s (y', w)‖ ≤
      ((C * C + C) * Λ * Real.exp (-(c' * ‖w‖))) * ‖y - y'‖ := by
  have hΛ := hbC.nonneg_of_mem hs
  have hC0 := hb.C_pos
  have e : f s (y, w) • vGrad b s (y, w) - f s (y', w) • vGrad b s (y', w) =
      (f s (y, w) - f s (y', w)) • vGrad b s (y, w) +
        f s (y', w) • (vGrad b s (y, w) - vGrad b s (y', w)) := by
    rw [sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb.pos _).le]
  have h1 := hb.f_lipschitz_x w y y'
  have h2 := hbC.norm_vGrad_le_of_mem hs (y, w)
  have h3 := hbC.norm_vGrad_sub_le_of_mem hs (y, w) (y', w)
  have h4 : ‖(y, w) - (y', w)‖ = ‖y - y'‖ := by simp [Prod.norm_def]
  have h5 := hb.decay (y', w)
  rw [h4] at h3
  calc |f s (y, w) - f s (y', w)| * ‖vGrad b s (y, w)‖ +
        f s (y', w) * ‖vGrad b s (y, w) - vGrad b s (y', w)‖ ≤
      (C * C * Real.exp (-(c' * ‖w‖)) * ‖y - y'‖) * Λ +
        (C * Real.exp (-(c' * ‖w‖))) * (Λ * ‖y - y'‖) :=
        add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
          (mul_le_mul h5 h3 (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- `y ↦ ρ_s(y) ‖K(y - x)‖` is integrable (A.S5.10 helper). -/
theorem VPBounds.integrable_rho_mul_norm_coulombKernel_sub (hb : VPBounds ω f s c' C)
    (hc' : 0 < c') (x : Pos) :
    Integrable (fun y => spatialDensity f s y * ‖coulombKernel ω (y - x)‖) := by
  refine (hb.integrable_rho_mul_norm_coulombKernel hc' x).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [norm_coulombKernel_eq, norm_coulombKernel_eq, norm_sub_rev]

/-- `|A_s(x)| ≤ Λ |ω| (4π R + 1)`, `R = C ∫ e^{-c'|v|}` (A.S5.10 helper). -/
theorem VPBounds.abs_adjointSource_le (hb : VPBounds ω f s c' C) (hc' : 0 < c')
    {b : ℝ → Phase → ℝ} {Λ : ℝ} (hψ : ∀ z, ‖vGrad b s z‖ ≤ Λ) (x : Pos) :
    |adjointSource ω f b s x| ≤
      Λ * (|ω| * (4 * Real.pi * (C * ∫ v : Pos, Real.exp (-(c' * ‖v‖))) + 1)) := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψ 0)
  have hGm : StronglyMeasurable (fun y => coulombKernel ω (y - x)) :=
    ((measurable_coulombKernel ω).comp (measurable_id.sub_const x)).stronglyMeasurable
  have hGi := hb.integrable_rho_mul_norm_coulombKernel_sub hc' x
  refine (hb.abs_adjointSourceQ_le (Q := coulombKernel ω) hψ x
    (hb.integrable_f_mul_norm_fst hc' hGm hGi)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hΛ
  have h1 := hb.integral_f_smul_fst hc' (G := fun y => ‖coulombKernel ω (y - x)‖) hGm.norm
    (by simpa using hGi)
  simp only [smul_eq_mul] at h1
  rw [h1]
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    (hb.integral_rho_mul_norm_coulombKernel_le hc' x)
  simp only
  rw [norm_coulombKernel_eq, norm_coulombKernel_eq, norm_sub_rev]

end Helpers

/-- A.S5.10 piece (one particle): along the particle flow,
`d/dr b_{s+r}(z_i(r))|_{r=0} = -A_s(x_i) + ∇_v b_s(z_i)·(F_i - E_s(x_i))`: chain rule for the
jointly `C¹` map `(s, z) ↦ b_s(z)` with `ż_i = (v_i, F_i)`, split
`(1, (v, F)) = (1, (v, E)) + (0, (0, F - E))`, the adjoint equation for the first and
`gradient_slice_eq` for the second. -/
theorem hasDerivAt_adjoint_particle {ω T : ℝ} {f b : ℝ → Phase → ℝ}
    (hbe : IsAdjointEquation ω f T b) {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (Z : Config N) (i : Fin N) :
    HasDerivAt (fun r => b (s + r) (Φ r Z i))
      (-adjointSource ω f b s (Z i).1 + inner ℝ (vGrad b s (Z i)) (forceDefect ω f s Z i)) 0 := by
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  have hs' : (s, Z i) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) := ⟨hs, trivial⟩
  have hBd : HasFDerivAt B (fderiv ℝ B (s, Z i)) (s, Z i) :=
    ((hbe.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hs')).hasFDerivAt
  set F := particleForce (maxCutoffKernel ω (shortCutoff N)) Z i with hF
  set E := selfField ω f s (Z i).1 with hE
  have hγ : HasDerivAt (fun r : ℝ => (s + r, Φ r Z i)) ((1 : ℝ), ((Z i).2, F)) 0 := by
    have h1 := hasDerivAt_pi.1 (hΦ.deriv Z 0) i
    rw [hΦ.zero] at h1
    exact ((hasDerivAt_id (0 : ℝ)).const_add s).prodMk h1
  have hcomp := hBd.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [hΦ.zero])
  set L := fderiv ℝ B (s, Z i) with hL
  have hsplit : ((1 : ℝ), ((Z i).2, F)) = ((1 : ℝ), ((Z i).2, E)) + ((0 : ℝ), ((0 : Pos), F - E)) := by
    ext <;> simp
  have heq := hbe.equation s hs (Z i).1 (Z i).2
  simp only [Prod.mk.eta] at heq
  have hin : HasFDerivAt (fun w : Pos => (s, ((Z i).1, w)))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) (Z i).2 :=
    (hasFDerivAt_const s _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hv : HasFDerivAt (fun w : Pos => b s ((Z i).1, w))
      (L.comp ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))))
      (Z i).2 := by
    have := hBd.comp (Z i).2 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hB] using this
  have hvg : inner ℝ (vGrad b s (Z i)) (F - E) = L (0, (0, F - E)) := by
    unfold vGrad gradient
    rw [hv.fderiv, InnerProductSpace.toDual_symm_apply]
    simp
  have hval : L ((1 : ℝ), ((Z i).2, F)) =
      -adjointSource ω f b s (Z i).1 + inner ℝ (vGrad b s (Z i)) (forceDefect ω f s Z i) := by
    rw [hsplit, map_add, hL, heq, ← hL, forceDefect, ← hF, ← hE, hvg]
  rw [← hval]
  simpa [Function.comp_def, hB] using hcomp

/-- A.S5.10 piece (mean term): `d/dr ∫ b_{s+r} dμ_{s+r}|_{r=0} = -∫ A_s(x) dμ_s`. Write
`μ_u = (χ_{u,0})_# μ_0` (`map_characteristic_eq`), so the integrand is `b_u(χ_{u,0} z)`, whose
`u`-derivative is `-A_u(X_{u,0} z)` (adjoint equation along the characteristic), bounded by
`C_A Λ` (`adjointSource_C2b`); differentiate under the integral
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_integral_adjoint {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ}
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    HasDerivAt (fun r => ∫ z, b (s + r) z ∂(vlasovMeasure f (s + r)))
      (-∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s)) 0 := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have hbt : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), VPBounds ω f t c' C := fun t ht =>
    hC fin hfin f hf h0 t ht
  have hsI : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hb := hbt s hsI
  have := hb.isProbabilityMeasure_vlasovMeasure
  have hΛ := hbC.nonneg_of_mem hsI
  -- transport of `μ_s` along the characteristics
  have hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), LipschitzWith (Real.toNNReal C) (selfField ω f t) := by
    intro t ht
    have hbt' := hbt t ht
    refine lipschitzWith_of_nnNorm_fderiv_le (hbt'.fieldContDiff.differentiable (by norm_num))
      fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hbt'.C_pos.le]
    exact hbt'.fderiv_field_le x
  have hχc : ∀ a a', Continuous (χ a a') := fun a a' =>
    (IsVlasovCharacteristic.continuous hω' hf hχ).comp
      (by fun_prop : Continuous fun z : Phase => (a, a', z))
  have hmap : ∀ u ∈ Set.Icc (-1 : ℝ) (T + 1),
      vlasovMeasure f u = (vlasovMeasure f s).map (χ u s) := fun u hu =>
    (map_characteristic_eq_of_lipschitzOn hω' hf hLip hχ hu hsI).symm
  -- the window `|r| < 1/2`
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hmemI : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), s + r ∈ Set.Ioo (-1 : ℝ) (T + 1) := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmemIcc : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), s + r ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun r hr => Set.Ioo_subset_Icc_self (hmemI r hr)
  set F : ℝ → Phase → ℝ := fun r z => b (s + r) (χ (s + r) s z) with hF
  set F' : ℝ → Phase → ℝ := fun r z => -adjointSource ω f b (s + r) (χ (s + r) s z).1 with hF'
  have heq : (fun r => ∫ z, b (s + r) z ∂(vlasovMeasure f (s + r))) =ᶠ[nhds 0]
      fun r => ∫ z, F r z ∂(vlasovMeasure f s) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    rw [hmap (s + r) (hmemIcc r hr), integral_map (hχc _ _).aemeasurable
      (hbC.contDiff (s + r) (hmemIcc r hr)).continuous.aestronglyMeasurable]
  -- the derivative along the characteristic (adjoint equation)
  have hderiv : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), ∀ z,
      HasDerivAt (fun r' => F r' z) (F' r z) r := by
    intro r hr z
    have hu := hmemI r hr
    set Bf : ℝ × Phase → ℝ := fun q => b q.1 q.2 with hBf
    have hBd : HasFDerivAt Bf (fderiv ℝ Bf (s + r, χ (s + r) s z)) (s + r, χ (s + r) s z) :=
      ((hbe.contDiffOn.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hu, trivial⟩)).hasFDerivAt
    have hγ : HasDerivAt (fun r' : ℝ => (s + r', χ (s + r') s z))
        ((1 : ℝ), ((χ (s + r) s z).2, selfField ω f (s + r) (χ (s + r) s z).1)) r := by
      have h1 : HasDerivAt (fun r' => χ (s + r') s z)
          ((χ (s + r) s z).2, selfField ω f (s + r) (χ (s + r) s z).1) r :=
        HasDerivAt.comp_const_add s r (f := fun u => χ u s z) (hχ.deriv s z (s + r))
      exact ((hasDerivAt_id r).const_add s).prodMk h1
    have hcomp := hBd.comp_hasDerivAt_of_eq r hγ rfl
    have heqn := hbe.equation (s + r) hu (χ (s + r) s z).1 (χ (s + r) s z).2
    simp only [Prod.mk.eta] at heqn
    rw [hBf] at hcomp
    rw [heqn] at hcomp
    exact hcomp
  -- the uniform bound on the derivative
  set CK := |ω| * (4 * Real.pi * (C * ∫ v : Pos, Real.exp (-(c' * ‖v‖))) + 1) with hCK
  have hbound : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), ∀ z, ‖F' r z‖ ≤ Λ * CK := by
    intro r hr z
    rw [hF', norm_neg, Real.norm_eq_abs]
    exact (hbt (s + r) (hmemIcc r hr)).abs_adjointSource_le hc'
      (hbC.norm_vGrad_le_of_mem (hmemIcc r hr)) _
  have hψc := continuous_vGrad_of_contDiff_two (hbC.contDiff s hsI)
  have hAm : StronglyMeasurable (adjointSource ω f b s) :=
    stronglyMeasurable_adjointSourceQ (Q := coulombKernel ω) (measurable_coulombKernel ω) hψc
      hb.continuous_f
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := vlasovMeasure f s)
    (F := F) (F' := F') (x₀ := 0) (bound := fun _ => Λ * CK)
    (Metric.ball_mem_nhds (0 : ℝ) hδ)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
      exact ((hbC.contDiff (s + r) (hmemIcc r hr)).continuous.comp
        (hχc _ _)).aestronglyMeasurable)
    (by
      refine Integrable.of_bound ((hbC.contDiff (s + 0) (by simpa using hsI)).continuous.comp
        (hχc _ _)).aestronglyMeasurable Λ (Filter.Eventually.of_forall fun z => ?_)
      have := hbC.bound (s + 0) (by simpa using hsI) 0 (by norm_num) (χ (s + 0) s z)
      rw [norm_iteratedFDeriv_zero] at this
      exact this)
    ((hAm.comp_measurable ((hχc (s + 0) s).measurable.fst)).aestronglyMeasurable.neg.congr
      (Filter.Eventually.of_forall fun z => by simp [hF', add_zero]))
    (Filter.Eventually.of_forall fun z r hr => hbound r hr z)
    (integrable_const _)
    (Filter.Eventually.of_forall fun z r hr => hderiv r hr z)
  refine (key.2.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hF', add_zero, hχ.self]

/-- A.S5.10 piece (Fubini): `∫ A_s(x) dμ_s = ∫ ∇_v b_s · E_s dμ_s`, since
`∫ K(y - x) ρ_s(x) dx = E_s(y)` (integrability: `∫ |K(y - x)| ρ_s(x) dx ≤ C`). -/
theorem integral_adjointSource_eq {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ}
    (hbC : AdjointC2b T Λ b) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    ∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s) =
      ∫ z, inner ℝ (vGrad b s z) (selfField ω f s z.1) ∂(vlasovMeasure f s) := by
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  have hb := hC fin hfin f hf h0 s hs
  exact hb.integral_adjointSourceQ_eq hc' (measurable_coulombKernel ω)
    (hb.integrable_rho_mul_norm_coulombKernel hc') (hb.integral_rho_mul_norm_coulombKernel_le hc')
    (continuous_vGrad_of_contDiff_two (hbC.contDiff s hs)) (hbC.norm_vGrad_le_of_mem hs)

/-- A.S5.10 piece (assembly of the derivative): `fluctDeriv` is the derivative of `fluctSum`
along the flow (sum of `hasDerivAt_adjoint_particle` over `i`, minus `N` times
`hasDerivAt_integral_adjoint`, rewritten with `integral_adjointSource_eq`). -/
theorem fluctSum_hasDNDerivAt {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ}
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {N : ℕ} (hN : 2 ≤ N)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z (fluctDeriv ω f b s Z) := by
  have _hN2 : 2 ≤ N := hN
  have hsI : s ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsI' : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI := hasDerivAt_integral_adjoint hω hT hc hfin hf h0 hbe hbC hs
  have heq := integral_adjointSource_eq hω hT hc hfin hf h0 hbC hsI'
  unfold HasDNDerivAt fluctSum fluctDeriv
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (hasDerivAt_adjoint_particle hbe hΦ hsI Z i).sub hI)
  convert hsum using 1
  · funext r
    simp only [Finset.sum_apply, Pi.sub_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [heq]
    ring

/-- A.S5.10 piece (Hoeffding decomposition of the pair sum, pure algebra): for odd `Q`,
`∑_i ψ(z_i)·F^Q_i = (1/N) ∑_{i<j} U^Q(z_i,z_j) + ((N-1)/N) ∑_i Π₂h(z_i) - ((N-1)/2) Π₁Π₂h`
(`∑_{i≠j}` by pairs, `h^Q` symmetric, `projFirst_hQ_eq_projSecond`). -/
theorem sum_inner_force_eq_pairs (μ : Measure Phase) (ψ : Phase → Pos) {Q : Pos → Pos}
    (hQodd : ∀ x, Q (-x) = -Q x) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    ∑ i, inner ℝ (ψ (Z i)) (particleForce Q Z i) =
      (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, UQ μ ψ Q (Z i) (Z j) +
        ((N : ℝ) - 1) / N * ∑ i, projSecond μ (hQ ψ Q) (Z i) -
        ((N : ℝ) - 1) / 2 * ∫ w, projSecond μ (hQ ψ Q) w ∂μ := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact this.ne'
  set g : Phase → ℝ := projSecond μ (hQ ψ Q) with hg
  set c : ℝ := ∫ w, g w ∂μ with hc
  set P : Fin N → Fin N → ℝ := fun i j => inner ℝ (ψ (Z i)) (Q ((Z i).1 - (Z j).1)) with hP
  have hS1 : ∑ i, inner ℝ (ψ (Z i)) (particleForce Q Z i) =
      (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, (P i j + P j i) := by
    rw [← sum_erase_eq_sum_Ioi P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [particleForce, inner_smul_right, inner_sum, hP]
  have hU : ∀ i j, UQ μ ψ Q (Z i) (Z j) = (P i j + P j i) - (g (Z i) + g (Z j)) + c := by
    intro i j
    unfold UQ
    rw [projFirst_hQ_eq_projSecond μ hQodd]
    have : Q ((Z j).1 - (Z i).1) = -Q ((Z i).1 - (Z j).1) := by rw [← hQodd, neg_sub]
    simp only [hQ, hP, inner_sub_left, this, inner_neg_right]
    ring
  have hS3 : ∑ i, ∑ j ∈ Finset.Ioi i, (g (Z i) + g (Z j)) = ((N : ℝ) - 1) * ∑ i, g (Z i) := by
    rw [← sum_erase_eq_sum_Ioi (fun i (_ : Fin N) => g (Z i))]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub hN, Nat.cast_one, Finset.mul_sum]
  have hS4 : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (1 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have h := sum_erase_eq_sum_Ioi (fun (_ _ : Fin N) => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    rw [Nat.cast_sub hN, Nat.cast_one, ← Finset.sum_mul] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hS5 : ∑ i, ∑ j ∈ Finset.Ioi i, UQ μ ψ Q (Z i) (Z j) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (P i j + P j i) - ((N : ℝ) - 1) * ∑ i, g (Z i) +
        c * ((N : ℝ) * ((N : ℝ) - 1) / 2) := by
    rw [← hS3, ← hS4, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hU]
    ring
  rw [hS1, hS5]
  field_simp
  ring

/-- A.S5.10 piece (first projection for `ψ = ∇_v b`): `Π₂ h^{K_ε}(z) = ψ(z)·E^ε(x) + A^ε(x)`,
`A^ε = adjointSourceQ K_ε` (split `h = ψ(z)·K_ε(x - x') - ψ(z')·K_ε(x - x')`, oddness). -/
theorem projSecond_hQ_vGrad {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ}
    (hbC : AdjointC2b T Λ b) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) {N : ℕ} (hN : 1 ≤ N)
    (z : Phase) :
    projSecond (vlasovMeasure f s) (hQ (vGrad b s) (maxCutoffKernel ω (shortCutoff N))) z =
      inner ℝ (vGrad b s z) (cutoffSelfField ω f N s z.1) +
        adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s z.1 := by
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  have hb := hC fin hfin f hf h0 s hs
  have := hb.isProbabilityMeasure_vlasovMeasure
  have hε : 0 < shortCutoff N := shortCutoff_pos_of_one_le hN
  set K := maxCutoffKernel ω (shortCutoff N) with hK
  have hKc : Continuous K := continuous_maxCutoffKernel_of_pos ω hε
  have hKb : ∀ x, ‖K x‖ ≤ (shortCutoff N ^ 2)⁻¹ := norm_maxCutoffKernel_le hω hε
  have hψc := continuous_vGrad_of_contDiff_two (hbC.contDiff s hs)
  have hψb := hbC.norm_vGrad_le_of_mem hs
  have hKz : Continuous (fun z' : Phase => K (z.1 - z'.1)) :=
    hKc.comp (continuous_const.sub continuous_fst)
  have hI1 : Integrable (fun z' : Phase => K (z.1 - z'.1)) (vlasovMeasure f s) :=
    Integrable.of_bound hKz.aestronglyMeasurable _ (Filter.Eventually.of_forall fun z' => hKb _)
  have hI2 : Integrable (fun z' : Phase => inner ℝ (vGrad b s z') (K (z.1 - z'.1)))
      (vlasovMeasure f s) := by
    refine Integrable.of_bound (hψc.inner hKz).aestronglyMeasurable (Λ * (shortCutoff N ^ 2)⁻¹)
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z') (hKb _) (norm_nonneg _)
      ((norm_nonneg _).trans (hψb z')))
  unfold projSecond hQ
  simp only [inner_sub_left]
  rw [integral_sub (hI1.const_inner (vGrad b s z)) hI2, integral_inner hI1, sub_eq_add_neg]
  congr 1
  · congr 1
    exact hb.integral_vlasovMeasure_fst hc' (G := fun y => K (z.1 - y))
      (hKc.comp (continuous_const.sub continuous_id)).stronglyMeasurable
      (hb.integrable_rho_mul_norm_of_le
        (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable fun y => hKb _)
  · rw [← integral_neg, integral_vlasovMeasure_eq_smul hb]
    unfold adjointSourceQ
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp only [smul_eq_mul]
    have : K (z'.1 - z.1) = -K (z.1 - z'.1) := by rw [hK, ← maxCutoffKernel_neg_apply, neg_sub]
    rw [this, inner_neg_left, real_inner_comm]
    ring

/-- A.S5.10 piece (second projection): `Π₁Π₂ h^{K_ε} = 2 ∫ ψ·E^ε dμ_s` (Fubini, oddness; it
does not vanish since `∫ ∇_v b f dv ≠ 0`). -/
theorem integral_projSecond_hQ_vGrad {ω T c M B Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hT : 0 < T) (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {b : ℝ → Phase → ℝ} (hbC : AdjointC2b T Λ b) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ w, projSecond (vlasovMeasure f s) (hQ (vGrad b s) (maxCutoffKernel ω (shortCutoff N))) w
        ∂(vlasovMeasure f s) =
      2 * ∫ z, inner ℝ (vGrad b s z) (cutoffSelfField ω f N s z.1) ∂(vlasovMeasure f s) := by
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  have hb := hC fin hfin f hf h0 s hs
  have := hb.isProbabilityMeasure_vlasovMeasure
  have hε : 0 < shortCutoff N := shortCutoff_pos_of_one_le hN
  have hproj := fun z => projSecond_hQ_vGrad hω hT hc hfin hf h0 hbC hs hN z
  set K := maxCutoffKernel ω (shortCutoff N) with hK
  have hKc : Continuous K := continuous_maxCutoffKernel_of_pos ω hε
  have hKb : ∀ x, ‖K x‖ ≤ (shortCutoff N ^ 2)⁻¹ := norm_maxCutoffKernel_le hω hε
  have hψc := continuous_vGrad_of_contDiff_two (hbC.contDiff s hs)
  have hψb := hbC.norm_vGrad_le_of_mem hs
  have hΛ := hbC.nonneg_of_mem hs
  have hEm := hb.stronglyMeasurable_cutoffSelfField hc' hε
  have hEb := hb.norm_cutoffSelfField_le hω hε
  have hAm := stronglyMeasurable_adjointSourceQ (Q := K) (b := b) hKc.measurable hψc
    hb.continuous_f
  have hGm : ∀ x, StronglyMeasurable (fun y => K (y - x)) := fun x =>
    (hKc.comp (continuous_id.sub continuous_const)).stronglyMeasurable
  have hAb : ∀ x, |adjointSourceQ K f b s x| ≤ Λ * (shortCutoff N ^ 2)⁻¹ := by
    intro x
    have hGi := hb.integrable_rho_mul_norm_of_le (hGm x).aestronglyMeasurable
      (fun y => hKb (y - x))
    refine (hb.abs_adjointSourceQ_le hψb x
      (hb.integrable_f_mul_norm_fst hc' (hGm x) hGi)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hΛ
    have h1 := hb.integral_f_smul_fst hc' (G := fun y => ‖K (y - x)‖) (hGm x).norm
      (by simpa using hGi)
    simp only [smul_eq_mul] at h1
    rw [h1]
    exact hb.integral_rho_mul_norm_le (G := fun y => K (y - x)) (hGm x).aestronglyMeasurable
      (fun y => hKb _)
  have hI1 : Integrable (fun z : Phase => inner ℝ (vGrad b s z) (cutoffSelfField ω f N s z.1))
      (vlasovMeasure f s) := by
    refine Integrable.of_bound (hψc.aestronglyMeasurable.inner
      (hEm.comp_measurable measurable_fst).aestronglyMeasurable) (Λ * (shortCutoff N ^ 2)⁻¹)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hEb _) (norm_nonneg _) hΛ)
  have hI2 : Integrable (fun z : Phase => adjointSourceQ K f b s z.1) (vlasovMeasure f s) :=
    Integrable.of_bound (hAm.comp_measurable measurable_fst).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hAb _)
  rw [integral_congr_ae (Filter.Eventually.of_forall hproj), integral_add hI1 hI2, two_mul]
  congr 1
  exact hb.integral_adjointSourceQ_eq hc' hKc.measurable (CQ := (shortCutoff N ^ 2)⁻¹)
    (fun y => hb.integrable_rho_mul_norm_of_le
      (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable fun x => hKb (y - x))
    (fun y => hb.integral_rho_mul_norm_le
      (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable fun x => hKb (y - x))
    hψc hψb

/-- A.S5.10 piece (cutoff error of the source, "applied also to `∫ f_s ψ_s dv`", rev4 L820):
`|A_s(x) - A^ε_s(x)| ≤ C₀ ε²` with `C₀` depending on `ω, T, c, M, B, Λ`: componentwise
`field_sub_cutoff_aux` for the current `j(y) = ∫ ∇_w b_s(y,w) f_s(y,w) dw`, which is integrable,
bounded by `Λ ρ_s` and Lipschitz (`|∇_y(∇_w b f)| ≤ Λ(1 + C) f ≤ Λ(1 + C) C e^{-c'|w|}`). -/
theorem adjointSource_sub_cutoff_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C₀ : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, AdjointC2b T Λ b →
        ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ N : ℕ, 1 ≤ N → ∀ x : Pos,
          |adjointSource ω f b s x -
              adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s x| ≤
            C₀ * shortCutoff N ^ 2 := by
  intro ω hω T hT c hc M B Λ
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  set I₀ := ∫ v : Pos, Real.exp (-(c' * ‖v‖)) with hI₀
  set V := (volume : Measure Pos).real (Metric.ball 0 1) with hV
  refine ⟨3 * ((C * C + C) * Λ) * V * I₀, ?_⟩
  intro fin hfin f hf h0 b hbC s hs N hN x
  have hb := hC fin hfin f hf h0 s hs
  have hε : 0 < shortCutoff N := shortCutoff_pos_of_one_le hN
  set ε := shortCutoff N with hεdef
  set K := maxCutoffKernel ω ε with hK
  have hKc : Continuous K := continuous_maxCutoffKernel_of_pos ω hε
  have hKb : ∀ x, ‖K x‖ ≤ (ε ^ 2)⁻¹ := norm_maxCutoffKernel_le hω hε
  have hψc := continuous_vGrad_of_contDiff_two (hbC.contDiff s hs)
  have hψb := hbC.norm_vGrad_le_of_mem hs
  have hΛ := hbC.nonneg_of_mem hs
  have hC0 := hb.C_pos
  have hGmK : StronglyMeasurable (fun y => coulombKernel ω (y - x)) :=
    ((measurable_coulombKernel ω).comp (measurable_id.sub_const x)).stronglyMeasurable
  have hGiK : Integrable (fun y => spatialDensity f s y * ‖coulombKernel ω (y - x)‖) := by
    refine (hb.integrable_rho_mul_norm_coulombKernel hc' x).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [norm_coulombKernel_eq, norm_coulombKernel_eq, norm_sub_rev]
  have hGmε : StronglyMeasurable (fun y => K (y - x)) :=
    (hKc.comp (continuous_id.sub continuous_const)).stronglyMeasurable
  have hGiε : Integrable (fun y => spatialDensity f s y * ‖K (y - x)‖) :=
    hb.integrable_rho_mul_norm_of_le hGmε.aestronglyMeasurable (fun y => hKb _)
  have hint1 := hb.integrable_adjointSourceQ_integrand (measurable_coulombKernel ω) hψc hψb x
    (hb.integrable_f_mul_norm_fst hc' hGmK hGiK)
  have hint2 := hb.integrable_adjointSourceQ_integrand hKc.measurable hψc hψb x
    (hb.integrable_f_mul_norm_fst hc' hGmε hGiε)
  have hint3 : Integrable (fun z' : Phase =>
      inner ℝ (kernelDefect ω ε (z'.1 - x)) (vGrad b s z') * f s z') := by
    refine (hint1.sub hint2).congr (Filter.Eventually.of_forall fun z' => ?_)
    simp only [Pi.sub_apply, kernelDefect, inner_sub_left, sub_mul, hK]
  have hdiff : adjointSource ω f b s x - adjointSourceQ K f b s x =
      ∫ z', inner ℝ (kernelDefect ω ε (z'.1 - x)) (vGrad b s z') * f s z' := by
    unfold adjointSource adjointSourceQ
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp only [kernelDefect, inner_sub_left, sub_mul, hK]
  rw [hdiff, Measure.volume_eq_prod,
    integral_prod_symm _ (by simpa [Measure.volume_eq_prod] using hint3), ← Real.norm_eq_abs]
  have hbound : ∀ w : Pos, ‖∫ y, inner ℝ (kernelDefect ω ε ((y, w).1 - x)) (vGrad b s (y, w)) *
      f s (y, w)‖ ≤ (3 * ((C * C + C) * Λ) * V * ε ^ 2) * Real.exp (-(c' * ‖w‖)) := by
    intro w
    have heq : ∫ y, inner ℝ (kernelDefect ω ε ((y, w).1 - x)) (vGrad b s (y, w)) * f s (y, w) =
        ∫ y, inner ℝ (kernelDefect ω ε (y - x)) (f s (y, w) • vGrad b s (y, w)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        simp only [inner_smul_right]; ring)
    have hgc : Continuous (fun y : Pos => f s (y, w) • vGrad b s (y, w)) :=
      (hb.continuous_f.comp (Continuous.prodMk_left w)).smul
        (hψc.comp (Continuous.prodMk_left w))
    rw [heq, Real.norm_eq_abs]
    refine (abs_integral_inner_kernelDefect_le hω hε hgc
      (fun a a' => hb.norm_f_smul_vGrad_sub_le hbC hs w a a') x).trans (le_of_eq ?_)
    ring
  refine (norm_integral_le_of_norm_le ((integrable_exp_neg_norm hc').const_mul _)
    (Filter.Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-- A.S5.10 piece (arithmetic of steps (2)-(3)): `|fluctDeriv + 𝓡| ≤ C (1 + N ε²)`. Insert
`sum_inner_force_eq_pairs` into `fluctDeriv` (`forceDefect = F_i - E_s(x_i)`), use
`projSecond_hQ_vGrad`, `integral_projSecond_hQ_vGrad`: the remainder is
`∑_i [(A^ε - A)(x_i) + ψ(z_i)·(E^ε - E)(x_i)] + N ∫ ψ·(E - E^ε) dμ_s` (`O(N ε²)` by
`adjointSource_sub_cutoff_le`, `selfField_sub_cutoff_le`) plus
`-(1/N) ∑_i Π₂h(z_i) + ∫ ψ·E^ε dμ_s` (`O(1)`: `|ψ| ≤ Λ`, `|E^ε|, |A^ε| ≲ 1`). -/
theorem fluctDeriv_add_Rcal_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
          |fluctDeriv ω f b s Z + Rcal (vGrad b) ω f N s Z| ≤
            C * (1 + (N : ℝ) * shortCutoff N ^ 2) := by
  intro ω hω T hT c hc M B Λ
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨C₀, hC₀⟩ := adjointSource_sub_cutoff_le ω hω T hT c hc M B Λ
  obtain ⟨C₁, hC₁⟩ := selfField_sub_cutoff_le ω hω c' hc' C
  set CK := |ω| * (4 * Real.pi * (C * ∫ v : Pos, Real.exp (-(c' * ‖v‖))) + 1) with hCK
  set D₀ := max C₀ 0 with hD₀
  set D₁ := max C₁ 0 with hD₁
  refine ⟨(D₀ + 2 * |Λ| * D₁) + (2 * |Λ| * (|C| + D₁) + |Λ| * |CK| + D₀), ?_⟩
  intro fin hfin f hf h0 b hbe hbC N hN s hs Z
  have hsI : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hb := hC fin hfin f hf h0 s hsI
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε : 0 < shortCutoff N := shortCutoff_pos_of_one_le hN1
  have hε1 : shortCutoff N ≤ 1 := shortCutoff_le_one_of_one_le hN1
  have hε2 : shortCutoff N ^ 2 ≤ 1 := by nlinarith
  have hD₀0 : 0 ≤ D₀ := le_max_right _ _
  have hD₁0 : 0 ≤ D₁ := le_max_right _ _
  have hC0 := hb.C_pos
  have hΛ := hbC.nonneg_of_mem hsI
  have hψc := continuous_vGrad_of_contDiff_two (hbC.contDiff s hsI)
  have hψb := hbC.norm_vGrad_le_of_mem hsI
  have := hb.isProbabilityMeasure_vlasovMeasure
  -- the field bounds
  have hEε : ∀ x, ‖selfField ω f s x - cutoffSelfField ω f N s x‖ ≤ D₁ * shortCutoff N ^ 2 :=
    fun x => (hC₁ f s hb (shortCutoff N) hε hε1 x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hEεb : ∀ x, ‖cutoffSelfField ω f N s x‖ ≤ C + D₁ := by
    intro x
    have h1 := hEε x
    have h2 := hb.field_le x
    have h3 : ‖cutoffSelfField ω f N s x‖ ≤
        ‖selfField ω f s x‖ + ‖selfField ω f s x - cutoffSelfField ω f N s x‖ := by
      have := norm_sub_le (selfField ω f s x) (selfField ω f s x - cutoffSelfField ω f N s x)
      simpa using this
    nlinarith
  have hA : ∀ x, |adjointSource ω f b s x -
      adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s x| ≤ D₀ * shortCutoff N ^ 2 :=
    fun x => (hC₀ fin hfin f hf h0 b hbC s hsI N hN1 x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hAb : ∀ x, |adjointSource ω f b s x| ≤ Λ * CK := fun x => hb.abs_adjointSource_le hc' hψb x
  have hAεb : ∀ x, |adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s x| ≤ Λ * CK + D₀ := by
    intro x
    have h1 := hA x
    have h2 := hAb x
    have h3 := abs_sub_abs_le_abs_sub (adjointSource ω f b s x)
      (adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s x)
    rw [abs_sub_comm] at h1
    have h4 := abs_sub_abs_le_abs_sub (adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s x)
      (adjointSource ω f b s x)
    nlinarith
  -- the projections
  have hKodd : ∀ x, maxCutoffKernel ω (shortCutoff N) (-x) = -maxCutoffKernel ω (shortCutoff N) x :=
    maxCutoffKernel_neg_apply ω (shortCutoff N)
  have hpairs := sum_inner_force_eq_pairs (vlasovMeasure f s) (vGrad b s) hKodd hN1 Z
  have hproj := fun z => projSecond_hQ_vGrad hω hT hc hfin hf h0 hbC hsI hN1 z
  have hcint := integral_projSecond_hQ_vGrad hω hT hc hfin hf h0 hbC hsI hN1
  -- integrals against `μ_s`
  have hEm : StronglyMeasurable (cutoffSelfField ω f N s) := hb.stronglyMeasurable_cutoffSelfField hc' hε
  have hEc : Continuous (selfField ω f s) := hb.fieldContDiff.continuous
  have hI1 : Integrable (fun z : Phase => inner ℝ (vGrad b s z) (selfField ω f s z.1))
      (vlasovMeasure f s) := by
    refine Integrable.of_bound (hψc.inner (hEc.comp continuous_fst)).aestronglyMeasurable (Λ * C)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hb.field_le _) (norm_nonneg _) hΛ)
  have hI2 : Integrable (fun z : Phase => inner ℝ (vGrad b s z) (cutoffSelfField ω f N s z.1))
      (vlasovMeasure f s) := by
    refine Integrable.of_bound (hψc.aestronglyMeasurable.inner
      (hEm.comp_measurable measurable_fst).aestronglyMeasurable) (Λ * (C + D₁))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hEεb _) (norm_nonneg _) hΛ)
  set I := ∫ z, inner ℝ (vGrad b s z) (selfField ω f s z.1) ∂(vlasovMeasure f s) with hIdef
  set Iε := ∫ z, inner ℝ (vGrad b s z) (cutoffSelfField ω f N s z.1) ∂(vlasovMeasure f s)
    with hIεdef
  have hIIε : |I - Iε| ≤ Λ * D₁ * shortCutoff N ^ 2 := by
    rw [hIdef, hIεdef, ← integral_sub hI1 hI2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    rw [← inner_sub_right, Real.norm_eq_abs, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hEε _) (norm_nonneg _) hΛ)
  have hIεb : |Iε| ≤ Λ * (C + D₁) := by
    rw [hIεdef, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hEεb _) (norm_nonneg _) hΛ)
  -- the identity
  set g := projSecond (vlasovMeasure f s) (hQ (vGrad b s) (maxCutoffKernel ω (shortCutoff N)))
    with hgdef
  have hgb : ∀ z, |g z| ≤ Λ * (C + D₁) + (Λ * CK + D₀) := by
    intro z
    rw [hproj z]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hAεb _))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb z) (hEεb _) (norm_nonneg _) hΛ)
  have e1 : fluctDeriv ω f b s Z = -(∑ i, adjointSource ω f b s (Z i).1) +
      ∑ i, inner ℝ (vGrad b s (Z i)) (particleForce (maxCutoffKernel ω (shortCutoff N)) Z i) -
      ∑ i, inner ℝ (vGrad b s (Z i)) (selfField ω f s (Z i).1) + N * I := by
    unfold fluctDeriv
    simp only [forceDefect, inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e2 : Rcal (vGrad b) ω f N s Z = -(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
      UQ (vlasovMeasure f s) (vGrad b s) (maxCutoffKernel ω (shortCutoff N)) (Z i) (Z j) := rfl
  have e3 : ∑ i, g (Z i) = ∑ i, inner ℝ (vGrad b s (Z i)) (cutoffSelfField ω f N s (Z i).1) +
      ∑ i, adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s (Z i).1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hproj (Z i)
  set R1 := ∑ i, ((adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s (Z i).1 -
      adjointSource ω f b s (Z i).1) +
      inner ℝ (vGrad b s (Z i)) (cutoffSelfField ω f N s (Z i).1 - selfField ω f s (Z i).1))
    with hR1
  have e4 : R1 = (∑ i, adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s (Z i).1 -
      ∑ i, adjointSource ω f b s (Z i).1) +
      (∑ i, inner ℝ (vGrad b s (Z i)) (cutoffSelfField ω f N s (Z i).1) -
        ∑ i, inner ℝ (vGrad b s (Z i)) (selfField ω f s (Z i).1)) := by
    simp only [hR1, inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have key : fluctDeriv ω f b s Z + Rcal (vGrad b) ω f N s Z =
      R1 + N * (I - Iε) + (Iε - (N : ℝ)⁻¹ * ∑ i, g (Z i)) := by
    rw [e1, e2, hpairs, hcint, e4, e3]
    field_simp
    ring
  -- the bounds
  have hR1b : |R1| ≤ N * ((D₀ + Λ * D₁) * shortCutoff N ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i : Fin N, |(adjointSourceQ (maxCutoffKernel ω (shortCutoff N)) f b s (Z i).1 -
        adjointSource ω f b s (Z i).1) +
        inner ℝ (vGrad b s (Z i)) (cutoffSelfField ω f N s (Z i).1 - selfField ω f s (Z i).1)| ≤
        (D₀ + Λ * D₁) * shortCutoff N ^ 2 := by
      intro i
      refine (abs_add_le _ _).trans ?_
      have h1 := hA (Z i).1
      rw [abs_sub_comm] at h1
      have h2 : |inner ℝ (vGrad b s (Z i)) (cutoffSelfField ω f N s (Z i).1 -
          selfField ω f s (Z i).1)| ≤ Λ * (D₁ * shortCutoff N ^ 2) := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb _) ?_ (norm_nonneg _) hΛ)
        rw [norm_sub_rev]; exact hEε _
      nlinarith
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgsum : |(N : ℝ)⁻¹ * ∑ i, g (Z i)| ≤ Λ * (C + D₁) + (Λ * CK + D₀) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    have h1 : |∑ i, g (Z i)| ≤ N * (Λ * (C + D₁) + (Λ * CK + D₀)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hgb (Z i)).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (N : ℝ)⁻¹ * |∑ i, g (Z i)| ≤ (N : ℝ)⁻¹ * (N * (Λ * (C + D₁) + (Λ * CK + D₀))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hNpos.le)
      _ = _ := by field_simp
  have hCK0 : 0 ≤ CK := by
    rw [hCK]
    have : 0 ≤ ∫ v : Pos, Real.exp (-(c' * ‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
    have := Real.pi_pos
    positivity
  have hNε : 0 ≤ (N : ℝ) * shortCutoff N ^ 2 := by positivity
  rw [key, abs_of_nonneg hΛ, abs_of_pos hC0, abs_of_nonneg hCK0]
  have hNI : |(N : ℝ) * (I - Iε)| ≤ N * (Λ * D₁ * shortCutoff N ^ 2) := by
    rw [abs_mul, abs_of_pos hNpos]
    exact mul_le_mul_of_nonneg_left hIIε hNpos.le
  have hlast : |Iε - (N : ℝ)⁻¹ * ∑ i, g (Z i)| ≤ Λ * (C + D₁) + (Λ * (C + D₁) + (Λ * CK + D₀)) :=
    (abs_sub _ _).trans (add_le_add hIεb hgsum)
  have htot := (abs_add_three R1 ((N : ℝ) * (I - Iε)) (Iε - (N : ℝ)⁻¹ * ∑ i, g (Z i))).trans
    (add_le_add (add_le_add hR1b hNI) hlast)
  refine htot.trans ?_
  have hK1 : 0 ≤ D₀ + 2 * Λ * D₁ := by positivity
  have hK2 : 0 ≤ 2 * Λ * (C + D₁) + Λ * CK + D₀ := by positivity
  nlinarith [mul_nonneg hK1 hNε, mul_nonneg hK2 hNε]

/-- **Remark 7, steps (2)-(3)** (rev4 L809-820; A.S5.10; Q3): the derivative of the unnormalised
fluctuation `∑_i (b_s(z_i) - ∫ b_s dμ_s)` along the particle flow is `-𝓡 + O(1 + N ε²)`,
`ψ_s = ∇_v b_s`, for every configuration `Z`, `s ∈ [0, T]`, and every adjoint solution `b`
with `C²_b` bound `Λ`. -/
theorem fluct_derivative_identity :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
            ∃ d : ℝ, HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z d ∧
              |d + Rcal (vGrad b) ω f N s Z| ≤ C * (1 + (N : ℝ) * shortCutoff N ^ 2) := by
  intro ω hω T hT c hc M B Λ
  obtain ⟨C, hC⟩ := fluctDeriv_add_Rcal_le ω hω T hT c hc M B Λ
  refine ⟨C, fun fin hfin f hf h0 b hbe hbC N hN Φ hΦ s hs Z =>
    ⟨fluctDeriv ω f b s Z, fluctSum_hasDNDerivAt hω hT hc hfin hf h0 hbe hbC hN hΦ hs Z,
      hC fin hfin f hf h0 b hbe hbC N hN s hs Z⟩⟩

end CoulombCutoff
