module

public import ChaosF.Final.Proofs.ThpEn1
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric
section Energy
variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}
/-- `d/dt U_ε = -∫ f_in(z) ⟨V(t;z), M_ε(t, X(t;z))⟩` (M-H). Hint: differentiate under the
double integral on `Phase × Phase` (`|∇ (|x|² + ε²)^{-1/2}| ≤ ε⁻²`, dominated by
`ε⁻² (|v| + |v'| + 2C(|s|+1)) f_in(z) f_in(z')`), then antisymmetrise with
`integral_prod_swap`: the `V'` term equals minus the `V` term. -/
theorem IsVPFlowOn.hasDerivAt_mollifiedEnergy (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (mollifiedEnergy fin φ ε)
      (-∫ z, fin z * inner ℝ (φ s 0 z).2 (mollifiedField fin φ ε s (φ s 0 z).1)) s := by
  obtain ⟨C, hC0, hG, hV⟩ := hfl.exists_velocity_bound
  have hfc := hfin.contDiff.continuous
  have hfm := hfc.measurable
  have hf0 : ∀ z, 0 ≤ fin z := fun z => (hfin.pos z).le
  have hfi := hfin.integrable
  have hnorm := hfin.integrable_norm_mul
  have hφm : ∀ r, Measurable (φ r 0) := fun r => (hfl.continuous_flow r 0).measurable
  set μ2 : Measure (Phase × Phase) := (volume : Measure Phase).prod (volume : Measure Phase)
    with hμ2
  set X : ℝ → Phase → Pos := fun r z => (φ r 0 z).1 with hX
  set V : ℝ → Phase → Pos := fun r z => (φ r 0 z).2 with hVdef
  have hε2 : 0 < ε ^ 2 := by positivity
  set b : ℝ → Phase × Phase → ℝ := fun r p => ‖X r p.1 - X r p.2‖ ^ 2 + ε ^ 2 with hb
  have hbpos : ∀ r p, 0 < b r p := fun r p => by simp only [hb]; positivity
  set H : ℝ → Phase × Phase → ℝ := fun r p => fin p.1 * fin p.2 * b r p ^ (-(1 / 2 : ℝ)) with hH
  set H' : ℝ → Phase × Phase → ℝ := fun r p => fin p.1 * fin p.2 *
    (2 * inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2) * (-(1 / 2 : ℝ)) *
      b r p ^ (-(1 / 2 : ℝ) - 1)) with hH'
  have hff : Integrable (fun p : Phase × Phase => fin p.1 * fin p.2) μ2 := hfi.mul_prod hfi
  have hHm : ∀ r, Measurable (H r) := fun r => by
    simp only [hH, hb, hX]
    fun_prop
  have hHi : ∀ r, Integrable (H r) μ2 := by
    intro r
    refine (hff.mul_const ((ε ^ 2) ^ (-(1 / 2 : ℝ)))).mono' (hHm r).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h1 : b r p ^ (-(1 / 2 : ℝ)) ≤ (ε ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hε2 (by simp only [hb]; nlinarith [sq_nonneg ‖X r p.1 - X r p.2‖])
        (by norm_num)
    have h2 : 0 ≤ fin p.1 * fin p.2 := mul_nonneg (hf0 _) (hf0 _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h2 (Real.rpow_nonneg (hbpos r p).le _))]
    exact mul_le_mul_of_nonneg_left h1 h2
  -- the energy as an integral over the product
  have hE : mollifiedEnergy fin φ ε = fun r => (1 / 2) * ∫ p, H r p ∂μ2 := by
    funext r
    rw [integral_prod (H r) (hHi r)]
    rfl
  -- differentiation under the integral sign
  have hderiv : ∀ p r, HasDerivAt (fun r => H r p) (H' r p) r := by
    intro p r
    have h1 := ((hfl.hasDerivAt_position p.1 r).sub
      (hfl.hasDerivAt_position p.2 r)).norm_sq.add_const (ε ^ 2)
    have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hbpos r p).ne')
    exact h2.const_mul (fin p.1 * fin p.2)
  have hH'eq : ∀ r p, H' r p = -(fin p.1 * fin p.2 *
      (inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2) * b r p ^ (-(3 / 2 : ℝ)))) := by
    intro r p
    simp only [hH']
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2) by norm_num]
    ring
  set bd : Phase × Phase → ℝ := fun p => (ε ^ 2)⁻¹ * ((‖p.1.2‖ * fin p.1) * fin p.2 +
    fin p.1 * (‖p.2.2‖ * fin p.2) + 2 * C * (|s| + 1) * (fin p.1 * fin p.2)) with hbd
  have hbdi : Integrable bd μ2 :=
    (((hnorm.mul_prod hfi).add (hfi.mul_prod hnorm)).add (hff.const_mul _)).const_mul _
  have hVle : ∀ r z, |r| ≤ |s| + 1 → ‖V r z‖ ≤ ‖z.2‖ + C * (|s| + 1) := fun r z hr =>
    (hV r z).trans (by nlinarith)
  have hbound : ∀ p, ∀ r ∈ ball s 1, ‖H' r p‖ ≤ bd p := by
    intro p r hr
    have hr' : |r| ≤ |s| + 1 := by
      have := mem_ball.1 hr
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub r s
      linarith
    rw [hH'eq, norm_neg]
    have h2 : 0 ≤ fin p.1 * fin p.2 := mul_nonneg (hf0 _) (hf0 _)
    have hk := mul_rpow_neg_three_halves_le ‖X r p.1 - X r p.2‖ hε
    have hI := abs_real_inner_le_norm (X r p.1 - X r p.2) (V r p.1 - V r p.2)
    have hVV : ‖V r p.1 - V r p.2‖ ≤ ‖p.1.2‖ + ‖p.2.2‖ + 2 * C * (|s| + 1) := by
      have := norm_sub_le (V r p.1) (V r p.2)
      have := hVle r p.1 hr'
      have := hVle r p.2 hr'
      linarith
    have hbb : 0 ≤ b r p ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (hbpos r p).le _
    have h3 : |inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2) * b r p ^ (-(3 / 2 : ℝ))| ≤
        (ε ^ 2)⁻¹ * (‖p.1.2‖ + ‖p.2.2‖ + 2 * C * (|s| + 1)) := by
      rw [abs_mul, abs_of_nonneg hbb]
      calc |inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2)| * b r p ^ (-(3 / 2 : ℝ))
          ≤ ‖X r p.1 - X r p.2‖ * ‖V r p.1 - V r p.2‖ * b r p ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hI hbb
        _ = (‖X r p.1 - X r p.2‖ * b r p ^ (-(3 / 2 : ℝ))) * ‖V r p.1 - V r p.2‖ := by ring
        _ ≤ (ε ^ 2)⁻¹ * (‖p.1.2‖ + ‖p.2.2‖ + 2 * C * (|s| + 1)) :=
            mul_le_mul hk hVV (norm_nonneg _) (inv_nonneg.2 hε2.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
    calc fin p.1 * fin p.2 * |inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2) *
          b r p ^ (-(3 / 2 : ℝ))|
        ≤ fin p.1 * fin p.2 * ((ε ^ 2)⁻¹ * (‖p.1.2‖ + ‖p.2.2‖ + 2 * C * (|s| + 1))) :=
          mul_le_mul_of_nonneg_left h3 h2
      _ = bd p := by simp only [hbd]; ring
  have hH'm : Measurable (H' s) := by
    simp only [hH', hb, hX, hVdef]
    fun_prop
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ2) (bound := bd)
    (ball_mem_nhds s one_pos) (Eventually.of_forall fun r => (hHm r).aestronglyMeasurable)
    (hHi s) hH'm.aestronglyMeasurable (Eventually.of_forall hbound) hbdi
    (Eventually.of_forall fun p r _ => hderiv p r)).2
  rw [hE]
  convert hmain.const_mul (1 / 2 : ℝ) using 1
  -- antisymmetrisation
  set A : Phase × Phase → ℝ := fun p => fin p.1 * fin p.2 *
    (b s p ^ (-(3 / 2 : ℝ)) * inner ℝ (X s p.1 - X s p.2) (V s p.1)) with hA
  have hAm : Measurable A := by
    simp only [hA, hb, hX, hVdef]
    fun_prop
  have hAi : Integrable A μ2 := by
    refine ((((hnorm.mul_prod hfi).add (hff.const_mul (C * |s|)))).const_mul (ε ^ 2)⁻¹).mono'
      hAm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h2 : 0 ≤ fin p.1 * fin p.2 := mul_nonneg (hf0 _) (hf0 _)
    have hk := mul_rpow_neg_three_halves_le ‖X s p.1 - X s p.2‖ hε
    have hI := abs_real_inner_le_norm (X s p.1 - X s p.2) (V s p.1)
    have hbb : 0 ≤ b s p ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (hbpos s p).le _
    have hV1 : ‖V s p.1‖ ≤ ‖p.1.2‖ + C * |s| := hV s p.1
    have h3 : |b s p ^ (-(3 / 2 : ℝ)) * inner ℝ (X s p.1 - X s p.2) (V s p.1)| ≤
        (ε ^ 2)⁻¹ * (‖p.1.2‖ + C * |s|) := by
      rw [abs_mul, abs_of_nonneg hbb]
      calc b s p ^ (-(3 / 2 : ℝ)) * |inner ℝ (X s p.1 - X s p.2) (V s p.1)|
          ≤ b s p ^ (-(3 / 2 : ℝ)) * (‖X s p.1 - X s p.2‖ * ‖V s p.1‖) :=
            mul_le_mul_of_nonneg_left hI hbb
        _ = (‖X s p.1 - X s p.2‖ * b s p ^ (-(3 / 2 : ℝ))) * ‖V s p.1‖ := by ring
        _ ≤ (ε ^ 2)⁻¹ * (‖p.1.2‖ + C * |s|) :=
            mul_le_mul hk hV1 (norm_nonneg _) (inv_nonneg.2 hε2.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
    calc fin p.1 * fin p.2 * |b s p ^ (-(3 / 2 : ℝ)) * inner ℝ (X s p.1 - X s p.2) (V s p.1)|
        ≤ fin p.1 * fin p.2 * ((ε ^ 2)⁻¹ * (‖p.1.2‖ + C * |s|)) :=
          mul_le_mul_of_nonneg_left h3 h2
      _ = _ := by simp only [Pi.add_apply]; ring
  have hsplit : ∀ p, H' s p = -(A p + A p.swap) := by
    intro p
    rw [hH'eq]
    have hbs : b s p.swap = b s p := by simp only [hb, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
    simp only [hA, Prod.fst_swap, Prod.snd_swap, hbs]
    rw [← neg_sub (X s p.1) (X s p.2), inner_neg_left, inner_sub_right]
    ring
  have hswap : ∫ p, A p.swap ∂μ2 = ∫ p, A p ∂μ2 := integral_prod_swap A
  have hint : ∫ p, H' s p ∂μ2 = -(2 * ∫ p, A p ∂μ2) := by
    have hAsi : Integrable (fun p => A p.swap) μ2 := hAi.swap
    simp_rw [hsplit]
    rw [integral_neg, integral_add hAi hAsi, hswap]; ring
  rw [hint, integral_prod A hAi]
  have hin : ∀ z, ∫ z', A (z, z') =
      fin z * inner ℝ (φ s 0 z).2 (mollifiedField fin φ ε s (φ s 0 z).1) := by
    intro z
    set g : Phase → Pos := fun z' => (fin z' * (‖X s z - X s z'‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) •
      (X s z - X s z') with hg
    have hgm : Measurable g := by
      simp only [hg, hX]
      fun_prop
    have hgi : Integrable g := by
      refine (hfi.mul_const (ε ^ 2)⁻¹).mono' hgm.aestronglyMeasurable
        (Eventually.of_forall fun z' => ?_)
      have hk := mul_rpow_neg_three_halves_le ‖X s z - X s z'‖ hε
      have hbb : 0 ≤ (‖X s z - X s z'‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      rw [hg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 z') hbb), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (hf0 z')
    have hM : mollifiedField fin φ ε s (φ s 0 z).1 = ∫ z', g z' := rfl
    rw [hM, ← integral_inner hgi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    simp only [hA, hg, hb, real_inner_smul_right, hX, hVdef]
    rw [real_inner_comm]
    ring
  simp_rw [hin]
  ring

/-- Uniform bound of the mollified field on `[0, T₀]` (L-M): `|M_ε(s,x)| ≤ ∫ ρ_s(y)|x-y|^{-2}`
(Lagrangian to Eulerian by `lintegral_comp`), `≤ 4π sup ρ_s + 1` with `ρ_s` bounded
(`exists_dispLe`, `density_field_le`). -/
theorem IsVPFlowOn.norm_mollifiedField_le (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ C : ℝ, ∀ ε > 0, ∀ s ∈ Icc 0 T₀, ∀ x, ‖mollifiedField fin φ ε s x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfl.exists_integral_weight_le hfin
  refine ⟨C, fun ε _ s hs x => ?_⟩
  obtain ⟨hi, hle⟩ := hC s hs x
  obtain ⟨hf0, -, -, -, -⟩ := hfl.mass hfin hs
  rw [hfl.mollifiedField_eq hs]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun ζ => ?_)).trans hle
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 ζ)]
  exact mul_le_mul_of_nonneg_left ((norm_fieldKernel_le ε _).trans
    (le_add_of_nonneg_left zero_le_one)) (hf0 ζ)

/-- `ω M_ε(s, x) → E_s(x)` as `ε → 0⁺` for `s ∈ [0, T₀]` (M). Hint: write both as integrals
against `f_s` (`lintegral_comp`) then `ρ_s`; pointwise convergence of the kernels off `y = x`,
domination by `ρ_s(y)|x-y|^{-2}` (integrable: `integrableOn_coulombKernel_ball` and `ρ_s`
bounded); `tendsto_integral_filter_of_dominated_convergence`; `ω² = 1`. -/
theorem IsVPFlowOn.tendsto_mollifiedField (hω : ω = 1 ∨ ω = -1)
    (hfin : TheTail c M B fin) (hfl : IsVPFlowOn ω f fin T₀ G φ) {s : ℝ}
    (hs : s ∈ Icc 0 T₀) (x : Pos) :
    Tendsto (fun ε => ω • mollifiedField fin φ ε s x) (𝓝[>] 0) (𝓝 (selfField ω f s x)) := by
  -- `ω² = 1` is not needed: `ω K₁ = K_ω` with `K₁` the kernel for `ω = 1`.
  have _hω := hω
  obtain ⟨C, hC⟩ := hfl.exists_integral_weight_le hfin
  obtain ⟨hi, -⟩ := hC s hs x
  obtain ⟨hf0, -, -, -, -⟩ := hfl.mass hfin hs
  have hfc := hfl.continuous_slice hfin hs
  have hlim : Tendsto (fun ε : ℝ => ∫ ζ, f s ζ • ((‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) •
      (x - ζ.1))) (𝓝[>] 0) (𝓝 (∫ ζ, f s ζ • coulombKernel 1 (x - ζ.1))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ζ => f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ)))) (Eventually.of_forall fun ε => ?_)
      (Eventually.of_forall fun ε => Eventually.of_forall fun ζ => ?_) hi
      (Eventually.of_forall fun ζ => (tendsto_fieldKernel _).const_smul (f s ζ))
    · exact (hfc.measurable.smul ((((measurable_const.sub measurable_fst).norm.pow_const 2).add
        measurable_const).pow_const _ |>.smul
          (measurable_const.sub measurable_fst))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 ζ)]
      exact mul_le_mul_of_nonneg_left ((norm_fieldKernel_le ε _).trans
        (le_add_of_nonneg_left zero_le_one)) (hf0 ζ)
  have hKi : Integrable (fun ζ : Phase => f s ζ • coulombKernel 1 (x - ζ.1)) := by
    refine hi.mono' ?_ (Eventually.of_forall fun ζ => ?_)
    · unfold coulombKernel
      exact (hfc.measurable.smul ((((measurable_const.sub measurable_fst).norm.pow_const
        3).inv.const_mul _).smul (measurable_const.sub measurable_fst))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 ζ), norm_coulombKernel_eq, abs_one,
        one_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hf0 ζ)
  have hE : selfField ω f s x = ω • ∫ ζ, f s ζ • coulombKernel 1 (x - ζ.1) := by
    rw [integral_density_smul f s (fun y => coulombKernel 1 (x - y)) hKi, ← integral_smul]
    unfold selfField
    congr 1
    funext y
    rw [smul_comm]
    congr 1
    simp only [coulombKernel, one_mul, mul_smul]
  rw [hE]
  simp_rw [hfl.mollifiedField_eq hs]
  exact hlim.const_smul ω

/-- `U_ε(s) → coulombEnergy f s` as `ε → 0⁺` for `s ∈ [0, T₀]` (M). Hint: the pair map
`(z, z') ↦ (φ 0 s z, φ 0 s z')` is measure preserving (`MeasurePreserving.prod`), so `U_ε(s)` is
the Eulerian `½ ∫∫ ρ_s ρ_s (|x-y|² + ε²)^{-1/2}`; monotone convergence in `ε` (the diagonal is
null); `ρ_s` bounded and integrable makes the limit finite. -/
theorem IsVPFlowOn.tendsto_mollifiedEnergy (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {s : ℝ} (hs : s ∈ Icc 0 T₀) :
    Tendsto (fun ε => mollifiedEnergy fin φ ε s) (𝓝[>] 0) (𝓝 (coulombEnergy f s)) := by
  obtain ⟨C, hC⟩ := hfl.exists_integral_weight_le hfin
  obtain ⟨hf0, hfi, -, -, -⟩ := hfl.mass hfin hs
  have hfm : Measurable (f s) := (hfl.continuous_slice hfin hs).measurable
  have hfinm : Measurable fin := hfin.contDiff.continuous.measurable
  set Φε : ℝ → Pos → ℝ := fun ε x => ∫ ζ, f s ζ * (‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))
    with hΦε
  set Φ : Pos → ℝ := fun x => ∫ ζ, f s ζ * ‖x - ζ.1‖⁻¹ with hΦ
  -- the diagonal is null
  have hnull : ∀ x : Pos, ∀ᵐ ζ : Phase, x - ζ.1 ≠ 0 := by
    intro x
    rw [ae_iff]
    have : {ζ : Phase | ¬x - ζ.1 ≠ 0} = {x} ×ˢ univ := by
      ext ζ; simp [sub_eq_zero, eq_comm]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hkb : ∀ ε x (ζ : Phase), x - ζ.1 ≠ 0 →
      ‖f s ζ * (‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))‖ ≤ f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ))) := by
    intro ε x ζ hne
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 ζ) (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_mul_of_nonneg_left
      ((energyKernel_le ε hne).trans (inv_le_one_add_rpow (norm_nonneg _))) (hf0 ζ)
  have hmeasε : ∀ ε x, AEStronglyMeasurable
      (fun ζ : Phase => f s ζ * (‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) volume := by
    intro ε x
    exact (by fun_prop : Measurable
      (fun ζ : Phase => f s ζ * (‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)))).aestronglyMeasurable
  -- inner convergence (dominated convergence off the diagonal)
  have hinner : ∀ x, Tendsto (fun ε => Φε ε x) (𝓝[>] 0) (𝓝 (Φ x)) := by
    intro x
    obtain ⟨hi, -⟩ := hC s hs x
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun ε => hmeasε ε x)
      (Eventually.of_forall fun ε => (hnull x).mono fun ζ hne => hkb ε x ζ hne) hi
      ((hnull x).mono fun ζ hne => (tendsto_energyKernel hne).const_mul (f s ζ))
  have hΦεle : ∀ ε x, |Φε ε x| ≤ C := by
    intro ε x
    obtain ⟨hi, hle⟩ := hC s hs x
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le hi ((hnull x).mono fun ζ hne => hkb ε x ζ hne)).trans hle
  have hΦle : ∀ x, |Φ x| ≤ C := fun x =>
    le_of_tendsto (hinner x).abs (Eventually.of_forall fun ε => hΦεle ε x)
  have hΦεm : ∀ ε, Measurable (Φε ε) := by
    intro ε
    have : StronglyMeasurable (fun p : Pos × Phase =>
        f s p.2 * (‖p.1 - p.2.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) :=
      (by fun_prop : Measurable (fun p : Pos × Phase =>
        f s p.2 * (‖p.1 - p.2.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)))).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hΦm : Measurable Φ := by
    have : StronglyMeasurable (fun p : Pos × Phase => f s p.2 * ‖p.1 - p.2.1‖⁻¹) :=
      (by fun_prop : Measurable (fun p : Pos × Phase =>
        f s p.2 * ‖p.1 - p.2.1‖⁻¹)).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  -- the mollified energy through `Φε`
  have ha : ∀ ε, mollifiedEnergy fin φ ε s = (1 / 2) * ∫ z, fin z * Φε ε (φ s 0 z).1 := by
    intro ε
    unfold mollifiedEnergy
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h1 : Φε ε (φ s 0 z).1 = ∫ z', fin z' *
        (‖(φ s 0 z).1 - (φ s 0 z').1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)) :=
      hfl.integral_comp_flow hs (fun ζ => (‖(φ s 0 z).1 - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)))
    simp only [h1, ← integral_const_mul, mul_assoc]
  -- outer convergence
  have hφm : Measurable (fun z => (φ s 0 z).1) :=
    measurable_fst.comp (hfl.continuous_flow s 0).measurable
  have houter : Tendsto (fun ε => ∫ z, fin z * Φε ε (φ s 0 z).1) (𝓝[>] 0)
      (𝓝 (∫ z, fin z * Φ (φ s 0 z).1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => fin z * C)
      (Eventually.of_forall fun ε => ?_)
      (Eventually.of_forall fun ε => Eventually.of_forall fun z => ?_)
      (hfin.integrable.mul_const C) (Eventually.of_forall fun z => (hinner _).const_mul (fin z))
    · exact (hfinm.mul ((hΦεm ε).comp hφm)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hfin.pos z).le, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hΦεle ε _) (hfin.pos z).le
  -- back to the Eulerian form
  have hΦi : Integrable (fun ζ : Phase => f s ζ • Φ ζ.1) := by
    refine (hfi.mul_const C).mono' (hfm.mul (hΦm.comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun ζ => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hf0 ζ), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hΦle _) (hf0 ζ)
  have he : ∫ z, fin z * Φ (φ s 0 z).1 = ∫ x, spatialDensity f s x * Φ x := by
    exact (hfl.integral_comp_flow hs (fun ζ => Φ ζ.1)).symm.trans (integral_density_smul f s Φ hΦi)
  have hf' : ∀ x, Φ x = ∫ y, spatialDensity f s y * ‖x - y‖⁻¹ := by
    intro x
    obtain ⟨hi, -⟩ := hC s hs x
    have hii : Integrable (fun ζ : Phase => f s ζ • ‖x - ζ.1‖⁻¹) := by
      refine hi.mono' (by fun_prop : Measurable (fun ζ : Phase =>
        f s ζ • ‖x - ζ.1‖⁻¹)).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 ζ) (inv_nonneg.2
        (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (inv_le_one_add_rpow (norm_nonneg _)) (hf0 ζ)
    exact integral_density_smul f s (fun y => ‖x - y‖⁻¹) hii
  have hg : coulombEnergy f s = (1 / 2) * ∫ x, spatialDensity f s x * Φ x := by
    unfold coulombEnergy
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∫ y, spatialDensity f s x * spatialDensity f s y * ‖x - y‖⁻¹ = spatialDensity f s x * Φ x
    rw [hf' x, ← integral_const_mul]
    simp_rw [mul_assoc]
  rw [hg, ← he]
  simp_rw [ha]
  exact houter.const_mul (1 / 2)

end Energy

end CoulombCutoff.Thp
