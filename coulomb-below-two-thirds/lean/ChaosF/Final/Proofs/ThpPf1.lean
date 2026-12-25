module

public import ChaosF.Final.Proofs.ThpEn4
public import CoulombCutoff.Infra.VP.Apriori.Energy
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric
/-! ### Step 3: the Pfaffelmoser splitting -/

/-- Measurability of the bad set. -/
theorem measurableSet_pfSet₁ (p : ℝ) (V : Pos) : MeasurableSet (pfSet₁ p V) := by
  have mw : Measurable fun ζ : Phase => ‖ζ.2‖ := by fun_prop
  have mu : Measurable fun ζ : Phase => ‖ζ.2 - V‖ := by fun_prop
  unfold pfSet₁
  exact (measurableSet_lt mw measurable_const).union (measurableSet_lt mu measurable_const)

/-- Measurability of the near set. -/
theorem measurableSet_pfSet₂ (p r : ℝ) (X V : Pos) : MeasurableSet (pfSet₂ p r X V) := by
  have mw : Measurable fun ζ : Phase => ‖ζ.2‖ := by fun_prop
  have mu : Measurable fun ζ : Phase => ‖ζ.2 - V‖ := by fun_prop
  have my : Measurable fun ζ : Phase => ‖ζ.1 - X‖ := by fun_prop
  have mq : Measurable fun ζ : Phase => r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖) := by fun_prop
  unfold pfSet₂
  exact (measurableSet_le measurable_const mw).inter
    ((measurableSet_le measurable_const mu).inter (measurableSet_le my mq))

/-- Measurability of the good set. -/
theorem measurableSet_pfSet₃ (p r : ℝ) (X V : Pos) : MeasurableSet (pfSet₃ p r X V) := by
  have mw : Measurable fun ζ : Phase => ‖ζ.2‖ := by fun_prop
  have mu : Measurable fun ζ : Phase => ‖ζ.2 - V‖ := by fun_prop
  have my : Measurable fun ζ : Phase => ‖ζ.1 - X‖ := by fun_prop
  have mq : Measurable fun ζ : Phase => r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖) := by fun_prop
  unfold pfSet₃
  exact (measurableSet_le measurable_const mw).inter
    ((measurableSet_le measurable_const mu).inter (measurableSet_lt mq my))

/-- Volume of a ball in `ℝ³`: `vol(B(x, r)) = (4π/3) r³` for `r ≥ 0`. -/
theorem real_volume_ball_pos (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Pos).real (ball x r) = 4 * Real.pi / 3 * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Near/far split of the weighted kernel integral (M): for `0 ≤ ρ ≤ R` integrable and `r > 0`,
`∫ ρ(y) |X - y|^{-2} dy ≤ 4π r R + r⁻² ∫ ρ`. Hint: `aux_pointwise` (`ω = 1`) and
`aux_near_integral`, as in `norm_kernelConv_le`. -/
theorem integral_mul_inv_sq_le {ρ : Pos → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ : Integrable ρ) {R : ℝ}
    (hR : ∀ y, ρ y ≤ R) {r : ℝ} (hr : 0 < r) (X : Pos) :
    ∫ y, ρ y * ‖X - y‖ ^ (-(2 : ℝ)) ≤ 4 * Real.pi * r * R + (r ^ 2)⁻¹ * ∫ y, ρ y := by
  have hR' : ∀ y, |ρ y| ≤ R := fun y => by rw [abs_of_nonneg (hρ0 y)]; exact hR y
  have hi := integrable_kernelConv_integrand 1 hρ hR' X
  have hb : Integrable (fun y => R * (‖coulombKernel 1 (X - y)‖ * (ball X r).indicator 1 y) +
        |(1 : ℝ)| * (r ^ 2)⁻¹ * |ρ y|) :=
    ((aux_near_int 1 hr X).const_mul R).add (hρ.norm.const_mul _)
  have e : ∀ y, ‖ρ y • coulombKernel 1 (X - y)‖ = ρ y * ‖X - y‖ ^ (-(2 : ℝ)) := fun y => by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), norm_coulombKernel_eq, abs_one,
      one_mul]
  have h1 : ∫ y, ρ y * ‖X - y‖ ^ (-(2 : ℝ)) = ∫ y, ‖ρ y • coulombKernel 1 (X - y)‖ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => (e y).symm)
  rw [h1]
  calc ∫ y, ‖ρ y • coulombKernel 1 (X - y)‖
      ≤ ∫ y, (R * (‖coulombKernel 1 (X - y)‖ * (ball X r).indicator 1 y) +
        |(1 : ℝ)| * (r ^ 2)⁻¹ * |ρ y|) :=
      integral_mono hi.norm hb (fun y => aux_pointwise 1 hR' hr X y)
    _ = _ := by
      have hb2 : Integrable (fun y => |(1 : ℝ)| * (r ^ 2)⁻¹ * |ρ y|) := hρ.norm.const_mul _
      rw [integral_add ((aux_near_int 1 hr X).const_mul R) hb2,
        integral_const_mul, integral_const_mul, aux_near_integral 1 hr X]
      simp only [abs_one, one_mul, abs_of_nonneg (hρ0 _)]
      ring

/-- Integrability of the density--kernel integrand (L-M): if `g ≥ 0` is integrable on `Phase` with
bounded velocity integral `∫ g(y, v) dv ≤ R`, then `ζ ↦ g ζ |X - ζ.1|^{-2}` is integrable.
Hint: `integrable_prod_iff` and `integrable_kernelConv_integrand` (`ω = 1`) for the density. -/
theorem integrable_mul_inv_sq {g : Phase → ℝ} (hg0 : ∀ ζ, 0 ≤ g ζ) (hgi : Integrable g)
    {R : ℝ} (hR : ∀ y : Pos, ∫ v, g (y, v) ≤ R) (X : Pos) :
    Integrable (fun ζ : Phase => g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ))) := by
  have hρi : Integrable (fun y : Pos => ∫ v, g (y, v)) := hgi.integral_prod_left
  have hρ0 : ∀ y : Pos, 0 ≤ ∫ v, g (y, v) := fun y => integral_nonneg fun v => hg0 _
  have hK := integrable_kernelConv_integrand 1 hρi
    (R := R) (fun y => by rw [abs_of_nonneg (hρ0 y)]; exact hR y) X
  have hK' : Integrable (fun y : Pos => (∫ v, g (y, v)) * ‖X - y‖ ^ (-(2 : ℝ))) := by
    refine hK.norm.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), norm_coulombKernel_eq, abs_one,
      one_mul]
  have hmeas : AEStronglyMeasurable (fun ζ : Phase => g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ))) volume :=
    hgi.aestronglyMeasurable.mul
      ((measurable_norm.comp (measurable_const.sub measurable_fst)).pow_const _).aestronglyMeasurable
  have hP : Integrable (fun ζ : Pos × Pos => g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hgi.prod_right_ae] with y hy
      exact hy.mul_const _
    · refine hK'.congr (Filter.Eventually.of_forall fun y => ?_)
      have : ∀ v, ‖g (y, v) * ‖X - y‖ ^ (-(2 : ℝ))‖ = g (y, v) * ‖X - y‖ ^ (-(2 : ℝ)) := fun v =>
        by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _) (Real.rpow_nonneg (norm_nonneg _) _))]
      simp only [this]
      rw [integral_mul_const]
  exact hP

/-- Mass of `f_t` as a phase-space integral: `∫ f_t = 1` (from `mass`). -/
theorem IsVPFlowOn.integral_eq_one {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ}
    {G : ℝ → Pos → Pos} {φ : ℝ → ℝ → Phase → Phase} (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) : ∫ z, f t z = 1 := by
  obtain ⟨-, hint, -, -, h1⟩ := hfl.mass hfin ht
  rw [← h1]
  exact MeasureTheory.integral_prod (fun z : Pos × Pos => f t z) (μ := volume) (ν := volume) hint


/-- Bad set (M): `∫_{pfSet₁} g |X - y|^{-2} ≤ (1 + 110 F) p²` for `0 ≤ g ≤ F`, `∫ g ≤ 1`.
Hint: `g₁(y) = ∫ 1_{pfSet₁} g(y, w) dw ≤ 2 vol(B_p) F = (8π/3) F p³` and `∫ g₁ ≤ 1`
(`integral_prod`); split `|X - y|` at `r = 1/p`: `4π r ‖g₁‖_∞ + r⁻² ‖g₁‖₁`
(`integral_rpow_norm_ball` with `s = 2`); `32π²/3 ≤ 110`. -/
theorem setIntegral_pfSet₁_le {F p : ℝ} (hF : 0 ≤ F) (hp : 0 < p) {g : Phase → ℝ}
    (hg0 : ∀ ζ, 0 ≤ g ζ) (hgF : ∀ ζ, g ζ ≤ F) (hg : Integrable g) (hg1 : ∫ ζ, g ζ ≤ 1)
    (X V : Pos) :
    ∫ ζ in pfSet₁ p V, g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) ≤ (1 + 110 * F) * p ^ 2 := by
  set g' : Phase → ℝ := (pfSet₁ p V).indicator g with hg'
  have hg'0 : ∀ ζ, 0 ≤ g' ζ := fun ζ => Set.indicator_nonneg (fun ζ _ => hg0 ζ) ζ
  have hg'g : ∀ ζ, g' ζ ≤ g ζ := fun ζ => Set.indicator_le_self' (fun ζ _ => hg0 ζ) ζ
  have hg'i : Integrable g' := hg.indicator (measurableSet_pfSet₁ p V)
  -- the slice bound
  set S : Set Pos := ball 0 p ∪ ball V p with hS
  have hmS : MeasurableSet S := measurableSet_ball.union measurableSet_ball
  have hslice : ∀ y : Pos, ∫ v, g' (y, v) ≤ F * (2 * (4 * Real.pi / 3 * p ^ 3)) := by
    intro y
    have hpt : ∀ v, g' (y, v) ≤ S.indicator (fun _ => F) v := by
      intro v
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv]
        refine (hg'g _).trans (hgF _)
      · have : (y, v) ∉ pfSet₁ p V := by
          rintro (h | h)
          · exact hv (Or.inl (by simpa [dist_eq_norm] using h))
          · exact hv (Or.inr (by simpa [dist_eq_norm] using h))
        simp [hg', Set.indicator_of_notMem this, Set.indicator_of_notMem hv]
    have hSi : Integrable (S.indicator fun _ => F) :=
      (integrable_indicator_iff hmS).2 (integrableOn_const (by
        refine ne_of_lt ((measure_union_le _ _).trans_lt ?_)
        exact ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, measure_ball_lt_top⟩))
    calc ∫ v, g' (y, v) ≤ ∫ v, S.indicator (fun _ => F) v :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => hg'0 _) hSi
            (Filter.Eventually.of_forall hpt)
      _ = (volume : Measure Pos).real S • F := integral_indicator_const _ hmS
      _ ≤ (2 * (4 * Real.pi / 3 * p ^ 3)) • F := by
          rw [smul_eq_mul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hF
          refine (measureReal_union_le _ _).trans ?_
          rw [real_volume_ball_pos _ hp.le, real_volume_ball_pos _ hp.le]
          linarith
      _ = _ := by rw [smul_eq_mul]; ring
  have hρ0 : ∀ y : Pos, 0 ≤ ∫ v, g' (y, v) := fun y => integral_nonneg fun v => hg'0 _
  have hρi : Integrable (fun y : Pos => ∫ v, g' (y, v)) := hg'i.integral_prod_left
  have hint := integrable_mul_inv_sq hg'0 hg'i hslice X
  -- the set integral as an iterated integral
  have h1 : ∫ ζ in pfSet₁ p V, g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) =
      ∫ y : Pos, (∫ v, g' (y, v)) * ‖X - y‖ ^ (-(2 : ℝ)) := by
    rw [← integral_indicator (measurableSet_pfSet₁ p V)]
    have e : (pfSet₁ p V).indicator (fun ζ : Phase => g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ))) =
        fun ζ => g' ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) := by
      funext ζ
      by_cases hζ : ζ ∈ pfSet₁ p V <;> simp [hg', hζ]
    rw [e]
    have e2 : ∫ ζ : Phase, g' ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) =
        ∫ x : Pos, ∫ y : Pos, g' (x, y) * ‖X - x‖ ^ (-(2 : ℝ)) := MeasureTheory.integral_prod _ hint
    rw [e2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [integral_mul_const]
  have hmass : ∫ y : Pos, ∫ v, g' (y, v) ≤ 1 := by
    have e : ∫ ζ : Phase, g' ζ = ∫ x : Pos, ∫ y : Pos, g' (x, y) := MeasureTheory.integral_prod _ hg'i
    rw [← e]
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall hg'0) hg
      (Filter.Eventually.of_forall hg'g)).trans hg1
  rw [h1]
  have hpinv : 0 < p⁻¹ := inv_pos.2 hp
  have := integral_mul_inv_sq_le hρ0 hρi hslice hpinv X
  refine this.trans ?_
  have e1 : (p⁻¹ ^ 2)⁻¹ = p ^ 2 := by field_simp
  rw [e1]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have e2 : 4 * Real.pi * p⁻¹ * (F * (2 * (4 * Real.pi / 3 * p ^ 3))) =
      32 * Real.pi ^ 2 / 3 * F * p ^ 2 := by field_simp; ring
  rw [e2]
  have h3 : 32 * Real.pi ^ 2 / 3 ≤ 110 := by nlinarith [Real.pi_pos]
  have : 32 * Real.pi ^ 2 / 3 * F * p ^ 2 ≤ 110 * F * p ^ 2 := by
    have := mul_nonneg hF (sq_nonneg p)
    nlinarith
  nlinarith [sq_nonneg p]

/-- Radial integration in `ℝ³`. -/
theorem integral_radial (f : ℝ → ℝ) :
    ∫ x : Pos, f ‖x‖ = 4 * Real.pi * ∫ y in Ioi (0 : ℝ), y ^ 2 * f y := by
  rw [integral_fun_norm_addHaar (volume : Measure Pos) f]
  have h4 : (volume : Measure Pos).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, h4]
  push_cast
  ring

theorem integrable_radial (f : ℝ → ℝ) :
    Integrable (fun x : Pos => f ‖x‖) ↔ IntegrableOn (fun y : ℝ => y ^ 2 * f y) (Ioi 0) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Pos) (f := f)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]

/-- Annulus integral. -/
theorem integral_annulus {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    Integrable (fun w : Pos => (Icc p q).indicator (fun ρ : ℝ => ρ ^ (-(3 : ℝ))) ‖w‖) ∧
    ∫ w : Pos, (Icc p q).indicator (fun ρ : ℝ => ρ ^ (-(3 : ℝ))) ‖w‖ = 4 * Real.pi * Real.log (q / p) := by
  have e : ∀ y ∈ Ioi (0:ℝ), y ^ 2 * (Icc p q).indicator (fun ρ : ℝ => ρ ^ (-(3 : ℝ))) y =
      (Icc p q).indicator (fun ρ : ℝ => ρ⁻¹) y := by
    intro y hy
    have hy : 0 < y := hy
    by_cases h : y ∈ Icc p q
    · simp only [Set.indicator_of_mem h]
      rw [Real.rpow_neg hy.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp
    · simp [Set.indicator_of_notMem h]
  have hint : IntegrableOn (fun ρ : ℝ => ρ⁻¹) (Icc p q) :=
    (continuousOn_inv₀.mono (fun x hx => (hp.trans_le (Set.mem_Icc.1 hx).1).ne')).integrableOn_Icc
  have hind : Integrable ((Icc p q).indicator (fun ρ : ℝ => ρ⁻¹)) :=
    (integrable_indicator_iff measurableSet_Icc).2 hint
  refine ⟨?_, ?_⟩
  · rw [integrable_radial]
    exact (hind.integrableOn).congr_fun (fun y hy => (e y hy).symm) measurableSet_Ioi
  · rw [integral_radial, setIntegral_congr_fun measurableSet_Ioi e,
      setIntegral_indicator measurableSet_Icc]
    have : Ioi (0 : ℝ) ∩ Icc p q = Icc p q := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc]
      exact ⟨fun h => h.2, fun h => ⟨hp.trans_le h.1, h⟩⟩
    rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq,
      integral_inv_of_pos hp (hp.trans_le hpq)]

/-- Closed-ball integral of the inverse square. -/
theorem integral_closedBall_inv_sq (X : Pos) {R : ℝ} (hR : 0 < R) :
    Integrable ((closedBall X R).indicator (fun y : Pos => ‖X - y‖ ^ (-(2 : ℝ)))) ∧
    ∫ y : Pos, (closedBall X R).indicator (fun y : Pos => ‖X - y‖ ^ (-(2 : ℝ))) y =
      4 * Real.pi * R := by
  set F : Pos → ℝ := (closedBall (0 : Pos) R).indicator (fun x : Pos => ‖x‖ ^ (-(2 : ℝ))) with hF
  have hFeq : (closedBall X R).indicator (fun y : Pos => ‖X - y‖ ^ (-(2 : ℝ))) =
      fun y => F (X - y) := by
    funext y
    simp only [hF, Set.indicator, mem_closedBall, dist_eq_norm, sub_zero]
    rw [norm_sub_rev y X]
  have hFi : Integrable F := by
    rw [hF, integrable_indicator_iff measurableSet_closedBall]
    exact (integrableOn_rpow_norm_ball (s := 2) (r := R + 1) (by norm_num) (by linarith)).mono_set
      (closedBall_subset_ball (by linarith))
  rw [hFeq]
  refine ⟨hFi.comp_sub_left X, ?_⟩
  rw [integral_sub_left_eq_self F (volume : Measure Pos) X, hF]
  have hsph : ∀ᵐ x ∂(volume : Measure Pos), x ∉ sphere (0 : Pos) R :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere _ _ _)
  have : ∫ x : Pos, (closedBall (0 : Pos) R).indicator (fun x : Pos => ‖x‖ ^ (-(2 : ℝ))) x =
      ∫ x : Pos, (ball (0 : Pos) R).indicator (fun x : Pos => ‖x‖ ^ (-(2 : ℝ))) x := by
    refine integral_congr_ae ?_
    filter_upwards [hsph] with x hx
    by_cases h : x ∈ ball (0 : Pos) R
    · simp [Set.indicator_of_mem h, Set.indicator_of_mem (ball_subset_closedBall h)]
    · have h2 : x ∉ closedBall (0 : Pos) R := by
        intro hc
        exact h (mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hc) (fun e => hx (by simpa using e))))
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h2]
  rw [this, integral_indicator measurableSet_ball, integral_rpow_norm_ball (by norm_num) hR]
  norm_num

/-- Ball integral of the inverse: `∫_{B(V,R)} |w - V|^{-1} dw = 2π R²` and integrability. -/
theorem integral_ball_inv (V : Pos) {R : ℝ} (hR : 0 < R) :
    Integrable ((ball V R).indicator (fun w : Pos => ‖w - V‖ ^ (-(1 : ℝ)))) ∧
    ∫ w : Pos, (ball V R).indicator (fun w : Pos => ‖w - V‖ ^ (-(1 : ℝ))) w = 2 * Real.pi * R ^ 2 := by
  set F : Pos → ℝ := (ball (0 : Pos) R).indicator (fun x : Pos => ‖x‖ ^ (-(1 : ℝ))) with hF
  have hFeq : (ball V R).indicator (fun w : Pos => ‖w - V‖ ^ (-(1 : ℝ))) = fun w => F (w - V) := by
    funext w
    simp only [hF, Set.indicator, mem_ball, dist_eq_norm, sub_zero]
  have hFi : Integrable F := by
    rw [hF, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_rpow_norm_ball (s := 1) (r := R) (by norm_num) hR
  rw [hFeq]
  refine ⟨hFi.comp_sub_right V, ?_⟩
  rw [integral_sub_right_eq_self F V, hF, integral_indicator measurableSet_ball,
    integral_rpow_norm_ball (by norm_num) hR]
  norm_num
  ring


/-- Velocity weight `τ(w) = e^{-c (|w| - P)_+}`. -/
noncomputable def pfTau (c P : ℝ) (w : Pos) : ℝ := Real.exp (-(c * max 0 (‖w‖ - P)))

/-- The `w`-integrand left after integrating the near set in `y`:
`τ(w) |w|^{-2} |w - V|^{-1} 1_{|w|, |w-V| ≥ p}`. -/
noncomputable def pfFn (c P p : ℝ) (V w : Pos) : ℝ :=
  if p ≤ ‖w‖ ∧ p ≤ ‖w - V‖ then pfTau c P w * ‖w‖ ^ (-(2 : ℝ)) * ‖w - V‖ ^ (-(1 : ℝ)) else 0

/-- Dominating function, region `|w - V| ≥ |w|/2`. -/
noncomputable def pfH1 (c P p : ℝ) (w : Pos) : ℝ :=
  2 * ((Icc p (2 * P)).indicator (fun ρ : ℝ => ρ ^ (-(3 : ℝ))) ‖w‖ + Real.exp (-((c / 2) * ‖w‖)))

/-- Dominating function, region `|w - V| < |w|/2`. -/
noncomputable def pfH2 (V w : Pos) : ℝ :=
  (9 / 4) * (‖V‖ ^ 2)⁻¹ * (ball V ‖V‖).indicator (fun w : Pos => ‖w - V‖ ^ (-(1 : ℝ))) w

theorem pfTau_nonneg (c P : ℝ) (w : Pos) : 0 ≤ pfTau c P w := (Real.exp_pos _).le

theorem pfTau_le_one {c : ℝ} (hc : 0 < c) (P : ℝ) (w : Pos) : pfTau c P w ≤ 1 := by
  rw [pfTau, Real.exp_le_one_iff]
  have : 0 ≤ c * max 0 (‖w‖ - P) := mul_nonneg hc.le (le_max_left _ _)
  linarith

theorem pfTau_le_exp {c : ℝ} (hc : 0 < c) {P : ℝ} {w : Pos} (hw : 2 * P ≤ ‖w‖) :
    pfTau c P w ≤ Real.exp (-((c / 2) * ‖w‖)) := by
  rw [pfTau, Real.exp_le_exp]
  have : ‖w‖ / 2 ≤ max 0 (‖w‖ - P) := by
    refine le_trans ?_ (le_max_right _ _); linarith
  nlinarith

theorem pfH1_nonneg {p : ℝ} (hp : 0 < p) (c P : ℝ) (w : Pos) : 0 ≤ pfH1 c P p w := by
  unfold pfH1
  have : 0 ≤ (Icc p (2 * P)).indicator (fun ρ : ℝ => ρ ^ (-(3 : ℝ))) ‖w‖ :=
    Set.indicator_nonneg (fun ρ (hρ : ρ ∈ Icc p (2 * P)) => Real.rpow_nonneg (hp.le.trans hρ.1) _) _
  positivity


theorem pfH2_nonneg (V w : Pos) : 0 ≤ pfH2 V w := by
  unfold pfH2
  have : 0 ≤ (ball V ‖V‖).indicator (fun w : Pos => ‖w - V‖ ^ (-(1 : ℝ))) w :=
    Set.indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg _) _) _
  positivity


end CoulombCutoff.Thp
