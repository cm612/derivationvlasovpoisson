module

public import CoulombCutoff.Infra.VP.Apriori.Energy
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# A priori bound (A.I5.1): the Pfaffelmoser splitting

Part of the decomposition of A.I5.1 (the a priori bound; route and plan in
`harness/notes/A.I5.1.md`, statement layer in `Infra/VP/AprioriBound.lean`).
-/

@[expose] public section

namespace CoulombCutoff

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
    {G : ℝ → Pos → Pos} {φ : ℝ → ℝ → Phase → Phase} (hfin : IsShortDatum c M B fin)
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

/-- Pointwise domination `pfFn ≤ pfH1 + pfH2` (M). -/
theorem pfFn_le {c : ℝ} (hc : 0 < c) {P p : ℝ} (hP : 1 ≤ P) (hp : 0 < p) (V w : Pos) :
    pfFn c P p V w ≤ pfH1 c P p w + pfH2 V w := by
  have h1 := pfH1_nonneg hp c P w
  have h2 := pfH2_nonneg V w
  unfold pfFn
  split_ifs with hcond
  swap
  · linarith
  obtain ⟨ha, hb⟩ := hcond
  set a := ‖w‖ with hadef
  set b := ‖w - V‖ with hbdef
  have ha0 : 0 < a := hp.trans_le ha
  have hb0 : 0 < b := hp.trans_le hb
  have hτ0 := pfTau_nonneg c P w
  have hτ1 := pfTau_le_one hc P w
  have er2 : a ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ := by rw [Real.rpow_neg ha0.le, Real.rpow_two]
  have er1 : b ^ (-(1 : ℝ)) = b⁻¹ := by rw [Real.rpow_neg hb0.le, Real.rpow_one]
  have er3 : a ^ (-(3 : ℝ)) = (a ^ 3)⁻¹ := by
    rw [Real.rpow_neg ha0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [er2, er1]
  by_cases hcase : a ≤ 2 * b
  · -- region `|w - V| ≥ |w|/2`
    have hle : pfTau c P w * (a ^ 2)⁻¹ * b⁻¹ ≤ 2 * (pfTau c P w * (a ^ 3)⁻¹) := by
      have : b⁻¹ ≤ 2 * a⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ hb0]
        field_simp
        linarith
      calc pfTau c P w * (a ^ 2)⁻¹ * b⁻¹ ≤ pfTau c P w * (a ^ 2)⁻¹ * (2 * a⁻¹) := by gcongr
        _ = 2 * (pfTau c P w * (a ^ 3)⁻¹) := by field_simp
    refine hle.trans ?_
    unfold pfH1
    by_cases ha2 : a ≤ 2 * P
    · have hin : a ∈ Icc p (2 * P) := ⟨ha, ha2⟩
      rw [Set.indicator_of_mem hin, er3]
      have : 0 ≤ Real.exp (-((c / 2) * a)) := (Real.exp_pos _).le
      have h3 : 0 ≤ (a ^ 3)⁻¹ := by positivity
      nlinarith
    · push Not at ha2
      have hin : a ∉ Icc p (2 * P) := fun h => absurd h.2 (not_le.2 ha2)
      rw [Set.indicator_of_notMem hin]
      have h3 : (a ^ 3)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        exact one_le_pow₀ (by linarith)
      have h4 := pfTau_le_exp hc (P := P) (w := w) ha2.le
      calc 2 * (pfTau c P w * (a ^ 3)⁻¹) ≤ 2 * (Real.exp (-((c / 2) * a)) * 1) := by
            gcongr
        _ ≤ _ := by simp only [mul_one, zero_add]; linarith [pfH2_nonneg V w]
  · -- region `|w - V| < |w|/2`
    push Not at hcase
    have hV : V ≠ 0 := by
      rintro rfl
      simp only [sub_zero] at hbdef
      have : b = a := hbdef.symm ▸ hadef ▸ rfl
      linarith
    have hv : 0 < ‖V‖ := norm_pos_iff.2 hV
    have hv1 : ‖V‖ ≤ a + b := by
      have := norm_sub_le w (w - V)
      simpa [hadef, hbdef, norm_sub_rev] using this
    have hv2 : a ≤ ‖V‖ + b := by
      have := norm_sub_le V (V - w)
      have h' : ‖w‖ ≤ ‖V‖ + ‖w - V‖ := by
        have := norm_add_le V (w - V); simpa using this
      linarith
    have hbV : b < ‖V‖ := by linarith
    have haV : 2 * ‖V‖ / 3 < a := by linarith
    have hmem : w ∈ ball V ‖V‖ := by
      rw [mem_ball, dist_eq_norm]; exact hbV
    have h2eq : pfH2 V w = (9 / 4) * (‖V‖ ^ 2)⁻¹ * b⁻¹ := by
      unfold pfH2
      rw [Set.indicator_of_mem hmem]
      simp only [← hbdef, er1]
    rw [h2eq] at *
    have : (a ^ 2)⁻¹ ≤ (9 / 4) * (‖V‖ ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    calc pfTau c P w * (a ^ 2)⁻¹ * b⁻¹ ≤ 1 * ((9 / 4) * (‖V‖ ^ 2)⁻¹) * b⁻¹ := by
          gcongr
      _ ≤ _ := by linarith


/-- The near-set integrand, majorising `1_{pfSet₂} g |X - y|^{-2}`. -/
noncomputable def pfK₂ (c A P p r : ℝ) (X V : Pos) (ζ : Phase) : ℝ :=
  (pfSet₂ p r X V).indicator (fun ζ : Phase => A * pfTau c P ζ.2 * ‖X - ζ.1‖ ^ (-(2 : ℝ))) ζ

theorem pfK₂_nonneg {c A P p r : ℝ} (hA : 0 ≤ A) (X V : Pos) (ζ : Phase) : 0 ≤ pfK₂ c A P p r X V ζ :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg hA (pfTau_nonneg _ _ _))
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Slice of `pfK₂` in `y` for fixed `w` (M): integrable with integral `4π A r · pfFn`. -/
theorem pfK₂_slice {c A P p r : ℝ} (hp : 0 < p) (hr : 0 < r) (X V w : Pos) :
    Integrable (fun y : Pos => pfK₂ c A P p r X V (y, w)) ∧
    ∫ y : Pos, pfK₂ c A P p r X V (y, w) = 4 * Real.pi * A * r * pfFn c P p V w := by
  by_cases hcond : p ≤ ‖w‖ ∧ p ≤ ‖w - V‖
  · obtain ⟨ha, hb⟩ := hcond
    have ha0 : 0 < ‖w‖ := hp.trans_le ha
    have hb0 : 0 < ‖w - V‖ := hp.trans_le hb
    set R : ℝ := r / (‖w‖ ^ 2 * ‖w - V‖) with hR
    have hR0 : 0 < R := by positivity
    have hfun : (fun y : Pos => pfK₂ c A P p r X V (y, w)) =
        fun y => (A * pfTau c P w) *
          (closedBall X R).indicator (fun y : Pos => ‖X - y‖ ^ (-(2 : ℝ))) y := by
      funext y
      unfold pfK₂ pfSet₂
      by_cases hy : ‖y - X‖ ≤ R
      · have hmem : (y, w) ∈ {ζ : Phase | p ≤ ‖ζ.2‖ ∧ p ≤ ‖ζ.2 - V‖ ∧
            ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)} := ⟨ha, hb, hy⟩
        have hmem2 : y ∈ closedBall X R := by rw [mem_closedBall, dist_eq_norm]; exact hy
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
      · have hmem : (y, w) ∉ {ζ : Phase | p ≤ ‖ζ.2‖ ∧ p ≤ ‖ζ.2 - V‖ ∧
            ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)} := fun h => hy h.2.2
        have hmem2 : y ∉ closedBall X R := by rw [mem_closedBall, dist_eq_norm]; exact hy
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem2, mul_zero]
    obtain ⟨hi, hint⟩ := integral_closedBall_inv_sq X hR0
    rw [hfun]
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, hint]
    have e : pfFn c P p V w = pfTau c P w * ‖w‖ ^ (-(2 : ℝ)) * ‖w - V‖ ^ (-(1 : ℝ)) := by
      unfold pfFn; simp [ha, hb]
    rw [e, hR, Real.rpow_neg ha0.le, Real.rpow_neg hb0.le, Real.rpow_two, Real.rpow_one]
    field_simp
  · have hfun : (fun y : Pos => pfK₂ c A P p r X V (y, w)) = fun _ => 0 := by
      funext y
      unfold pfK₂ pfSet₂
      have : (y, w) ∉ {ζ : Phase | p ≤ ‖ζ.2‖ ∧ p ≤ ‖ζ.2 - V‖ ∧
            ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)} := fun h => hcond ⟨h.1, h.2.1⟩
      rw [Set.indicator_of_notMem this]
    rw [hfun]
    refine ⟨integrable_zero _ _ _, ?_⟩
    have e : pfFn c P p V w = 0 := by
      unfold pfFn; simp [hcond]
    rw [e]
    simp


theorem pfFn_nonneg (c P p : ℝ) (V w : Pos) : 0 ≤ pfFn c P p V w := by
  unfold pfFn
  split_ifs
  · exact mul_nonneg (mul_nonneg (pfTau_nonneg _ _ _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_rfl

theorem measurable_pfTau (c P : ℝ) : Measurable (pfTau c P) := by
  unfold pfTau; fun_prop

theorem measurable_pfFn (c P p : ℝ) (V : Pos) : Measurable (pfFn c P p V) := by
  unfold pfFn
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_const (measurable_norm.comp (measurable_id.sub measurable_const)))
  · exact ((measurable_pfTau c P).mul (measurable_norm.pow_const _)).mul
      ((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const _)

theorem measurable_pfK₂ (c A P p r : ℝ) (X V : Pos) : Measurable (pfK₂ c A P p r X V) := by
  unfold pfK₂
  refine Measurable.indicator ?_ (measurableSet_pfSet₂ p r X V)
  exact (measurable_const.mul ((measurable_pfTau c P).comp measurable_snd)).mul
    ((measurable_norm.comp (measurable_const.sub measurable_fst)).pow_const _)

/-- Near set (M-H): `∫_{pfSet₂} g |X - y|^{-2} ≤ C₂ A r (1 + log(2P/p))` for
`g ≤ A e^{-c(|w| - P)_+}`. Hint: integrate `y` first: `∫_{|y-X| ≤ R} |y-X|^{-2} = 4πR`, so the
integral is `≤ 4π A r ∫_{|w|,|w-V| ≥ p} τ(w) |w|^{-2} |w-V|^{-1} dw`. Where `|w-V| ≥ |w|/2`:
`≤ 2∫_{|w| ≥ p} τ |w|^{-3} ≤ 8π log(2P/p) + 16π/c³` (`integral_fun_norm_addHaar`). Where
`|w-V| < |w|/2`: `|w| ≥ (2/3)|V|`, `|w - V| < |V|`, `≤ (9/4)|V|^{-2} ∫_{|u|<|V|} |u|^{-1} = 9π/2`
(`integral_rpow_norm_ball`, `s = 1`). -/
theorem setIntegral_pfSet₂_le {c : ℝ} (hc : 0 < c) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (A P p r : ℝ) (g : Phase → ℝ), 0 ≤ A → 1 ≤ P → 0 < p → p ≤ 2 * P →
      0 < r → (∀ ζ, 0 ≤ g ζ) → (∀ ζ, g ζ ≤ A * Real.exp (-(c * max 0 (‖ζ.2‖ - P)))) →
      ∀ X V : Pos, ∫ ζ in pfSet₂ p r X V, g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) ≤
        C₂ * A * r * (1 + Real.log (2 * P / p)) := by
  set Ic : ℝ := ∫ w : Pos, Real.exp (-((c / 2) * ‖w‖)) with hIc
  have hIc0 : 0 ≤ Ic := integral_nonneg fun w => (Real.exp_pos _).le
  have hexp : Integrable (fun w : Pos => Real.exp (-((c / 2) * ‖w‖))) :=
    integrable_exp_neg_const_mul_norm (half_pos hc)
  refine ⟨4 * Real.pi * (8 * Real.pi + 2 * Ic + 9 * Real.pi / 2), by positivity, ?_⟩
  intro A P p r g hA hP hp hpP hr hg0 hgA X V
  have hann := integral_annulus hp hpP
  have hH1 : Integrable (pfH1 c P p) := (hann.1.add hexp).const_mul 2
  have hH2 : Integrable (pfH2 V) := by
    by_cases hV : V = 0
    · have : pfH2 V = fun _ => 0 := by
        funext w
        unfold pfH2
        simp [hV]
      rw [this]; exact integrable_zero _ _ _
    · have hv : 0 < ‖V‖ := norm_pos_iff.2 hV
      exact (integral_ball_inv V hv).1.const_mul _
  have hH2int : ∫ w, pfH2 V w ≤ 9 * Real.pi / 2 := by
    by_cases hV : V = 0
    · have : pfH2 V = fun _ => 0 := by
        funext w
        unfold pfH2
        simp [hV]
      rw [this]; simp; positivity
    · have hv : 0 < ‖V‖ := norm_pos_iff.2 hV
      unfold pfH2
      rw [integral_const_mul, (integral_ball_inv V hv).2]
      refine le_of_eq ?_
      field_simp
      norm_num
  have hH1int : ∫ w, pfH1 c P p w = 2 * (4 * Real.pi * Real.log (2 * P / p) + Ic) := by
    unfold pfH1
    rw [integral_const_mul, integral_add hann.1 hexp, hann.2]
  have hk₂m := measurable_pfK₂ c A P p r X V
  have hk₂i : Integrable (pfK₂ c A P p r X V) := by
    show Integrable (pfK₂ c A P p r X V) ((volume : Measure Pos).prod (volume : Measure Pos))
    rw [integrable_prod_iff' hk₂m.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun w => (pfK₂_slice hp hr X V w).1, ?_⟩
    have : (fun w : Pos => ∫ y : Pos, ‖pfK₂ c A P p r X V (y, w)‖) =
        fun w => 4 * Real.pi * A * r * pfFn c P p V w := by
      funext w
      rw [← (pfK₂_slice (c := c) (A := A) (P := P) hp hr X V w).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (pfK₂_nonneg hA X V _)]
    rw [this]
    refine Integrable.mono' ((hH1.add hH2).const_mul (4 * Real.pi * A * r)) 
      ((measurable_pfFn c P p V).const_mul _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (pfFn_nonneg _ _ _ _ _))]
    exact mul_le_mul_of_nonneg_left (pfFn_le hc hP hp V w) (by positivity)
  -- compare with `pfK₂`
  have hstep1 : ∫ ζ in pfSet₂ p r X V, g ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) ≤
      ∫ ζ, pfK₂ c A P p r X V ζ := by
    rw [← integral_indicator (measurableSet_pfSet₂ p r X V)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ => ?_) hk₂i
      (Filter.Eventually.of_forall fun ζ => ?_)
    · exact Set.indicator_nonneg (fun ζ _ => mul_nonneg (hg0 _) (Real.rpow_nonneg (norm_nonneg _) _)) _
    · unfold pfK₂
      by_cases hζ : ζ ∈ pfSet₂ p r X V
      · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ]
        exact mul_le_mul_of_nonneg_right (hgA ζ) (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ]
  refine hstep1.trans ?_
  have hstep2 : ∫ ζ, pfK₂ c A P p r X V ζ = ∫ w : Pos, 4 * Real.pi * A * r * pfFn c P p V w := by
    have : ∫ ζ : Phase, pfK₂ c A P p r X V ζ = ∫ w : Pos, ∫ y : Pos, pfK₂ c A P p r X V (y, w) :=
      MeasureTheory.integral_prod_symm _ hk₂i
    rw [this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    exact (pfK₂_slice hp hr X V w).2
  rw [hstep2, integral_const_mul]
  have hfnle : ∫ w, pfFn c P p V w ≤ ∫ w, (pfH1 c P p w + pfH2 V w) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => pfFn_nonneg _ _ _ _ _)
      (hH1.add hH2) (Filter.Eventually.of_forall fun w => pfFn_le hc hP hp V w)
  rw [integral_add hH1 hH2, hH1int] at hfnle
  have hlog : 0 ≤ Real.log (2 * P / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  have hAr : 0 ≤ 4 * Real.pi * A * r := by positivity
  calc 4 * Real.pi * A * r * ∫ w, pfFn c P p V w
      ≤ 4 * Real.pi * A * r * (2 * (4 * Real.pi * Real.log (2 * P / p) + Ic) + 9 * Real.pi / 2) :=
        mul_le_mul_of_nonneg_left (hfnle.trans (by linarith)) hAr
    _ ≤ _ := by
        have : 0 ≤ A * r := by positivity
        nlinarith [mul_nonneg this (mul_nonneg hIc0 hlog), mul_nonneg this (mul_nonneg Real.pi_pos.le hlog),
          mul_nonneg this Real.pi_pos.le, mul_nonneg this hIc0, Real.pi_pos]


open intervalIntegral in
/-- The model integral `∫_c^d max(δ, |τ|)^{-2} dτ ≤ 4/δ` (M): `2/δ` from `[-δ, δ]` and `1/δ`
from each tail. -/
theorem integral_max_inv_sq_le {δ : ℝ} (hδ : 0 < δ) {c d : ℝ} (hcd : c ≤ d) :
    ∫ τ in c..d, (max δ |τ|) ^ (-2 : ℤ) ≤ 4 / δ := by
  set k : ℝ → ℝ := fun τ => (max δ |τ|) ^ (-2 : ℤ) with hk
  have hpos : ∀ τ : ℝ, 0 < max δ |τ| := fun τ => lt_max_of_lt_left hδ
  have hkc : Continuous k :=
    (continuous_const.max continuous_abs).zpow₀ _ (fun τ => Or.inl (hpos τ).ne')
  have hk0 : ∀ τ, 0 ≤ k τ := fun τ => zpow_nonneg (hpos τ).le _
  set R : ℝ := max (max |c| |d|) δ with hR
  have hRδ : δ ≤ R := le_max_right _ _
  have hcR : -R ≤ c := by
    have : |c| ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    linarith [neg_abs_le c]
  have hdR : d ≤ R := by
    have : |d| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    linarith [le_abs_self d]
  have h1 : ∫ τ in c..d, k τ ≤ ∫ τ in (-R)..R, k τ :=
    intervalIntegral.integral_mono_interval hcR hcd hdR
      (Filter.Eventually.of_forall hk0) (hkc.intervalIntegrable _ _)
  refine h1.trans ?_
  have hsplit : ∫ τ in (-R)..R, k τ = (∫ τ in (-R)..(-δ), k τ) + (∫ τ in (-δ)..δ, k τ) +
      ∫ τ in δ..R, k τ := by
    rw [integral_add_adjacent_intervals (hkc.intervalIntegrable _ _) (hkc.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hkc.intervalIntegrable _ _) (hkc.intervalIntegrable _ _)]
  have hmid : ∫ τ in (-δ)..δ, k τ = 2 / δ := by
    have : ∀ τ ∈ uIcc (-δ) δ, k τ = (δ ^ 2)⁻¹ := by
      intro τ hτ
      rw [uIcc_of_le (by linarith)] at hτ
      have : max δ |τ| = δ := max_eq_left (abs_le.2 hτ)
      simp [hk, this, zpow_neg]
    rw [integral_congr this]
    simp
    field_simp
    ring
  have hright : ∫ τ in δ..R, k τ = δ⁻¹ - R⁻¹ := by
    have : ∀ τ ∈ uIcc δ R, k τ = τ ^ (-2 : ℤ) := by
      intro τ hτ
      rw [uIcc_of_le hRδ] at hτ
      have : max δ |τ| = τ := by
        rw [abs_of_pos (by linarith [hτ.1])]; exact max_eq_right hτ.1
      simp [hk, this]
    rw [integral_congr this, integral_zpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le hRδ]; exact fun h => by linarith [h.1]⟩)]
    norm_num
    ring
  have hleft : ∫ τ in (-R)..(-δ), k τ = δ⁻¹ - R⁻¹ := by
    have : ∀ τ ∈ uIcc (-R) (-δ), k τ = τ ^ (-2 : ℤ) := by
      intro τ hτ
      rw [uIcc_of_le (by linarith)] at hτ
      have : max δ |τ| = -τ := by
        rw [abs_of_neg (by linarith [hτ.2])]; exact max_eq_right (by linarith [hτ.2])
      simp [hk, this]
    rw [integral_congr this, integral_zpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le (by linarith)]; exact fun h => by linarith [h.2]⟩)]
    norm_num
    ring
  rw [hsplit, hmid, hright, hleft]
  have : 0 ≤ R⁻¹ := by positivity
  have e : 4 / δ = δ⁻¹ + 2 / δ + δ⁻¹ := by field_simp; ring
  rw [e]; linarith

/-- Time integral along nearly straight relative motion (M): if `y' = u` with
`|u - u₀| ≤ |u₀|/3` on `[a, b]`, then `∫ₐᵇ 1_{|y| ≥ δ} |y|^{-2} ≤ 6 / (|u₀| δ)`. Hint:
`h(s) = ⟨y(s), u₀/|u₀|⟩` has `h' ≥ (2/3)|u₀|`; `1_{|y| ≥ δ}|y|^{-2} ≤ max(δ, |h|)^{-2}
≤ (3/(2|u₀|)) h' max(δ,|h|)^{-2}`; substitute (`intervalIntegral.integral_comp_mul_deriv`) and
`∫_ℝ max(δ, |τ|)^{-2} dτ = 4/δ`. -/
theorem intervalIntegral_inv_sq_le {y u : ℝ → Pos} {a b δ : ℝ} {u₀ : Pos} (hab : a ≤ b)
    (hδ : 0 < δ) (hu₀ : u₀ ≠ 0) (hy : ∀ s ∈ Icc a b, HasDerivAt y (u s) s)
    (hu : ContinuousOn u (Icc a b)) (hu₀' : ∀ s ∈ Icc a b, ‖u s - u₀‖ ≤ ‖u₀‖ / 3) :
    ∫ s in a..b, (if δ ≤ ‖y s‖ then ‖y s‖ ^ (-(2 : ℝ)) else 0) ≤ 6 / (‖u₀‖ * δ) := by
  have hn : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀
  set e : Pos := ‖u₀‖⁻¹ • u₀ with he
  have hne : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hue : inner ℝ u₀ e = ‖u₀‖ := by
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  set k : ℝ → ℝ := fun τ => (max δ |τ|) ^ (-2 : ℤ) with hk
  have hpos : ∀ τ : ℝ, 0 < max δ |τ| := fun τ => lt_max_of_lt_left hδ
  have hkc : Continuous k :=
    (continuous_const.max continuous_abs).zpow₀ _ (fun τ => Or.inl (hpos τ).ne')
  have hk0 : ∀ τ, 0 ≤ k τ := fun τ => zpow_nonneg (hpos τ).le _
  set h : ℝ → ℝ := fun s => inner ℝ (y s) e with hh
  set h' : ℝ → ℝ := fun s => inner ℝ (u s) e with hh'
  have hhd : ∀ s ∈ uIcc a b, HasDerivAt h (h' s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have := (hy s hs).inner ℝ (hasDerivAt_const s e)
    simpa [hh, hh'] using this
  have hh'c : ContinuousOn h' (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hu.inner continuousOn_const
  have hlow : ∀ s ∈ Icc a b, 2 * ‖u₀‖ / 3 ≤ h' s := by
    intro s hs
    have h1 : inner ℝ (u s - u₀) e ≥ -‖u s - u₀‖ := by
      have := abs_real_inner_le_norm (u s - u₀) e
      rw [hne, mul_one] at this
      linarith [neg_abs_le (inner ℝ (u s - u₀) e)]
    have h2 : h' s = ‖u₀‖ + inner ℝ (u s - u₀) e := by
      simp only [hh']
      rw [← hue, ← inner_add_left]; congr 1; abel
    have := hu₀' s hs
    rw [h2]; linarith
  have hm : 0 < 2 * ‖u₀‖ / 3 := by positivity
  have hpt : ∀ s ∈ Icc a b, (if δ ≤ ‖y s‖ then ‖y s‖ ^ (-(2 : ℝ)) else 0) ≤
      (3 / (2 * ‖u₀‖)) * ((k ∘ h) s * h' s) := by
    intro s hs
    have hkm : k (h s) ≤ k (h s) * h' s / (2 * ‖u₀‖ / 3) := by
      rw [le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (hlow s hs) (hk0 _)
    have e1 : (3 / (2 * ‖u₀‖)) * ((k ∘ h) s * h' s) = k (h s) * h' s / (2 * ‖u₀‖ / 3) := by
      simp only [Function.comp]; field_simp
    rw [e1]
    split_ifs with hd
    · refine le_trans ?_ hkm
      have hyh : |h s| ≤ ‖y s‖ := by
        have := abs_real_inner_le_norm (y s) e
        rwa [hne, mul_one] at this
      have hmax : max δ |h s| ≤ ‖y s‖ := max_le hd hyh
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      simp only [hk]
      rw [zpow_neg]
      exact inv_anti₀ (pow_pos (hpos _) 2) (pow_le_pow_left₀ (hpos _).le hmax 2)
    · exact (div_nonneg (mul_nonneg (hk0 _) (hlow s hs |> fun h => by linarith)) hm.le)
  have hRHS : ∫ s in a..b, (3 / (2 * ‖u₀‖)) * ((k ∘ h) s * h' s) ≤ 6 / (‖u₀‖ * δ) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_deriv hhd hh'c hkc]
    have hbound : ∫ τ in (h a)..(h b), k τ ≤ 4 / δ := by
      rcases le_total (h a) (h b) with hle | hle
      · exact integral_max_inv_sq_le hδ hle
      · rw [intervalIntegral.integral_symm]
        have : 0 ≤ ∫ τ in (h b)..(h a), k τ := intervalIntegral.integral_nonneg hle (fun τ _ => hk0 τ)
        have : 0 ≤ 4 / δ := by positivity
        linarith
    calc 3 / (2 * ‖u₀‖) * ∫ τ in (h a)..(h b), k τ ≤ 3 / (2 * ‖u₀‖) * (4 / δ) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 6 / (‖u₀‖ * δ) := by field_simp; ring
  by_cases hint : IntervalIntegrable (fun s => if δ ≤ ‖y s‖ then ‖y s‖ ^ (-(2 : ℝ)) else 0) volume a b
  · refine le_trans (intervalIntegral.integral_mono_on hab hint ?_ hpt) hRHS
    have hc : ContinuousOn (fun s => (3 / (2 * ‖u₀‖)) * ((k ∘ h) s * h' s)) (uIcc a b) := by
      refine continuousOn_const.mul (ContinuousOn.mul ?_ hh'c)
      refine (hkc.comp_continuousOn ?_)
      exact fun s hs => (hhd s hs).continuousAt.continuousWithinAt
    exact hc.intervalIntegrable
  · rw [intervalIntegral.integral_undef hint]
    positivity


/-- Time integral along a pair of characteristics (H): for characteristics `(X, V)` and `(Y, W)`
with accelerations bounded by `Eb` on `[a, b]` and `(b - a) Eb ≤ p/8`, the `lintegral` of
`1_{good}(s) |Y - X|^{-2}` over `(a, b]` is at most `12 |W(b)|² / r`, where `good` is the
Pfaffelmoser condition `|W|, |W - V| ≥ p`, `|Y - X| > r / (|W|² |W - V|)`. Route: velocity
variation `≤ p/8`; `|W - V - u₀| ≤ p/4 ≤ |u₀|/3` for `u₀ = (W - V)(b)`;
`|Y - X| ≥ δ` on the good set; `intervalIntegral_inv_sq_le`. -/
theorem lintegral_good_time_le {a b Eb p r : ℝ} (hab : a ≤ b) (hp : 0 < p) (hr : 0 < r)
    (hΔE : (b - a) * Eb ≤ p / 8) {X V Y W aV bW : ℝ → Pos}
    (hX : ∀ s ∈ Icc a b, HasDerivAt X (V s) s) (hY : ∀ s ∈ Icc a b, HasDerivAt Y (W s) s)
    (hV : ∀ s ∈ Icc a b, HasDerivAt V (aV s) s) (hW : ∀ s ∈ Icc a b, HasDerivAt W (bW s) s)
    (haV : ∀ s ∈ Icc a b, ‖aV s‖ ≤ Eb) (hbW : ∀ s ∈ Icc a b, ‖bW s‖ ≤ Eb) :
    ∫⁻ s in Ioc a b, ENNReal.ofReal (if p ≤ ‖W s‖ ∧ p ≤ ‖W s - V s‖ ∧
        r / (‖W s‖ ^ 2 * ‖W s - V s‖) < ‖Y s - X s‖ then ‖Y s - X s‖ ^ (-(2 : ℝ)) else 0) ≤
      ENNReal.ofReal (12 * ‖W b‖ ^ 2 / r) := by
  set cond : ℝ → Prop := fun s => p ≤ ‖W s‖ ∧ p ≤ ‖W s - V s‖ ∧
    r / (‖W s‖ ^ 2 * ‖W s - V s‖) < ‖Y s - X s‖ with hcond
  classical
  set h : ℝ → ℝ := fun s => if cond s then ‖Y s - X s‖ ^ (-(2 : ℝ)) else 0 with hh
  have hEb : 0 ≤ Eb := (norm_nonneg _).trans (haV a ⟨le_rfl, hab⟩)
  by_cases hex : ∃ s ∈ Icc a b, cond s
  swap
  · push Not at hex
    have : ∀ s ∈ Ioc a b, ENNReal.ofReal (h s) = 0 := by
      intro s hs
      simp [hh, hex s ⟨hs.1.le, hs.2⟩]
    rw [setLIntegral_congr_fun measurableSet_Ioc this]
    simp
  obtain ⟨s₀, hs₀, hc₀⟩ := hex
  -- velocity variation
  have hWvar : ∀ s ∈ Icc a b, ‖W b - W s‖ ≤ p / 8 := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := W) (f' := bW) (C := Eb)
      (a := s) (b := b) (fun x hx => (hW x ⟨hs.1.trans hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => hbW x ⟨hs.1.trans hx.1, hx.2.le⟩) b ⟨hs.2, le_rfl⟩
    refine this.trans ?_
    calc Eb * (b - s) ≤ Eb * (b - a) := by gcongr; exact hs.1
      _ ≤ p / 8 := by linarith
  have hVvar : ∀ s ∈ Icc a b, ‖V b - V s‖ ≤ p / 8 := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := V) (f' := aV) (C := Eb)
      (a := s) (b := b) (fun x hx => (hV x ⟨hs.1.trans hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx => haV x ⟨hs.1.trans hx.1, hx.2.le⟩) b ⟨hs.2, le_rfl⟩
    refine this.trans ?_
    calc Eb * (b - s) ≤ Eb * (b - a) := by gcongr; exact hs.1
      _ ≤ p / 8 := by linarith
  set w : Pos := W b with hw
  set u₀ : Pos := W b - V b with hu₀
  have hwlow : 7 * p / 8 ≤ ‖w‖ := by
    have h1 := hc₀.1
    have h2 := hWvar s₀ hs₀
    have := norm_sub_norm_le (W s₀) (W b)
    rw [norm_sub_rev] at h2
    have h3 : ‖W s₀‖ - ‖W b‖ ≤ ‖W s₀ - W b‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h3
    linarith
  have hdu : ∀ s ∈ Icc a b, ‖(W s - V s) - u₀‖ ≤ p / 4 := by
    intro s hs
    have e : (W s - V s) - u₀ = -(W b - W s) + (V b - V s) := by simp only [hu₀]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith [hWvar s hs, hVvar s hs]
  have hu₀low : 3 * p / 4 ≤ ‖u₀‖ := by
    have h1 := hc₀.2.1
    have h2 := hdu s₀ hs₀
    have h3 : ‖W s₀ - V s₀‖ - ‖u₀‖ ≤ ‖(W s₀ - V s₀) - u₀‖ := norm_sub_norm_le _ _
    linarith
  have hu₀ne : u₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu₀low; linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hu₀0 : 0 < ‖u₀‖ := by linarith
  set δ : ℝ := r / (‖w‖ ^ 2 * ‖u₀‖ * (256 / 147)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hDd : ∀ s ∈ Icc a b, HasDerivAt (fun s => Y s - X s) (W s - V s) s :=
    fun s hs => (hY s hs).sub (hX s hs)
  have hWc : ContinuousOn W (Icc a b) := fun s hs => (hW s hs).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc a b) := fun s hs => (hV s hs).continuousAt.continuousWithinAt
  have hDc : ContinuousOn (fun s => Y s - X s) (Icc a b) :=
    fun s hs => (hDd s hs).continuousAt.continuousWithinAt
  have hbound := intervalIntegral_inv_sq_le (y := fun s => Y s - X s) (u := fun s => W s - V s)
    (a := a) (b := b) (δ := δ) (u₀ := u₀) hab hδ0 hu₀ne hDd (hWc.sub hVc)
    (fun s hs => by have := hdu s hs; linarith)
  set ht : ℝ → ℝ := fun s => if δ ≤ ‖Y s - X s‖ then ‖Y s - X s‖ ^ (-(2 : ℝ)) else 0 with hht
  have hpt : ∀ s ∈ Icc a b, h s ≤ ht s := by
    intro s hs
    by_cases hcs : cond s
    · have hWs : ‖W s‖ ≤ 8 / 7 * ‖w‖ := by
        have : ‖W s‖ ≤ ‖w‖ + ‖W b - W s‖ := by
          have := norm_add_le (W b) (W s - W b)
          have e : W b + (W s - W b) = W s := by abel
          rw [e] at this
          rw [norm_sub_rev] at this
          simpa [hw, add_comm] using this
        linarith [hWvar s hs]
      have hus : ‖W s - V s‖ ≤ 4 / 3 * ‖u₀‖ := by
        have := norm_sub_norm_le (W s - V s) u₀
        have := hdu s hs
        have h3 : ‖W s - V s‖ - ‖u₀‖ ≤ ‖(W s - V s) - u₀‖ := norm_sub_norm_le _ _
        linarith
      have hWpos : 0 < ‖W s‖ := hp.trans_le hcs.1
      have hupos : 0 < ‖W s - V s‖ := hp.trans_le hcs.2.1
      have hQ : ‖W s‖ ^ 2 * ‖W s - V s‖ ≤ ‖w‖ ^ 2 * ‖u₀‖ * (256 / 147) := by
        have h1 : ‖W s‖ ^ 2 ≤ (8 / 7 * ‖w‖) ^ 2 := pow_le_pow_left₀ hWpos.le hWs 2
        calc ‖W s‖ ^ 2 * ‖W s - V s‖ ≤ (8 / 7 * ‖w‖) ^ 2 * (4 / 3 * ‖u₀‖) :=
              mul_le_mul h1 hus hupos.le (by positivity)
          _ = _ := by ring
      have hδle : δ ≤ r / (‖W s‖ ^ 2 * ‖W s - V s‖) := by
        rw [hδ]
        exact div_le_div_of_nonneg_left hr.le (by positivity) hQ
      have hdl : δ ≤ ‖Y s - X s‖ := hδle.trans hcs.2.2.le
      simp only [hh, hht, hcs, hdl, ite_true]
      exact le_rfl
    · simp only [hh, hcs, ite_false]
      simp only [hht]
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
  have hlin1 : ∫⁻ s in Ioc a b, ENNReal.ofReal (h s) ≤ ∫⁻ s in Ioc a b, ENNReal.ofReal (ht s) :=
    setLIntegral_mono' measurableSet_Ioc
      (fun s hs => ENNReal.ofReal_le_ofReal (hpt s ⟨hs.1.le, hs.2⟩))
  refine hlin1.trans ?_
  -- integrability of `ht` on `(a, b]`
  set g : ℝ → ℝ := fun t => if δ ≤ t then t ^ (-(2 : ℝ)) else 0 with hg
  have hgm : Measurable g := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact measurable_id.pow_const _
  have hnorm : AEMeasurable (fun s => ‖Y s - X s‖) (volume.restrict (Ioc a b)) :=
    (hDc.mono Ioc_subset_Icc_self).norm.aemeasurable measurableSet_Ioc
  have hhtm : AEStronglyMeasurable ht (volume.restrict (Ioc a b)) :=
    (hgm.comp_aemeasurable hnorm).aestronglyMeasurable
  have hht0 : ∀ s, 0 ≤ ht s := fun s => by
    simp only [hht]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  have hhtb : ∀ s, ht s ≤ δ ^ (-(2 : ℝ)) := fun s => by
    simp only [hht]; split_ifs with hs
    · exact Real.rpow_le_rpow_of_nonpos hδ0 hs (by norm_num)
    · exact (Real.rpow_nonneg hδ0.le _)
  have hint : IntegrableOn ht (Ioc a b) := by
    refine Integrable.mono' (g := fun _ => δ ^ (-(2 : ℝ))) (integrable_const _) hhtm ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hht0 s)]
    exact hhtb s
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hht0),
    ← intervalIntegral.integral_of_le hab]
  refine ENNReal.ofReal_le_ofReal (hbound.trans ?_)
  have e : 6 / (‖u₀‖ * δ) = 6 * (256 / 147) * ‖w‖ ^ 2 / r := by
    rw [hδ]; field_simp
  rw [e]
  have : 0 ≤ ‖w‖ ^ 2 / r := by positivity
  rw [mul_div_assoc, mul_div_assoc]
  nlinarith


/-- `ofReal` of a set integral of a nonnegative function is at most the set `lintegral` (equality
when integrable, and the Bochner integral is `0` otherwise). -/
theorem ofReal_setIntegral_le_lintegral {S : Set Phase} {F : Phase → ℝ} (hF : ∀ ζ, 0 ≤ F ζ) :
    ENNReal.ofReal (∫ ζ in S, F ζ) ≤ ∫⁻ ζ in S, ENNReal.ofReal (F ζ) := by
  by_cases hi : IntegrableOn F S
  · exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hF)).le
  · rw [integral_undef hi]; simp

section Pfaffelmoser

variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}

/-- Good set, `lintegral` form (H): for every `z₁`, the time `lintegral` of the good-set integrals
along the characteristic of `z₁` over `(s₁ - Δ, s₁]` is at most `12 KE(s₁)/r`. Proof: change of
variables by `φ s s₁` (Liouville, `f_s ∘ φ_{s,s₁} = f_{s₁}`), Tonelli in `(s, z)`, and
`lintegral_good_time_le` for each `z`. -/
theorem IsVPFlowOn.lintegral_pfSet₃_le (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t Eb p r Δ s₁ : ℝ} (ht : t ≤ T₀)
    (hEb : ∀ s ∈ Icc 0 t, ∀ x, ‖selfField ω f s x‖ ≤ Eb) (hp : 0 < p) (hr : 0 < r)
    (hΔ : 0 ≤ Δ) (hΔE : Δ * Eb ≤ p / 8) (hs₁ : s₁ ∈ Icc Δ t) (z₁ : Phase) :
    ∫⁻ s in Ioc (s₁ - Δ) s₁, ∫⁻ ζ in pfSet₃ p r (φ s s₁ z₁).1 (φ s s₁ z₁).2,
        ENNReal.ofReal (f s ζ * ‖(φ s s₁ z₁).1 - ζ.1‖ ^ (-(2 : ℝ))) ≤
      ENNReal.ofReal (12 * kineticEnergy f s₁ / r) := by
  have hs₁T : s₁ ∈ Icc 0 T₀ := ⟨by linarith [hs₁.1], hs₁.2.trans ht⟩
  have hle : s₁ - Δ ≤ s₁ := by linarith
  have hIcc : ∀ s ∈ Icc (s₁ - Δ) s₁, s ∈ Icc 0 t := fun s hs =>
    ⟨by linarith [hs.1, hs₁.1], hs.2.trans hs₁.2⟩
  -- transport at `s₁`
  have hf₁ : ∀ z, f s₁ z = fin (φ 0 s₁ z) := fun z => hfl.transport s₁ hs₁T z
  have hf₁0 : ∀ z, 0 ≤ f s₁ z := fun z => by rw [hf₁]; exact (hfin.pos _).le
  have hf₁m : Measurable (f s₁) := by
    have : f s₁ = fun z => fin (φ 0 s₁ z) := funext hf₁
    rw [this]
    exact hfin.contDiff.continuous.measurable.comp (hfl.continuous_flow 0 s₁).measurable
  -- pointwise rewriting of the inner integral
  have hfs : ∀ s ∈ Icc (s₁ - Δ) s₁, ∀ z, f s (φ s s₁ z) = f s₁ z := by
    intro s hs z
    have hsT : s ∈ Icc 0 T₀ := let h := hIcc s hs; ⟨h.1, h.2.trans ht⟩
    rw [hfl.transport s hsT, hf₁, hfl.comp]
  set Xf : ℝ → Pos := fun s => (φ s s₁ z₁).1 with hXf
  set Vf : ℝ → Pos := fun s => (φ s s₁ z₁).2 with hVf
  classical
  set Ψ : ℝ → Phase → ENNReal := fun s z =>
    if φ s s₁ z ∈ pfSet₃ p r (Xf s) (Vf s) then
      ENNReal.ofReal (f s₁ z * ‖Xf s - (φ s s₁ z).1‖ ^ (-(2 : ℝ))) else 0 with hΨ
  -- step 1: change of variables
  have hstep1 : ∀ s ∈ Ioc (s₁ - Δ) s₁, ∫⁻ ζ in pfSet₃ p r (Xf s) (Vf s),
      ENNReal.ofReal (f s ζ * ‖Xf s - ζ.1‖ ^ (-(2 : ℝ))) = ∫⁻ z, Ψ s z := by
    intro s hs
    have hs' : s ∈ Icc (s₁ - Δ) s₁ := ⟨hs.1.le, hs.2⟩
    rw [← lintegral_indicator (measurableSet_pfSet₃ p r (Xf s) (Vf s)),
      ← (hfl.measurePreserving s s₁).lintegral_comp_emb (hfl.measurableEmbedding s s₁)]
    refine lintegral_congr fun z => ?_
    by_cases hz : φ s s₁ z ∈ pfSet₃ p r (Xf s) (Vf s)
    · simp only [Set.indicator_of_mem hz, hΨ, hz, ite_true, hfs s hs' z]
    · simp only [Set.indicator_of_notMem hz, hΨ, hz, ite_false]
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => hstep1 s hs))]
  -- step 2: measurability and Tonelli
  have hYc : Continuous (fun q : ℝ × Phase => (φ q.1 s₁ q.2).1) :=
    continuous_fst.comp (hfl.continuous.comp (by fun_prop : Continuous fun q : ℝ × Phase => (q.1, s₁, q.2)))
  have hWc : Continuous (fun q : ℝ × Phase => (φ q.1 s₁ q.2).2) :=
    continuous_snd.comp (hfl.continuous.comp (by fun_prop : Continuous fun q : ℝ × Phase => (q.1, s₁, q.2)))
  have hφz₁ : Continuous (fun s : ℝ => φ s s₁ z₁) :=
    hfl.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, s₁, z₁))
  have hXc : Continuous (fun q : ℝ × Phase => Xf q.1) :=
    (continuous_fst.comp hφz₁).comp continuous_fst
  have hVc : Continuous (fun q : ℝ × Phase => Vf q.1) :=
    (continuous_snd.comp hφz₁).comp continuous_fst
  have hΨm : Measurable (fun q : ℝ × Phase => Ψ q.1 q.2) := by
    have hset : MeasurableSet {q : ℝ × Phase | φ q.1 s₁ q.2 ∈ pfSet₃ p r (Xf q.1) (Vf q.1)} := by
      have e : {q : ℝ × Phase | φ q.1 s₁ q.2 ∈ pfSet₃ p r (Xf q.1) (Vf q.1)} =
          {q | p ≤ ‖(φ q.1 s₁ q.2).2‖ ∧ p ≤ ‖(φ q.1 s₁ q.2).2 - Vf q.1‖ ∧
            r / (‖(φ q.1 s₁ q.2).2‖ ^ 2 * ‖(φ q.1 s₁ q.2).2 - Vf q.1‖) <
              ‖(φ q.1 s₁ q.2).1 - Xf q.1‖} := rfl
      rw [e]
      have m1 : Measurable fun q : ℝ × Phase => ‖(φ q.1 s₁ q.2).2‖ := hWc.measurable.norm
      have m2 : Measurable fun q : ℝ × Phase => ‖(φ q.1 s₁ q.2).2 - Vf q.1‖ :=
        (hWc.sub hVc).measurable.norm
      have m3 : Measurable fun q : ℝ × Phase => ‖(φ q.1 s₁ q.2).1 - Xf q.1‖ :=
        (hYc.sub hXc).measurable.norm
      exact (measurableSet_le measurable_const m1).inter
        ((measurableSet_le measurable_const m2).inter
          (measurableSet_lt (measurable_const.div ((m1.pow_const 2).mul m2)) m3))
    refine Measurable.ite hset ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ?_
    refine (hf₁m.comp measurable_snd).mul ?_
    exact ((hXc.sub hYc).measurable.norm).pow_const _
  rw [lintegral_lintegral_swap hΨm.aemeasurable]
  -- step 3: the time integral for fixed `z`
  have hΔE' : (s₁ - (s₁ - Δ)) * Eb ≤ p / 8 := by
    have : s₁ - (s₁ - Δ) = Δ := by ring
    rw [this]; exact hΔE
  have hstep3 : ∀ z : Phase, ∫⁻ s in Ioc (s₁ - Δ) s₁, Ψ s z ≤
      ENNReal.ofReal (f s₁ z * (12 * ‖z.2‖ ^ 2 / r)) := by
    intro z
    have hX : ∀ s ∈ Icc (s₁ - Δ) s₁, HasDerivAt (fun s => (φ s s₁ z₁).1) (φ s s₁ z₁).2 s :=
      fun s _ => (hfl.deriv s₁ z₁ s).fst
    have hY : ∀ s ∈ Icc (s₁ - Δ) s₁, HasDerivAt (fun s => (φ s s₁ z).1) (φ s s₁ z).2 s :=
      fun s _ => (hfl.deriv s₁ z s).fst
    have hV : ∀ s ∈ Icc (s₁ - Δ) s₁, HasDerivAt (fun s => (φ s s₁ z₁).2)
        (G s (φ s s₁ z₁).1) s := fun s _ => (hfl.deriv s₁ z₁ s).snd
    have hW : ∀ s ∈ Icc (s₁ - Δ) s₁, HasDerivAt (fun s => (φ s s₁ z).2)
        (G s (φ s s₁ z).1) s := fun s _ => (hfl.deriv s₁ z s).snd
    have hGb : ∀ s ∈ Icc (s₁ - Δ) s₁, ∀ x, ‖G s x‖ ≤ Eb := by
      intro s hs x
      have hsT : s ∈ Icc 0 T₀ := let h := hIcc s hs; ⟨h.1, h.2.trans ht⟩
      rw [hfl.field_eq s hsT]
      exact hEb s (hIcc s hs) x
    have hZA := lintegral_good_time_le (X := fun s => (φ s s₁ z₁).1) (V := fun s => (φ s s₁ z₁).2)
      (Y := fun s => (φ s s₁ z).1) (W := fun s => (φ s s₁ z).2)
      (aV := fun s => G s (φ s s₁ z₁).1) (bW := fun s => G s (φ s s₁ z).1) hle hp hr hΔE'
      hX hY hV hW (fun s hs => hGb s hs _) (fun s hs => hGb s hs _)
    rw [hfl.self] at hZA
    have hpt : ∀ s, Ψ s z = ENNReal.ofReal (f s₁ z) * ENNReal.ofReal
        (if p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ then ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ ^ (-(2 : ℝ))
          else 0) := by
      intro s
      by_cases hz : φ s s₁ z ∈ pfSet₃ p r (Xf s) (Vf s)
      · have hz' : p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ := hz
        simp only [hΨ, hz, hz', and_self, ite_true]
        rw [← ENNReal.ofReal_mul (hf₁0 z), norm_sub_rev (φ s s₁ z₁).1]
      · have hz' : ¬ (p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖) := hz
        simp only [hΨ, hz, hz', ite_false, ENNReal.ofReal_zero, mul_zero]
    calc ∫⁻ s in Ioc (s₁ - Δ) s₁, Ψ s z = ∫⁻ s in Ioc (s₁ - Δ) s₁, ENNReal.ofReal (f s₁ z) *
          ENNReal.ofReal (if p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ then ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ ^ (-(2 : ℝ))
          else 0) := lintegral_congr hpt
      _ = ENNReal.ofReal (f s₁ z) * ∫⁻ s in Ioc (s₁ - Δ) s₁, ENNReal.ofReal
          (if p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ then ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ ^ (-(2 : ℝ))
          else 0) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (f s₁ z) * ENNReal.ofReal (12 * ‖z.2‖ ^ 2 / r) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (hf₁0 z)]
  refine (lintegral_mono hstep3).trans ?_
  -- step 4: integrate in `z`
  have hkin := hfl.integrable_kinetic hfin hs₁T
  have hi : Integrable (fun z : Phase => f s₁ z * (12 * ‖z.2‖ ^ 2 / r)) := by
    refine (hkin.const_mul (12 / r)).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only; field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z =>
    mul_nonneg (hf₁0 z) (by positivity))]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have : ∫ z : Phase, f s₁ z * (12 * ‖z.2‖ ^ 2 / r) = (12 / r) * ∫ z : Phase, ‖z.2‖ ^ 2 * f s₁ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only; field_simp
  rw [this]
  unfold kineticEnergy
  field_simp
/-- Good set (H): along the characteristic `(X, V)(s) = φ s s₁ z₁`,
`∫_{s₁-Δ}^{s₁} ∫_{pfSet₃(s)} f_s |X(s) - y|^{-2} ≤ 12 KE(s₁) / r` if `Δ sup|E| ≤ p/8`. Hint: for
each `s` substitute `ζ = φ s s₁ z` (`measurePreserving`, `f_s ∘ φ_{s,s₁} = f_{s₁}`), swap
`ds dz` (`lintegral_lintegral_swap`); for fixed `z = (y, w)`, if `pfSet₃(s)` holds for some `s`
then `|u(s₁)| ≥ 3p/4`, `|u(s) - u(s₁)| ≤ p/4 ≤ |u(s₁)|/3`, `|W(s)| ≤ (8/7)|w|`, and on
`pfSet₃(s)` `|Y - X| ≥ δ := r / ((64/49)(4/3)|w|² |u(s₁)|)`; `intervalIntegral_inv_sq_le` gives
`≤ 6 (256/147) |w|² / r ≤ 12 |w|² / r`; integrate against `f_{s₁}`. -/
theorem IsVPFlowOn.integral_pfSet₃_le (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t Eb p r Δ s₁ : ℝ} (ht : t ≤ T₀)
    (hEb : ∀ s ∈ Icc 0 t, ∀ x, ‖selfField ω f s x‖ ≤ Eb) (hp : 0 < p) (hr : 0 < r)
    (hΔ : 0 ≤ Δ) (hΔE : Δ * Eb ≤ p / 8) (hs₁ : s₁ ∈ Icc Δ t) (z₁ : Phase) :
    ∫ s in (s₁ - Δ)..s₁, ∫ ζ in pfSet₃ p r (φ s s₁ z₁).1 (φ s s₁ z₁).2,
        f s ζ * ‖(φ s s₁ z₁).1 - ζ.1‖ ^ (-(2 : ℝ)) ≤ 12 * kineticEnergy f s₁ / r := by
  have hs₁T : s₁ ∈ Icc 0 T₀ := ⟨by linarith [hs₁.1], hs₁.2.trans ht⟩
  have hle : s₁ - Δ ≤ s₁ := by linarith
  have hIcc : ∀ s ∈ Ioc (s₁ - Δ) s₁, s ∈ Icc 0 T₀ := fun s hs =>
    ⟨by linarith [hs.1, hs₁.1], hs.2.trans (hs₁.2.trans ht)⟩
  set I : ℝ → ℝ := fun s => ∫ ζ in pfSet₃ p r (φ s s₁ z₁).1 (φ s s₁ z₁).2,
    f s ζ * ‖(φ s s₁ z₁).1 - ζ.1‖ ^ (-(2 : ℝ)) with hI
  have hKE0 : 0 ≤ kineticEnergy f s₁ := by
    unfold kineticEnergy
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) ((hfl.mass hfin hs₁T).1 z)
  have hB0 : 0 ≤ 12 * kineticEnergy f s₁ / r := by positivity
  rw [intervalIntegral.integral_of_le hle]
  by_cases hm : AEStronglyMeasurable I (volume.restrict (Ioc (s₁ - Δ) s₁))
  · have hI0 : 0 ≤ᵐ[volume.restrict (Ioc (s₁ - Δ) s₁)] I := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      exact setIntegral_nonneg (measurableSet_pfSet₃ _ _ _ _) fun ζ _ =>
        mul_nonneg ((hfl.mass hfin (hIcc s hs)).1 ζ) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [integral_eq_lintegral_of_nonneg_ae hI0 hm]
    refine ENNReal.toReal_le_of_le_ofReal hB0 ?_
    refine le_trans ?_ (hfl.lintegral_pfSet₃_le hfin ht hEb hp hr hΔ hΔE hs₁ z₁)
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    exact ofReal_setIntegral_le_lintegral (fun ζ =>
      mul_nonneg ((hfl.mass hfin (hIcc s hs)).1 ζ) (Real.rpow_nonneg (norm_nonneg _) _))
  · rw [integral_non_aestronglyMeasurable hm]
    exact hB0

/-- Velocity increment along a characteristic (L): `|V(s₁) - V(s₁ - Δ)| ≤ ∫ |E(s, X(s))| ds`.
Hint: `deriv`, `field_eq`, `intervalIntegral.integral_eq_sub_of_hasDerivAt` on the velocity
component and `intervalIntegral.norm_integral_le_integral_norm`. -/
theorem IsVPFlowOn.norm_velocity_sub_le (hfl : IsVPFlowOn ω f fin T₀ G φ) {s₁ Δ : ℝ}
    (hΔ : 0 ≤ Δ) (h0 : 0 ≤ s₁ - Δ) (hs₁ : s₁ ≤ T₀) (z : Phase) :
    ‖z.2 - (φ (s₁ - Δ) s₁ z).2‖ ≤ ∫ s in (s₁ - Δ)..s₁, ‖selfField ω f s (φ s s₁ z).1‖ := by
  have hle : s₁ - Δ ≤ s₁ := by linarith
  have hd : ∀ s, HasDerivAt (fun r => (φ r s₁ z).2) (G s (φ s s₁ z).1) s := fun s =>
    (hfl.deriv s₁ z s).snd
  have hcont : Continuous (fun s => G s (φ s s₁ z).1) := by
    have h1 : Continuous (fun s : ℝ => (φ s s₁ z)) :=
      hfl.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, s₁, z))
    exact hfl.field_continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, (φ s s₁ z).1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s₁ - Δ) (b := s₁)
    (fun s _ => hd s) (hcont.intervalIntegrable _ _)
  rw [hfl.self] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hle] at hs
  rw [hfl.field_eq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]

end Pfaffelmoser

/-- Pointwise split of the field over the three Pfaffelmoser sets (L-M):
`|E_s(X)| ≤ ∫ ρ_s(y)|X-y|^{-2} = Σᵢ ∫_{pfSetᵢ} f_s |X-y|^{-2}` (`norm_integral_le_integral_norm`,
`norm_coulombKernel_eq` with `|ω| = 1`, `integral_prod`; the three sets partition `Phase`,
`integral_union`). -/
theorem norm_selfField_le_split {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (f : ℝ → Phase → ℝ) (s : ℝ)
    (hf0 : ∀ z, 0 ≤ f s z) (hfi : Integrable (f s)) (p r : ℝ) (X V : Pos)
    (hint : Integrable (fun ζ : Phase => f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)))) :
    ‖selfField ω f s X‖ ≤ (∫ ζ in pfSet₁ p V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ))) +
      (∫ ζ in pfSet₂ p r X V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ))) +
      ∫ ζ in pfSet₃ p r X V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) := by
  set h : Phase → ℝ := fun ζ => f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) with hh
  have hω1 : |ω| = 1 := by rcases hω with h | h <;> simp [h]
  have h0 : ∀ ζ, 0 ≤ h ζ := fun ζ => mul_nonneg (hf0 ζ) (Real.rpow_nonneg (norm_nonneg _) _)
  -- the field is bounded by the integral of `h`
  have hfield : ‖selfField ω f s X‖ ≤ ∫ ζ, h ζ := by
    have h1 : ‖selfField ω f s X‖ ≤ ∫ y, ‖spatialDensity f s y • coulombKernel ω (X - y)‖ :=
      norm_integral_le_integral_norm _
    refine h1.trans (le_of_eq ?_)
    have e : ∫ ζ : Phase, h ζ = ∫ x, ∫ y, h (x, y) := MeasureTheory.integral_prod h hint
    rw [e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hρ : 0 ≤ spatialDensity f s y := integral_nonneg fun v => hf0 _
    simp only [norm_smul, Real.norm_eq_abs, norm_coulombKernel_eq, hω1, one_mul,
      spatialDensity, hh]
    rw [abs_of_nonneg (integral_nonneg fun v => hf0 _), ← integral_mul_const]
  -- the three sets partition `Phase`
  have mw : Measurable fun ζ : Phase => ‖ζ.2‖ := by fun_prop
  have mu : Measurable fun ζ : Phase => ‖ζ.2 - V‖ := by fun_prop
  have my : Measurable fun ζ : Phase => ‖ζ.1 - X‖ := by fun_prop
  have mq : Measurable fun ζ : Phase => r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖) := by fun_prop
  have hm1 : MeasurableSet (pfSet₁ p V) := by
    unfold pfSet₁
    exact (measurableSet_lt mw measurable_const).union (measurableSet_lt mu measurable_const)
  have hm2 : MeasurableSet (pfSet₂ p r X V) := by
    unfold pfSet₂
    exact (measurableSet_le measurable_const mw).inter
      ((measurableSet_le measurable_const mu).inter (measurableSet_le my mq))
  have hm3 : MeasurableSet (pfSet₃ p r X V) := by
    unfold pfSet₃
    exact (measurableSet_le measurable_const mw).inter
      ((measurableSet_le measurable_const mu).inter (measurableSet_lt mq my))
  have hd12 : Disjoint (pfSet₁ p V) (pfSet₂ p r X V) := by
    rw [Set.disjoint_left]
    rintro ζ h1 ⟨h2, h3, -⟩
    rcases h1 with h1 | h1 <;> linarith
  have hd3 : Disjoint (pfSet₁ p V ∪ pfSet₂ p r X V) (pfSet₃ p r X V) := by
    rw [Set.disjoint_left]
    rintro ζ (h1 | ⟨-, -, h1⟩) ⟨h2, h3, h4⟩
    · rcases h1 with h1 | h1 <;> linarith
    · linarith
  have hu : pfSet₁ p V ∪ pfSet₂ p r X V ∪ pfSet₃ p r X V = Set.univ := by
    refine Set.eq_univ_of_forall fun ζ => ?_
    by_cases a : ‖ζ.2‖ < p
    · exact Or.inl (Or.inl (Or.inl a))
    by_cases b : ‖ζ.2 - V‖ < p
    · exact Or.inl (Or.inl (Or.inr b))
    push Not at a b
    by_cases c : ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)
    · exact Or.inl (Or.inr ⟨a, b, c⟩)
    · exact Or.inr ⟨a, b, not_le.1 c⟩
  have hi : ∀ S : Set Phase, IntegrableOn h S := fun S => hint.integrableOn
  have hsplit : ∫ ζ, h ζ = (∫ ζ in pfSet₁ p V, h ζ) + (∫ ζ in pfSet₂ p r X V, h ζ) +
      ∫ ζ in pfSet₃ p r X V, h ζ := by
    rw [← setIntegral_univ, ← hu, setIntegral_union hd3 hm3 (hi _) (hi _),
      setIntegral_union hd12 hm2 (hi _) (hi _)]
  rw [hsplit] at hfield
  exact hfield

/-- Pfaffelmoser's increment estimate (M, assembly):
`|V(s₁) - V(s₁-Δ)| ≤ C₁ p² Δ + C₂ r Δ (1 + log(2P/p)) + 12K/r`. Hint: `norm_velocity_sub_le`,
`norm_selfField_le_split` at each `s` (integrability from `density_field_le`), integrate:
`setIntegral_pfSet₁_le` (`F = A`, mass) and `setIntegral_pfSet₂_le` (`le_exp_of_dispLe`) give
`Δ` times a constant, `integral_pfSet₃_le` gives `12 KE(s₁)/r ≤ 12K/r`. -/
theorem IsVPFlowOn.pfaffelmoser_increment {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ)
      (G : ℝ → Pos → Pos) (φ : ℝ → ℝ → Phase → Phase), IsShortDatum c M B fin →
      IsVPFlowOn ω f fin T₀ G φ → ∀ t P K Eb p r Δ s₁ : ℝ, t ≤ T₀ → 1 ≤ P → DispLe φ t P →
      (∀ s ∈ Icc 0 t, kineticEnergy f s ≤ K) →
      (∀ s ∈ Icc 0 t, ∀ x, ‖selfField ω f s x‖ ≤ Eb) → 0 < p → p ≤ 2 * P → 0 < r → 0 ≤ Δ →
      Δ * Eb ≤ p / 8 → s₁ ∈ Icc Δ t → ∀ z : Phase,
        ‖z.2 - (φ (s₁ - Δ) s₁ z).2‖ ≤
          C₁ * p ^ 2 * Δ + C₂ * r * Δ * (1 + Real.log (2 * P / p)) + 12 * K / r := by
  by_cases hc : 0 < c
  swap
  · exact ⟨0, 0, le_rfl, le_rfl, fun fin f T₀ G φ h => absurd h.c_pos hc⟩
  obtain ⟨A, hA0, hA⟩ := IsShortDatum.exists_le_exp c M B
  obtain ⟨C₂', hC₂', hC₂⟩ := setIntegral_pfSet₂_le hc
  refine ⟨1 + 110 * A, C₂' * A, by positivity, by positivity,
    fun fin f T₀ G φ hfin hfl t P K Eb p r Δ s₁ ht hP hdisp hK hEb hp hpP hr hΔ hΔE hs₁ z => ?_⟩
  have hs₁T : s₁ ≤ T₀ := hs₁.2.trans ht
  have hs₁0 : 0 ≤ s₁ - Δ := sub_nonneg.2 hs₁.1
  have hle : s₁ - Δ ≤ s₁ := by linarith
  have hvel := hfl.norm_velocity_sub_le hΔ hs₁0 hs₁T z
  -- the density bound on `[0, t]`
  obtain ⟨C₀, hC₀, hdens⟩ := IsVPFlowOn.density_field_le hω c M B
  have hρ := fun s (hs : s ∈ Icc 0 t) => hdens fin f T₀ G φ hfin hfl t P ht hP hdisp s hs
  have htail := hfl.le_exp_of_dispLe hA0.le (hA fin hfin) hc.le ht hdisp
  -- pointwise bound at each time
  have hpt : ∀ s ∈ Icc (s₁ - Δ) s₁, ‖selfField ω f s (φ s s₁ z).1‖ ≤
      ((1 + 110 * A) * p ^ 2 + C₂' * A * r * (1 + Real.log (2 * P / p))) +
      ∫ ζ in pfSet₃ p r (φ s s₁ z).1 (φ s s₁ z).2, f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ)) := by
    intro s hs
    have hst : s ∈ Icc 0 t := ⟨by linarith [hs.1], hs.2.trans hs₁.2⟩
    have hsT : s ∈ Icc 0 T₀ := ⟨hst.1, hst.2.trans ht⟩
    obtain ⟨hf0, hfi, -, -, -⟩ := hfl.mass hfin hsT
    have hint := integrable_mul_inv_sq hf0 hfi (R := C₀ * P ^ 3)
      (fun y => (hρ s hst y).1) (φ s s₁ z).1
    have hsplit := norm_selfField_le_split hω f s hf0 hfi p r (φ s s₁ z).1 (φ s s₁ z).2 hint
    have h1 := setIntegral_pfSet₁_le (F := A) hA0.le hp (g := f s) hf0
      (fun ζ => (htail s hst ζ).trans (by
        calc A * Real.exp (-(c * max 0 (‖ζ.2‖ - P))) ≤ A * 1 := by
              gcongr
              rw [Real.exp_le_one_iff]
              have := hc.le
              have : 0 ≤ c * max 0 (‖ζ.2‖ - P) := mul_nonneg this (le_max_left _ _)
              linarith
          _ = A := mul_one A)) hfi (hfl.integral_eq_one hfin hsT).le (φ s s₁ z).1 (φ s s₁ z).2
    have h2 := hC₂ A P p r (f s) hA0.le hP hp hpP hr hf0 (htail s hst) (φ s s₁ z).1 (φ s s₁ z).2
    have : C₂' * A * r * (1 + Real.log (2 * P / p)) =
        C₂' * A * r * (1 + Real.log (2 * P / p)) := rfl
    linarith
  have hEint : IntervalIntegrable (fun s => ‖selfField ω f s (φ s s₁ z).1‖) volume (s₁ - Δ) s₁ := by
    have hcont : Continuous (fun s => ‖G s (φ s s₁ z).1‖) := by
      have h1 : Continuous (fun s : ℝ => (φ s s₁ z)) :=
        hfl.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, s₁, z))
      exact (hfl.field_continuous.comp
        (by fun_prop : Continuous fun s : ℝ => (s, (φ s s₁ z).1))).norm
    refine (hcont.continuousOn (s := Set.uIcc (s₁ - Δ) s₁)).congr (fun s hs => ?_)
      |>.intervalIntegrable
    rw [Set.uIcc_of_le hle] at hs
    rw [hfl.field_eq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  refine hvel.trans ?_
  have hlog : 0 ≤ Real.log (2 * P / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  set c₀ : ℝ := (1 + 110 * A) * p ^ 2 + C₂' * A * r * (1 + Real.log (2 * P / p)) with hc₀def
  have hc₀ : 0 ≤ c₀ := by positivity
  have hKE0 : kineticEnergy f s₁ ≤ K := hK s₁ ⟨by linarith [hs₁.1], hs₁.2⟩
  have hKnn : 0 ≤ K := by
    refine le_trans ?_ hKE0
    unfold kineticEnergy
    exact integral_nonneg fun w => mul_nonneg (sq_nonneg _)
      ((hfl.mass hfin ⟨by linarith [hs₁.1], hs₁.2.trans ht⟩).1 w)
  have hmain : ∀ s ∈ Ioc (s₁ - Δ) s₁, ENNReal.ofReal ‖selfField ω f s (φ s s₁ z).1‖ ≤
      ENNReal.ofReal c₀ + ∫⁻ ζ in pfSet₃ p r (φ s s₁ z).1 (φ s s₁ z).2,
        ENNReal.ofReal (f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ))) := by
    intro s hs
    have hs' : s ∈ Icc (s₁ - Δ) s₁ := ⟨hs.1.le, hs.2⟩
    have hst : s ∈ Icc 0 t := ⟨by linarith [hs.1, hs₁.1], hs.2.trans hs₁.2⟩
    have hsT : s ∈ Icc 0 T₀ := ⟨hst.1, hst.2.trans ht⟩
    have hI0 : 0 ≤ ∫ ζ in pfSet₃ p r (φ s s₁ z).1 (φ s s₁ z).2,
        f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ)) :=
      setIntegral_nonneg (measurableSet_pfSet₃ _ _ _ _) fun ζ _ =>
        mul_nonneg ((hfl.mass hfin hsT).1 ζ) (Real.rpow_nonneg (norm_nonneg _) _)
    refine (ENNReal.ofReal_le_ofReal (hpt s hs')).trans ?_
    rw [ENNReal.ofReal_add hc₀ hI0]
    gcongr
    exact ofReal_setIntegral_le_lintegral fun ζ =>
      mul_nonneg ((hfl.mass hfin hsT).1 ζ) (Real.rpow_nonneg (norm_nonneg _) _)
  have hl : ∫⁻ s in Ioc (s₁ - Δ) s₁, ENNReal.ofReal ‖selfField ω f s (φ s s₁ z).1‖ ≤
      ENNReal.ofReal (c₀ * Δ + 12 * K / r) := by
    calc ∫⁻ s in Ioc (s₁ - Δ) s₁, ENNReal.ofReal ‖selfField ω f s (φ s s₁ z).1‖
        ≤ ∫⁻ s in Ioc (s₁ - Δ) s₁, (ENNReal.ofReal c₀ + ∫⁻ ζ in pfSet₃ p r (φ s s₁ z).1
            (φ s s₁ z).2, ENNReal.ofReal (f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ)))) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hmain)
      _ = ENNReal.ofReal c₀ * ENNReal.ofReal Δ + ∫⁻ s in Ioc (s₁ - Δ) s₁, ∫⁻ ζ in
            pfSet₃ p r (φ s s₁ z).1 (φ s s₁ z).2,
            ENNReal.ofReal (f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ))) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc,
            show s₁ - (s₁ - Δ) = Δ by ring]
      _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal Δ + ENNReal.ofReal (12 * K / r) := by
          gcongr
          refine (hfl.lintegral_pfSet₃_le hfin ht hEb hp hr hΔ hΔE hs₁ z).trans ?_
          exact ENNReal.ofReal_le_ofReal (by gcongr)
      _ = _ := by
          rw [← ENNReal.ofReal_mul hc₀, ← ENNReal.ofReal_add (mul_nonneg hc₀ hΔ) (by positivity)]
  have hmeasE : AEStronglyMeasurable (fun s => ‖selfField ω f s (φ s s₁ z).1‖)
      (volume.restrict (Ioc (s₁ - Δ) s₁)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hEint).aestronglyMeasurable
  rw [intervalIntegral.integral_of_le hle,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun s => norm_nonneg _) hmeasE]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hl).trans (le_of_eq ?_)
  rw [hc₀def]; ring

end CoulombCutoff
