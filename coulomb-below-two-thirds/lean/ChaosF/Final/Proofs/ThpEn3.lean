module

public import ChaosF.Final.Proofs.ThpEn2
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
/-- Energy conservation on `[0, T₀]` (M, assembly): `½ KE + ω U` is constant. Hint: FTC
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`) for `hasDerivAt_kinetic` and
`hasDerivAt_mollifiedEnergy` on `[0, t]`; the sum of the increments is
`∫₀ᵗ ∫ f_in ⟨V, G(s,X) - ω M_ε(s,X)⟩`, which tends to `0` by dominated convergence
(`field_eq`, `tendsto_mollifiedField`, `norm_mollifiedField_le`); then
`tendsto_mollifiedEnergy`, `KE(t) = ∫ |V(t;0,z)|² f_in` (`lintegral_comp`). -/
theorem IsVPFlowOn.energy_identity (hω : ω = 1 ∨ ω = -1) (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    kineticEnergy f t / 2 + ω * coulombEnergy f t =
      kineticEnergy f 0 / 2 + ω * coulombEnergy f 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 T₀ := ⟨le_rfl, hfl.nonneg_T⟩
  obtain ⟨C, hC0, hG, hV⟩ := hfl.exists_velocity_bound
  obtain ⟨CM, hCM⟩ := hfl.norm_mollifiedField_le hfin
  have hω1 : |ω| = 1 := by rcases hω with h | h <;> simp [h]
  have hf0 : ∀ z, 0 ≤ fin z := fun z => (hfin.pos z).le
  have hfinm : Measurable fin := hfin.contDiff.continuous.measurable
  have hnorm := hfin.integrable_norm_mul
  set K : ℝ → ℝ := fun r => ∫ z, ‖(φ r 0 z).2‖ ^ 2 * fin z with hK
  -- kinetic energy in Lagrangian form
  have hKE : ∀ r ∈ Icc 0 T₀, kineticEnergy f r = K r := by
    intro r hr
    calc kineticEnergy f r = ∫ ζ, f r ζ • ‖ζ.2‖ ^ 2 := by
          unfold kineticEnergy; congr 1; funext ζ; rw [smul_eq_mul, mul_comm]
      _ = ∫ z, fin z • ‖(φ r 0 z).2‖ ^ 2 := hfl.integral_comp_flow hr _
      _ = K r := by simp only [hK]; congr 1; funext z; rw [smul_eq_mul, mul_comm]
  set h : ℝ → ℝ → ℝ := fun ε r => K r / 2 + ω * mollifiedEnergy fin φ ε r with hh
  set D : ℝ → ℝ → ℝ := fun ε r =>
    (∫ z, 2 * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) * fin z) / 2 +
      ω * (-∫ z, fin z * inner ℝ (φ r 0 z).2 (mollifiedField fin φ ε r (φ r 0 z).1)) with hD
  have hderiv : ∀ ε > 0, ∀ r, HasDerivAt (h ε) (D ε r) r := fun ε hε r =>
    ((hfl.hasDerivAt_kinetic hfin r).div_const 2).add
      ((hfl.hasDerivAt_mollifiedEnergy hfin hε r).const_mul ω)
  have hDm : ∀ ε > 0, Measurable (D ε) := by
    intro ε hε
    have : D ε = _root_.deriv (h ε) := funext fun r => (hderiv ε hε r).deriv.symm
    rw [this]
    exact measurable_deriv _
  -- the uniform bound
  set L : ℝ := ∫ z, (‖z.2‖ + C * T₀) * fin z with hL
  have hLi : Integrable (fun z : Phase => (‖z.2‖ + C * T₀) * fin z) := by
    have : (fun z : Phase => (‖z.2‖ + C * T₀) * fin z) =
        fun z => ‖z.2‖ * fin z + (C * T₀) * fin z := by funext z; ring
    rw [this]; exact hnorm.add (hfin.integrable.const_mul _)
  have hVr : ∀ r ∈ Icc 0 T₀, ∀ z, ‖(φ r 0 z).2‖ ≤ ‖z.2‖ + C * T₀ := by
    intro r hr z
    have := hV r z
    rw [abs_of_nonneg hr.1] at this
    nlinarith [hr.2]
  have hD_le : ∀ ε > 0, ∀ r ∈ Icc 0 T₀, ‖D ε r‖ ≤ C * L + CM * L := by
    intro ε hε r hr
    have h1 : ‖(∫ z, 2 * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) * fin z) / 2‖ ≤ C * L := by
      have hb : ‖∫ z, 2 * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) * fin z‖ ≤
          ∫ z, (2 * C) * ((‖z.2‖ + C * T₀) * fin z) := by
        refine norm_integral_le_of_norm_le (hLi.const_mul (2 * C))
          (Eventually.of_forall fun z => ?_)
        have hI := abs_real_inner_le_norm (φ r 0 z).2 (G r (φ r 0 z).1)
        have hI' : |inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1)| ≤ (‖z.2‖ + C * T₀) * C :=
          hI.trans (mul_le_mul (hVr r hr z) (hG _ _) (norm_nonneg _) (by
            have := norm_nonneg z.2; have := hr.1; nlinarith [hfl.nonneg_T]))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonneg (hf0 z)]
        nlinarith [mul_le_mul_of_nonneg_right hI' (hf0 z)]
      rw [integral_const_mul, ← hL] at hb
      rw [norm_div, Real.norm_two]
      linarith
    have h2 : ‖ω * (-∫ z, fin z * inner ℝ (φ r 0 z).2
        (mollifiedField fin φ ε r (φ r 0 z).1))‖ ≤ CM * L := by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, hω1, one_mul, hL, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hLi.const_mul CM) (Eventually.of_forall fun z => ?_)
      have hI := abs_real_inner_le_norm (φ r 0 z).2 (mollifiedField fin φ ε r (φ r 0 z).1)
      have hI' : |inner ℝ (φ r 0 z).2 (mollifiedField fin φ ε r (φ r 0 z).1)| ≤
          (‖z.2‖ + C * T₀) * CM :=
        hI.trans (mul_le_mul (hVr r hr z) (hCM ε hε r hr _) (norm_nonneg _) (by
          have := norm_nonneg z.2; have := hr.1; nlinarith [hfl.nonneg_T]))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 z)]
      nlinarith [mul_le_mul_of_nonneg_right hI' (hf0 z)]
    calc ‖D ε r‖ ≤ _ := norm_add_le _ _
      _ ≤ C * L + CM * L := add_le_add h1 h2
  -- pointwise convergence of the derivative to `0`
  have hMm : ∀ ε r, Measurable (mollifiedField fin φ ε r) := by
    intro ε r
    have hφm : Measurable (φ r 0) := (hfl.continuous_flow r 0).measurable
    have : StronglyMeasurable (fun p : Pos × Phase =>
        (fin p.2 * (‖p.1 - (φ r 0 p.2).1‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) • (p.1 - (φ r 0 p.2).1)) :=
      (by fun_prop : Measurable (fun p : Pos × Phase =>
        (fin p.2 * (‖p.1 - (φ r 0 p.2).1‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) •
          (p.1 - (φ r 0 p.2).1))).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hD_lim : ∀ r ∈ Icc 0 T₀, Tendsto (fun ε => D ε r) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    have hφm : Measurable (φ r 0) := (hfl.continuous_flow r 0).measurable
    have hVm : Measurable (fun z => (φ r 0 z).2) := measurable_snd.comp hφm
    have hXm : Measurable (fun z => (φ r 0 z).1) := measurable_fst.comp hφm
    have hlimB : Tendsto (fun ε => ∫ z, fin z * inner ℝ (φ r 0 z).2
        (ω • mollifiedField fin φ ε r (φ r 0 z).1)) (𝓝[>] 0)
        (𝓝 (∫ z, fin z * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z => CM * ((‖z.2‖ + C * T₀) * fin z)) (Eventually.of_forall fun ε => ?_) ?_
        (hLi.const_mul CM) (Eventually.of_forall fun z => ?_)
      · exact (hfinm.mul (hVm.inner (((hMm ε r).comp hXm).const_smul ω))).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine Eventually.of_forall fun z => ?_
        have hI := abs_real_inner_le_norm (φ r 0 z).2 (ω • mollifiedField fin φ ε r (φ r 0 z).1)
        rw [norm_smul, Real.norm_eq_abs, hω1, one_mul] at hI
        have hI' : |inner ℝ (φ r 0 z).2 (ω • mollifiedField fin φ ε r (φ r 0 z).1)| ≤
            (‖z.2‖ + C * T₀) * CM :=
          hI.trans (mul_le_mul (hVr r hr z) (hCM ε hε r hr _) (norm_nonneg _) (by
            have := norm_nonneg z.2; have := hr.1; nlinarith [hfl.nonneg_T]))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 z)]
        nlinarith [mul_le_mul_of_nonneg_right hI' (hf0 z)]
      · rw [hfl.field_eq r hr]
        exact (tendsto_const_nhds.inner (hfl.tendsto_mollifiedField hω hfin hr _)).const_mul _
    have hA : (∫ z, 2 * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) * fin z) / 2 =
        ∫ z, fin z * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) := by
      rw [← integral_div]; congr 1; funext z; ring
    have hB : ∀ ε, ω * (-∫ z, fin z * inner ℝ (φ r 0 z).2
        (mollifiedField fin φ ε r (φ r 0 z).1)) = -∫ z, fin z * inner ℝ (φ r 0 z).2
        (ω • mollifiedField fin φ ε r (φ r 0 z).1) := by
      intro ε
      rw [mul_neg, ← integral_const_mul]
      congr 2
      funext z
      rw [real_inner_smul_right]
      ring
    have hDr : (fun ε => D ε r) = fun ε => (∫ z, fin z * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1)) -
        ∫ z, fin z * inner ℝ (φ r 0 z).2 (ω • mollifiedField fin φ ε r (φ r 0 z).1) := by
      funext ε
      simp only [hD]
      rw [hA, hB]
      ring
    rw [hDr]
    have := (tendsto_const_nhds (x := ∫ z, fin z * inner ℝ (φ r 0 z).2
      (G r (φ r 0 z).1))).sub hlimB
    rwa [sub_self] at this
  have hIoc : ∀ r ∈ Set.uIoc (0:ℝ) t, r ∈ Icc 0 T₀ := by
    intro r hr
    rw [uIoc_of_le ht.1] at hr
    exact ⟨hr.1.le, hr.2.trans ht.2⟩
  -- fundamental theorem of calculus
  have hftc : ∀ ε > 0, ∫ r in (0:ℝ)..t, D ε r = h ε t - h ε 0 := by
    intro ε hε
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv ε hε r) ?_
    refine (intervalIntegrable_const (c := C * L + CM * L)).mono_fun'
      (hDm ε hε).aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall fun r hr => hD_le ε hε r (hIoc r hr)
  have hlim0 : Tendsto (fun ε => ∫ r in (0:ℝ)..t, D ε r) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := t) (f := fun _ => (0:ℝ)) (F := D) (l := 𝓝[>] (0:ℝ))
      (fun _ => C * L + CM * L) ?_ ?_ intervalIntegrable_const
      (Eventually.of_forall fun r hr => hD_lim r (hIoc r hr))
    · simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hDm ε hε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun r hr => hD_le ε hε r (hIoc r hr)
  -- passing to the limit
  have hlim1 : Tendsto (fun ε => h ε t - h ε 0) (𝓝[>] 0)
      (𝓝 ((K t / 2 + ω * coulombEnergy f t) - (K 0 / 2 + ω * coulombEnergy f 0))) :=
    (((hfl.tendsto_mollifiedEnergy hfin ht).const_mul ω).const_add (K t / 2)).sub
      (((hfl.tendsto_mollifiedEnergy hfin h0).const_mul ω).const_add (K 0 / 2))
  have hlim2 : Tendsto (fun ε => h ε t - h ε 0) (𝓝[>] 0) (𝓝 0) := by
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hftc ε hε
  have := tendsto_nhds_unique hlim1 hlim2
  rw [hKE t ht, hKE 0 h0]
  linarith

end Energy

/-- The Coulomb self-energy is nonnegative. -/
theorem coulombEnergy_nonneg (f : ℝ → Phase → ℝ) (t : ℝ) (h : ∀ z, 0 ≤ f t z) :
    0 ≤ coulombEnergy f t := by
  have hρ : ∀ x, 0 ≤ spatialDensity f t x := fun x => integral_nonneg fun v => h _
  unfold coulombEnergy
  refine mul_nonneg (by norm_num) (integral_nonneg fun x => integral_nonneg fun y => ?_)
  exact mul_nonneg (mul_nonneg (hρ x) (hρ y)) (inv_nonneg.2 (norm_nonneg _))

/-- `vol(B_S) = S³ vol(B_1)` in `ℝ³`. -/
theorem measureReal_ball_eq_pow_mul (S : ℝ) (hS : 0 < S) :
    (volume : Measure Pos).real (ball (0 : Pos) S) =
      S ^ 3 * (volume : Measure Pos).real (ball (0 : Pos) 1) := by
  rw [measureReal_def, Measure.addHaar_ball _ _ hS.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  rfl

/-- Self-energy versus kinetic energy (M): `U ≤ C(F) √(1 + KE)` for `0 ≤ f_t ≤ F`, mass `1`.
Hint: `ρ ≤ (vol(B_1) + 1) F^{2/5} k^{3/5}` pointwise (`k(x) = ∫|v|² f_t(x,v) dv`, split at
`|v| = (k/F)^{1/5}`); `U ≤ ½ sup_x ∫ ρ(y)|x-y|^{-1}`, split at `|x-y| = R`, outside `≤ R⁻¹`,
inside Young `k^{3/5} a ≤ (3/5) μ k + (2/5) μ^{-3/2} a^{5/2}` (`Real.young_inequality_of_nonneg`)
with `∫_{B_R} |y|^{-5/2} = 8π R^{1/2}` (`integral_rpow_norm_ball`); `μ = R = (1 + KE)^{-1/2}`. -/
theorem coulombEnergy_le_sqrt {F : ℝ} (hF : 0 ≤ F) :
    ∃ C : ℝ, ∀ (f : ℝ → Phase → ℝ) (t : ℝ), (∀ z, 0 ≤ f t z) → (∀ z, f t z ≤ F) →
      Integrable (f t) → ∫ z, f t z = 1 → Integrable (fun z : Phase => ‖z.2‖ ^ 2 * f t z) →
      coulombEnergy f t ≤ C * Real.sqrt (1 + kineticEnergy f t) := by
  set V : ℝ := (volume : Measure Pos).real (ball (0 : Pos) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨1 + 4 * Real.pi * F * V, fun f t h0 hFle hi h1 hk => ?_⟩
  set ρ := spatialDensity f t with hρdef
  set k : Pos → ℝ := fun y => ∫ v, ‖v‖ ^ 2 * f t (y, v) with hkdef
  -- (a) density
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => integral_nonneg fun v => h0 _
  have hρi : Integrable ρ :=
    Integrable.integral_prod_left (μ := volume) (ν := volume) (f := fun z : Pos × Pos => f t z) hi
  have hρ1 : ∫ x, ρ x = 1 := by
    have := MeasureTheory.integral_prod (fun z : Pos × Pos => f t z) (μ := volume) (ν := volume) hi
    rw [← h1]; exact this.symm
  -- (b) kinetic density
  have hk0 : ∀ y, 0 ≤ k y := fun y => integral_nonneg fun v => by have := h0 (y, v); positivity
  have hki : Integrable k :=
    Integrable.integral_prod_left (μ := volume) (ν := volume)
      (f := fun z : Pos × Pos => ‖z.2‖ ^ 2 * f t z) hk
  have hkE : ∫ y, k y = kineticEnergy f t := by
    have := MeasureTheory.integral_prod (fun z : Pos × Pos => ‖z.2‖ ^ 2 * f t z)
      (μ := volume) (ν := volume) hk
    exact this.symm
  set KE := kineticEnergy f t with hKE
  have hKE0 : 0 ≤ KE := integral_nonneg fun z => by have := h0 z; positivity
  -- (c) pointwise density bound
  have hc : ∀ᵐ y ∂(volume : Measure Pos), ∀ S > 0, ρ y ≤ F * (S ^ 3 * V) + k y / S ^ 2 := by
    filter_upwards [Integrable.prod_right_ae (μ := volume) (ν := volume)
      (f := fun z : Pos × Pos => f t z) hi, Integrable.prod_right_ae (μ := volume) (ν := volume)
      (f := fun z : Pos × Pos => ‖z.2‖ ^ 2 * f t z) hk] with y hy1 hy2 S hS
    have hind : Integrable (fun v : Pos => F * (ball (0 : Pos) S).indicator 1 v) :=
      ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)).const_mul F
    have hS2 : 0 < S ^ 2 := by positivity
    calc ρ y = ∫ v, f t (y, v) := rfl
      _ ≤ ∫ v, (F * (ball (0 : Pos) S).indicator 1 v + ‖v‖ ^ 2 * f t (y, v) / S ^ 2) := by
        refine integral_mono hy1 (hind.add (hy2.div_const _)) fun v => ?_
        have hfv := h0 (y, v)
        by_cases hv : ‖v‖ < S
        · have hmem : v ∈ ball (0 : Pos) S := by simpa using hv
          simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have := hFle (y, v)
          have : 0 ≤ ‖v‖ ^ 2 * f t (y, v) / S ^ 2 := by positivity
          linarith
        · have hmem : v ∉ ball (0 : Pos) S := by simpa using hv
          simp only [Set.indicator_of_notMem hmem, mul_zero, zero_add]
          rw [le_div_iff₀ hS2]
          have : S ^ 2 ≤ ‖v‖ ^ 2 := by
            have := not_lt.1 hv
            nlinarith
          nlinarith
      _ = F * (S ^ 3 * V) + k y / S ^ 2 := by
        rw [integral_add hind (hy2.div_const _), integral_const_mul, integral_div,
          integral_indicator_one measurableSet_ball, measureReal_ball_eq_pow_mul S hS]
  -- (d) potential bound
  set Q := Real.sqrt (1 + KE) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ, Real.one_le_sqrt]; linarith
  have hQ0 : 0 < Q := by linarith
  have hQsq : Q ^ 2 = 1 + KE := Real.sq_sqrt (by linarith)
  have hd : ∀ x, ∫ y, ρ y * ‖x - y‖⁻¹ ≤ (2 + 8 * Real.pi * F * V) * Q := by
    intro x
    set R : ℝ := Q⁻¹ with hR
    have hR0 : 0 < R := inv_pos.2 hQ0
    obtain ⟨hni, hnint⟩ := integrable_integral_indicator_ball_rpow (s := 5 / 2) (by norm_num) hR0 x
    set D : ℝ := F * V * Q * Real.sqrt Q with hD
    have hD0 : 0 ≤ D := by positivity
    have hgi : Integrable (fun y => ρ y * Q +
        (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D + k y / Q) :=
      ((hρi.mul_const _).add (hni.mul_const _)).add (hki.div_const _)
    have hsqQ : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0.le
    have hsqQ0 : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ0
    calc (∫ y, ρ y * ‖x - y‖⁻¹)
      _ ≤ ∫ y, (ρ y * Q + (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D +
          k y / Q) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (hρ0 y) (inv_nonneg.2 (norm_nonneg _))) hgi ?_
        filter_upwards [hc] with y hy
        have hind0 : 0 ≤ (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y :=
          Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) y
        have t1 : 0 ≤ ρ y * Q := mul_nonneg (hρ0 y) hQ0.le
        have t2 : 0 ≤ (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D :=
          mul_nonneg hind0 hD0
        have t3 : 0 ≤ k y / Q := div_nonneg (hk0 y) hQ0.le
        by_cases hxy : x = y
        · subst hxy; simp only [sub_self, norm_zero, inv_zero, mul_zero]; linarith
        set a := ‖x - y‖ with ha
        have ha0 : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        by_cases hfar : R ≤ a
        · have : a⁻¹ ≤ Q := by
            rw [inv_le_comm₀ ha0 hQ0]; exact hfar
          have := mul_le_mul_of_nonneg_left this (hρ0 y)
          linarith
        · have hmem : y ∈ ball x R := by
            rw [mem_ball, dist_comm, dist_eq_norm]; exact lt_of_not_ge hfar
          rw [Set.indicator_of_mem hmem]
          set S := Real.sqrt (Q / a) with hS
          have hS0 : 0 < S := Real.sqrt_pos.2 (div_pos hQ0 ha0)
          have hS2 : S ^ 2 = Q / a := Real.sq_sqrt (div_pos hQ0 ha0).le
          have hρy := hy S hS0
          have hS3 : S ^ 3 = S * (Q / a) := by rw [pow_succ, hS2]; ring
          rw [hS3, hS2] at hρy
          have hSa : S * Real.sqrt a = Real.sqrt Q := by
            rw [hS, ← Real.sqrt_mul (div_pos hQ0 ha0).le, div_mul_cancel₀ _ ha0.ne']
          have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
          have hrp : a ^ (-(5 / 2 : ℝ)) = (a ^ 2 * Real.sqrt a)⁻¹ := by
            rw [Real.rpow_neg ha0.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
              Real.rpow_add ha0, Real.sqrt_eq_rpow, Real.rpow_two]
          rw [hrp]
          -- ρ y / a ≤ F V S Q / a² + k / Q
          have key : ρ y * a⁻¹ ≤ F * V * S * Q / a ^ 2 + k y / Q := by
            have e1 : ρ y * a⁻¹ ≤ (F * (S * (Q / a) * V) + k y / (Q / a)) * a⁻¹ :=
              mul_le_mul_of_nonneg_right hρy (inv_nonneg.2 ha0.le)
            have e2 : (F * (S * (Q / a) * V) + k y / (Q / a)) * a⁻¹ =
                F * V * S * Q / a ^ 2 + k y / Q := by
              field_simp
            linarith
          have e3 : F * V * S * Q / a ^ 2 = (a ^ 2 * Real.sqrt a)⁻¹ * D := by
            rw [hD, ← hSa]; field_simp
          linarith
      _ = Q * 1 + 4 * Real.pi * R ^ (3 - 5 / 2 : ℝ) / (3 - 5 / 2) * D + KE / Q := by
        rw [integral_add (f := fun y => ρ y * Q +
            (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D)
          (g := fun y => k y / Q) ((hρi.mul_const _).add (hni.mul_const _)) (hki.div_const _),
          integral_add (f := fun y => ρ y * Q)
            (g := fun y => (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D)
            (hρi.mul_const _) (hni.mul_const _), integral_mul_const,
          integral_mul_const, integral_div, hρ1, hnint, hkE]
        ring
      _ ≤ (2 + 8 * Real.pi * F * V) * Q := by
        have e4 : R ^ (3 - 5 / 2 : ℝ) * Real.sqrt Q = 1 := by
          rw [show (3 - 5 / 2 : ℝ) = 1 / 2 by norm_num, hR, Real.inv_rpow hQ0.le,
            ← Real.sqrt_eq_rpow, inv_mul_cancel₀ hsqQ0.ne']
        have e5 : 4 * Real.pi * R ^ (3 - 5 / 2 : ℝ) / (3 - 5 / 2) * D =
            8 * Real.pi * F * V * Q := by
          rw [hD]
          have : R ^ (3 - 5 / 2 : ℝ) * Real.sqrt Q = 1 := e4
          linear_combination (8 * Real.pi * F * V * Q) * this
        have e6 : KE / Q ≤ Q := by
          rw [div_le_iff₀ hQ0]; nlinarith
        rw [e5]; nlinarith
  -- (e) assembly
  have hB : 0 ≤ (2 + 8 * Real.pi * F * V) * Q := by positivity
  unfold coulombEnergy
  rw [← hρdef]
  have hin : ∀ x, ∫ y, ρ x * ρ y * ‖x - y‖⁻¹ = ρ x * ∫ y, ρ y * ‖x - y‖⁻¹ := by
    intro x; rw [← integral_const_mul]; simp_rw [mul_assoc]
  simp_rw [hin]
  have : ∫ x, ρ x * ∫ y, ρ y * ‖x - y‖⁻¹ ≤ ∫ x, ρ x * ((2 + 8 * Real.pi * F * V) * Q) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (hρi.mul_const _)
      (Eventually.of_forall fun x => ?_)
    · exact mul_nonneg (hρ0 x)
        (integral_nonneg fun y => mul_nonneg (hρ0 y) (inv_nonneg.2 (norm_nonneg _)))
    · exact mul_le_mul_of_nonneg_left (hd x) (hρ0 x)
  rw [integral_mul_const, hρ1, one_mul] at this
  nlinarith


end CoulombCutoff.Thp
