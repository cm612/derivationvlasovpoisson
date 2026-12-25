module

public import RieszChaos.ProofsB.ECPkernelDeriv
public import RieszChaos.ProofsB.ExactCoulombIdentityTrace
public import RieszChaos.ProofsB.ExactCoulombIdentityDiagonal
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import RieszChaos.ProofsB.E4Free.E4FreeTransportKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Slopes commute with the integral against a finite measure when the
integrands are integrable. -/
lemma slope_integral_eq_integral_slope {μ : Measure Phase} [IsFiniteMeasure μ]
    {K : ℝ → Phase → ℝ} {s r : ℝ}
    (hK : Integrable (K r) μ) (hKs : Integrable (K s) μ) :
    slope (fun u => ∫ z, K u z ∂μ) s r =
      ∫ z, slope (fun u => K u z) s r ∂μ := by
  unfold slope
  rw [smul_eq_mul]
  change (r - s)⁻¹ * (∫ z, K r z ∂μ - ∫ z, K s z ∂μ) =
    ∫ z, (r - s)⁻¹ * (K r z - K s z) ∂μ
  rw [← integral_sub hK hKs, ← integral_const_mul]

/-- Differentiation under the integral along a convex time interval, with a
uniform derivative bound in the phase variable. -/
lemma hasDerivWithinAt_integral_slope
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set ℝ} (hS : Convex ℝ S)
    {K : ℝ → Phase → Phase → ℝ} {K' : ℝ → Phase → Phase → ℝ}
    {C : ℝ} {s : ℝ} (hs : s ∈ S)
    (hderiv : ∀ r ∈ S, ∀ z z', HasDerivWithinAt (fun u => K u z z') (K' r z z') S r)
    (hbound : ∀ r ∈ S, ∀ z z', |K' r z z'| ≤ C)
    (hKmeas : ∀ r ∈ S, ∀ z, Measurable (fun z' => K r z z'))
    {z : Phase} {φ : Phase → ℝ} (hφ : Integrable (fun z' => |φ z'|) μ)
    (hφm : AEStronglyMeasurable φ μ)
    (hKint : ∀ r ∈ S, Integrable (fun z' => K r z z' * φ z') μ) :
    HasDerivWithinAt (fun r => ∫ z', K r z z' * φ z' ∂μ)
      (∫ z', K' s z z' * φ z' ∂μ) S s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ r ∈ S \ {s},
      slope (fun u => ∫ z', K u z z' * φ z' ∂μ) s r =
        ∫ z', slope (fun u => K u z z') s r * φ z' ∂μ := by
    intro r hr
    have hKr : Integrable (fun z' => K r z z' * φ z') μ := hKint r hr.1
    have hKs : Integrable (fun z' => K s z z' * φ z') μ := hKint s hs
    rw [slope_integral_eq_integral_slope hKr hKs]
    apply integral_congr_ae
    filter_upwards with z'
    unfold slope
    rw [smul_eq_mul, smul_eq_mul]
    change (r - s)⁻¹ * (K r z z' * φ z' - K s z z' * φ z') =
      (r - s)⁻¹ * (K r z z' - K s z z') * φ z'
    ring
  have hlim : Tendsto (fun r => ∫ z', slope (fun u => K u z z') s r * φ z' ∂μ)
      (𝓝[S \ {s}] s) (𝓝 (∫ z', K' s z z' * φ z' ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z' => C * |φ z'|) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hrs : r ≠ s := hr.2
      have hm1 : AEStronglyMeasurable (fun z' => K r z z') μ :=
        (hKmeas r hr.1 z).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun z' => K s z z') μ :=
        (hKmeas s hs z).aestronglyMeasurable
      have hms : AEStronglyMeasurable (fun z' => slope (fun u => K u z z') s r) μ := by
        unfold slope
        exact (hm1.sub hm2).const_smul ((r - s)⁻¹)
      exact hms.mul hφm
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards with z'
      have hrS : r ∈ S := hr.1
      have hrs : r ≠ s := hr.2
      have hlip := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => K u z z') (f' := fun u => K' u z z')
        (fun u hu => hderiv u hu z z')
        (fun u hu => by rw [Real.norm_eq_abs]; exact hbound u hu z z')
        hs hrS
      have hnorm : ‖slope (fun u => K u z z') s r‖ ≤ C := by
        unfold slope
        rw [norm_smul, Real.norm_eq_abs, abs_inv, Real.norm_eq_abs]
        change |r - s|⁻¹ * ‖K r z z' - K s z z'‖ ≤ C
        have hsub : ‖K r z z' - K s z z'‖ ≤ C * |r - s| := by
          simpa [Real.norm_eq_abs] using hlip
        have hpos : 0 < |r - s| := abs_pos.mpr (sub_ne_zero.mpr hrs)
        have hinv : 0 ≤ |r - s|⁻¹ := inv_nonneg.mpr hpos.le
        calc |r - s|⁻¹ * ‖K r z z' - K s z z'‖ ≤ |r - s|⁻¹ * (C * |r - s|) :=
              mul_le_mul_of_nonneg_left hsub hinv
          _ = C := by field_simp [hpos.ne']
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)
    · exact hφ.const_mul C
    · filter_upwards with z'
      have h := (hasDerivWithinAt_iff_tendsto_slope.mp (hderiv s hs z z'))
      simpa [mul_comm] using h.mul_const (φ z')
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hslope_eq r hr).symm

end RieszChaos.ProofsB.E4Inc

namespace RieszChaos.ProofsB.E4Inc

/-- A sequence of soft times different from `s` and converging to `s`. -/
lemma exists_seq_softTimeInterval_ne {T0 : ℝ} (hT0 : 0 < T0) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ softTimeInterval T0) ∧ (∀ n, r n ≠ s) ∧
      Tendsto r atTop (𝓝 s) := by
  have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  by_cases h : s < T0
  · let ε : ℝ := (T0 - s) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let r : ℕ → ℝ := fun n => s + min ε (1 / ((n : ℝ) + 1))
    have hmin0 : Tendsto (fun n : ℕ => min ε (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase ?_ ?_
      · intro n; exact le_min hε.le (by positivity)
      · intro n; exact min_le_right _ _
    refine ⟨r, ?_, ?_, ?_⟩
    · intro n
      have hpos : 0 < min ε (1 / ((n : ℝ) + 1)) := lt_min hε (by positivity)
      have hle : min ε (1 / ((n : ℝ) + 1)) ≤ ε := min_le_left _ _
      have hle' : min ε (1 / ((n : ℝ) + 1)) ≤ (T0 - s) / 2 := by
        simpa [ε] using hle
      exact ⟨by linarith [hs.1], by dsimp [r]; linarith⟩
    · intro n
      have hpos : 0 < min ε (1 / ((n : ℝ) + 1)) := lt_min hε (by positivity)
      dsimp [r]; linarith
    · simpa [r] using (tendsto_const_nhds.add hmin0 : Tendsto (fun n : ℕ => s + min ε (1 / ((n : ℝ) + 1))) atTop (𝓝 (s + 0)))
  · have hsT : s = T0 := le_antisymm hs.2 (not_lt.mp h)
    let ε : ℝ := s / 2
    have hε : 0 < ε := by rw [hsT] at *; dsimp [ε]; linarith
    let r : ℕ → ℝ := fun n => s - min ε (1 / ((n : ℝ) + 1))
    have hmin0 : Tendsto (fun n : ℕ => min ε (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbase ?_ ?_
      · intro n; exact le_min hε.le (by positivity)
      · intro n; exact min_le_right _ _
    refine ⟨r, ?_, ?_, ?_⟩
    · intro n
      have hpos : 0 < min ε (1 / ((n : ℝ) + 1)) := lt_min hε (by positivity)
      have hle : min ε (1 / ((n : ℝ) + 1)) ≤ ε := min_le_left _ _
      have hle' : min ε (1 / ((n : ℝ) + 1)) ≤ s / 2 := by
        simpa [ε] using hle
      refine ⟨by dsimp [r]; linarith, by linarith [hs.1, hs.2]⟩
    · intro n
      have hpos : 0 < min ε (1 / ((n : ℝ) + 1)) := lt_min hε (by positivity)
      dsimp [r]; linarith
    · simpa [r] using (tendsto_const_nhds.sub hmin0 : Tendsto (fun n : ℕ => s - min ε (1 / ((n : ℝ) + 1))) atTop (𝓝 (s - 0)))

end RieszChaos.ProofsB.E4Inc

namespace RieszChaos.ProofsB.E4Inc

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Pointwise a.e. formula for the slope of an `Lp`-valued curve. -/
lemma ae_coeFn_slope_Lp_apply {μ : Measure Phase}
    (T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) (φ : Lp ℝ 2 μ) (s r : ℝ) :
    ∀ᵐ z ∂μ, (((slope T s r) φ : Lp ℝ 2 μ) : Phase → ℝ) z =
      (r - s)⁻¹ *
        (((T r φ : Lp ℝ 2 μ) : Phase → ℝ) z -
          ((T s φ : Lp ℝ 2 μ) : Phase → ℝ) z) := by
  have hsl : (slope T s r) φ = (r - s)⁻¹ • ((T r) φ - (T s) φ) := by
    unfold slope
    rfl
  rw [hsl]
  filter_upwards [Lp.coeFn_smul ((r - s)⁻¹) ((T r) φ - (T s) φ),
    Lp.coeFn_sub ((T r) φ) ((T s) φ)] with z hsm hsub
  rw [hsm]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsub]
  simp [Pi.sub_apply]

/-- The kernel `ecPkernelDeriv D hN t s` represents the operator-norm
initial-time derivative of `P_R (D.ops.Ud N) s t`. -/
theorem ecPkernelDeriv_represents
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    RepresentsIntegralOperator (ecPkernelDeriv D hN t s)
      (-(ContinuousLinearMap.adjoint (D.ops.Td N s) *
            (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) +
          (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) *
            D.ops.Td N s)) := by
  let μ0 := vlasovMeasure f 0
  let S : Set ℝ := softTimeInterval T0
  let dP : (Lp ℝ 2 μ0 →L[ℝ] Lp ℝ 2 μ0) :=
    -(ContinuousLinearMap.adjoint (D.ops.Td N s) *
        (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) +
      (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) *
        D.ops.Td N s)
  have hTderiv : HasDerivWithinAt (fun r : ℝ => P_R (D.ops.Ud N) r t) dP S s := by
    simpa [dP, S, μ0] using ec_P_hasDerivWithinAt D (N := N) (by omega : 0 < N) hs ht
  have hSconv : Convex ℝ S := convex_Icc 0 T0
  obtain ⟨C, hC0, hCbound⟩ := ecPkernelDeriv_bound D hN ht
  obtain ⟨r, hrS, hrne, hrtend⟩ := exists_seq_softTimeInterval_ne D.base.hT0 hs
  have hrmem : Tendsto r atTop (𝓝[S \ {s}] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hrtend, Filter.Eventually.of_forall fun n => ?_⟩
    refine ⟨by simpa [S] using hrS n, ?_⟩
    simp [hrne n]
  intro φ
  -- derivative of the integrated kernel for every phase point `z`
  let G : Phase → ℝ := fun z =>
    ∫ z', ecPkernelDeriv D hN t s z z' * (φ : Phase → ℝ) z' ∂μ0
  have hφint : Integrable (fun z' => |(φ : Phase → ℝ) z'|) μ0 :=
    ((Lp.memLp φ).integrable one_le_two).abs
  have hφm : AEStronglyMeasurable (φ : Phase → ℝ) μ0 := Lp.aestronglyMeasurable φ
  have hKmeas : ∀ u ∈ S, ∀ z, Measurable (fun z' => D.ops.Pkernel N u t z z') := by
    intro u hu z
    have hcont : Continuous (fun p : Phase × Phase => D.ops.Pkernel N u t p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N u hu t ht).continuous
    simpa [Function.comp_def] using hcont.measurable.comp
      (measurable_const.prodMk (measurable_id : Measurable fun z' : Phase => z'))
  have hKint : ∀ u ∈ S, ∀ z, Integrable
      (fun z' => D.ops.Pkernel N u t z z' * (φ : Phase → ℝ) z') μ0 := by
    intro u hu z
    obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
    have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
    have hkm : Measurable (Function.uncurry (D.ops.Pkernel N u t)) :=
      (D.ops.Pkernel_phase_contDiff N u hu t ht).continuous.measurable
    have hkb : ∀ z z', ‖D.ops.Pkernel N u t z z'‖ ≤ CP / softCutoffScale σ N := by
      intro z z'
      rw [Real.norm_eq_abs]
      have h := hCP N hN u hu t ht z z'
      simpa [div_eq_mul_inv] using h
    exact RieszChaos.Proofs.hk_integrable_mul hkm hkb z φ
  have hint_deriv : ∀ z : Phase,
      HasDerivWithinAt (fun u => ∫ z', D.ops.Pkernel N u t z z' * (φ : Phase → ℝ) z' ∂μ0)
        (G z) S s := by
    intro z
    exact hasDerivWithinAt_integral_slope (μ := μ0) hSconv hs
      (fun u hu z z' => ecPkernel_hasDerivWithinAt D hN hu ht z z')
      (fun u hu z z' => hCbound u hu z z')
      hKmeas hφint hφm (fun u hu => hKint u hu z)
  -- L²-convergence of the slope of `P_R`
  let Tfun : ℝ → (Lp ℝ 2 μ0 →L[ℝ] Lp ℝ 2 μ0) :=
    fun u => P_R (D.ops.Ud N) u t
  let A : (Lp ℝ 2 μ0 →L[ℝ] Lp ℝ 2 μ0) →L[ℝ] Lp ℝ 2 μ0 :=
    (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ0)) φ
  have hu_tend : Tendsto (fun n : ℕ => (slope Tfun s (r n)) φ) atTop (𝓝 (dP φ)) := by
    have hTslope : Tendsto (fun n : ℕ => slope Tfun s (r n)) atTop (𝓝 dP) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hTderiv).comp hrmem
    have hc := (A.continuous.tendsto dP).comp hTslope
    have hA : A dP = dP φ := rfl
    rw [hA] at hc
    exact hc
  obtain ⟨ns, hnsmono, hns_ae⟩ :=
    MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hu_tend)
  -- representation at all sampled times
  have hrep_ns : ∀ i : ℕ, ∀ᵐ z ∂μ0,
      ((Tfun (r (ns i)) φ : Lp ℝ 2 μ0) : Phase → ℝ) z =
        ∫ z', D.ops.Pkernel N (r (ns i)) t z z' * (φ : Phase → ℝ) z' ∂μ0 := by
    intro i
    exact D.ops.Pkernel_rep N (r (ns i)) (hrS (ns i)) t ht φ
  have hrep_s : ∀ᵐ z ∂μ0,
      ((Tfun s φ : Lp ℝ 2 μ0) : Phase → ℝ) z =
        ∫ z', D.ops.Pkernel N s t z z' * (φ : Phase → ℝ) z' ∂μ0 :=
    D.ops.Pkernel_rep N s hs t ht φ
  have hae_rep_ns : ∀ᵐ z ∂μ0, ∀ i : ℕ,
      ((Tfun (r (ns i)) φ : Lp ℝ 2 μ0) : Phase → ℝ) z =
        ∫ z', D.ops.Pkernel N (r (ns i)) t z z' * (φ : Phase → ℝ) z' ∂μ0 :=
    ae_all_iff.mpr hrep_ns
  -- pointwise slope formula of the Lp curve
  have hae_slope_formula : ∀ᵐ z ∂μ0, ∀ i : ℕ,
      (((slope Tfun s (r (ns i))) φ : Lp ℝ 2 μ0) : Phase → ℝ) z =
        (r (ns i) - s)⁻¹ *
          ((((Tfun (r (ns i)) φ : Lp ℝ 2 μ0) : Phase → ℝ) z) -
            (((Tfun s φ : Lp ℝ 2 μ0) : Phase → ℝ) z)) :=
    ae_all_iff.mpr fun i => ae_coeFn_slope_Lp_apply Tfun φ s (r (ns i))
  -- convergence of slopes of the integrals along the subsequence
  have hrmem_ns : Tendsto (fun i : ℕ => r (ns i)) atTop (𝓝[S \ {s}] s) :=
    hrmem.comp hnsmono.tendsto_atTop
  have hint_slope_tend : ∀ z : Phase,
      Tendsto (fun i : ℕ =>
        slope (fun u => ∫ z', D.ops.Pkernel N u t z z' * (φ : Phase → ℝ) z' ∂μ0)
          s (r (ns i))) atTop (𝓝 (G z)) := by
    intro z
    exact (hasDerivWithinAt_iff_tendsto_slope.mp (hint_deriv z)).comp hrmem_ns
  -- packages the pointwise equality of the two slopes
  have heq_all : ∀ᵐ z ∂μ0, ∀ i : ℕ,
      (((slope Tfun s (r (ns i))) φ : Lp ℝ 2 μ0) : Phase → ℝ) z =
        slope (fun u => ∫ z', D.ops.Pkernel N u t z z' * (φ : Phase → ℝ) z' ∂μ0)
          s (r (ns i)) := by
    filter_upwards [hae_rep_ns, hrep_s, hae_slope_formula] with z hrepz hreps hslz
    intro i
    rw [hslz i, hrepz i, hreps]
    have hKr : Integrable (fun z' => D.ops.Pkernel N (r (ns i)) t z z' *
        (φ : Phase → ℝ) z') μ0 :=
      hKint (r (ns i)) (hrS (ns i)) z
    have hKs : Integrable (fun z' => D.ops.Pkernel N s t z z' *
        (φ : Phase → ℝ) z') μ0 := hKint s hs z
    have h1 := slope_integral_eq_integral_slope (μ := μ0) (K := fun u z' =>
      D.ops.Pkernel N u t z z' * (φ : Phase → ℝ) z') (s := s) (r := r (ns i)) hKr hKs
    rw [h1]
    rw [← integral_sub hKr hKs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z'
    simp only [slope, vsub_eq_sub, smul_eq_mul]
  filter_upwards [hns_ae, hae_rep_ns, heq_all] with z hlim hrepz heq
  have hlim' := hlim
  have hlimG := hint_slope_tend z
  -- both sequences coincide and have the indicated limits
  have hlim2 : Tendsto (fun i : ℕ =>
      slope (fun u => ∫ z', D.ops.Pkernel N u t z z' * (φ : Phase → ℝ) z' ∂μ0)
        s (r (ns i))) atTop (𝓝 (((dP φ : Lp ℝ 2 μ0) : Phase → ℝ) z)) := by
    refine hlim.congr' ?_
    filter_upwards with i
    exact heq i
  have huniq : (((dP φ : Lp ℝ 2 μ0) : Phase → ℝ) z) = G z :=
    tendsto_nhds_unique hlim2 hlimG
  simpa [G, dP] using huniq

end RieszChaos.ProofsB.E4Inc
