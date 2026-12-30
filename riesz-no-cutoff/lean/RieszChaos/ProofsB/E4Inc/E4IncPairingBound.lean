module

public import RieszChaos.ProofsB.E4Inc.E4IncPairCancellationPhysical
public import RieszChaos.ProofsB.E4Inc.E4IncForceRowL2
public import RieszChaos.ProofsB.E3.SoftGradA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Bound on the pairing term from the physical increment decomposition.**
If `Q = P_{s,t'} - P_{s,t}` has squared `L²(μ_s ⊗ μ_s)` norm at most `Q₂`
and `0 < a ≤ 1`, then the `kernelPairing` of `Q` with the pulled-back
regularised kernel at cutoff `a` satisfies
`(kernelPairing)² ≤ C a⁻¹ Q₂`, i.e. its size is at most
`C' a⁻¹ᐟ² ‖Q‖₂` (the "missing-labels" term of the increment estimate). -/
theorem physIncrement_kernelPairing_sq_le
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0)
    {a Q2 Mg : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hQ20 : 0 ≤ Q2)
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (hQ2 : ∫ p : Phase × Phase,
        (physIncrementKernel D N s t t' p.1 p.2) ^ 2
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Q2) :
    ∃ C : ℝ, 0 ≤ C ∧
      (kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
        (regularisedPulledBackKernel 2 χ a f D.Φ s)) ^ 2 ≤
        C * a ^ (-1 : ℝ) * Q2 := by
  classical
  let μs := vlasovMeasure f s
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let L : Phase → Phase → Pos := fun x y => regularisedForceKernel 2 χ a f s x y
  let ψ : Phase → Pos := fun x => velocityScore f s x
  haveI hprobs : IsProbabilityMeasure μs := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    dsimp [μs]
    rw [← hmap]
    infer_instance
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  -- basic bounds
  have hNpos : 0 < N := by omega
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  let Cb : ℝ := 2 * (CP / softCutoffScale σ N)
  have hCb0 : 0 ≤ Cb := by
    have : 0 ≤ CP / softCutoffScale σ N :=
      div_nonneg hCP0 (softCutoffScale_pos hNpos).le
    dsimp [Cb]; linarith
  have hQb : ∀ z z' : Phase, |Q z z'| ≤ Cb := by
    intro z z'
    have h₁ := hCP N hN s hs t' ht' (D.Φ 0 s z) (D.Φ 0 s z')
    have h₂ := hCP N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s z')
    have e : Q z z' = D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z') -
        D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z') := rfl
    rw [e]
    have hsub := abs_sub (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z'))
      (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h₁ h₂
    dsimp [Cb]
    linarith [abs_nonneg (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z')),
      abs_nonneg (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))]
  have hQcont : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) :=
    physIncrementKernel_contDiff (N := N) D hs ht ht'
  have hQcent : ∀ x : Phase, ∫ y : Phase, Q x y ∂μs = 0 :=
    fun x => physIncrementKernel_centred_second D hN hs ht ht' x
  -- identify the pairing with the double integral of `Q` against `ψ · L`
  obtain ⟨Bs, hBs0, hBs⟩ := ecm1_score_bound hf
  have hgen := pairOverallMean_beG_eq_neg_pairing hf hT0 hs hχ ha
    (Q := Q) hQcont hQb hQg_bd hQcent
  have hphys := physIncrement_pairOverallMean_eq_neg_kernelPairing D hN hs ht ht' ha hQg_bd
  have hI2 : ∫ x : Phase, ∫ y : Phase, Q x y * inner ℝ (ψ x) (L x y)
        ∂μs ∂μs =
      kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
        (regularisedPulledBackKernel 2 χ a f D.Φ s) := by
    have h1 : pairOverallMean μs (fun x y : Phase => inner ℝ (beG Q x y) (L x y)) =
        - kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
            (regularisedPulledBackKernel 2 χ a f D.Φ s) := by
      simpa [Q, L, μs] using hphys
    have h2 : pairOverallMean μs (fun x y : Phase => inner ℝ (beG Q x y) (L x y)) =
        - ∫ x : Phase, ∫ y : Phase, Q x y * inner ℝ (ψ x) (L x y)
            ∂μs ∂μs := by
      simpa [Q, L, ψ, μs] using hgen
    have hneg : -(∫ x : Phase, ∫ y : Phase, Q x y * inner ℝ (ψ x) (L x y)
          ∂μs ∂μs) =
        - kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
            (regularisedPulledBackKernel 2 χ a f D.Φ s) := by
      rw [← h2]
      exact h1
    exact neg_inj.mp hneg
  -- measurability of `Q`, `L`, `ψ`, and the double integrand
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    have h := hQcont.continuous.measurable
    change Measurable (fun p : Phase × Phase => Q p.1 p.2)
    exact h
  have hLm : Measurable (fun p : Phase × Phase => L p.1 p.2) := by
    have h := regularisedForceKernel_measurable D hs ha
    change Measurable (fun p : Phase × Phase =>
      regularisedForceKernel 2 χ a f s p.1 p.2)
    exact h
  have hψm : Measurable ψ := (ecm1_score_continuous hf hT0 hs).measurable
  have hKm : Measurable (fun p : Phase × Phase =>
      Q p.1 p.2 * inner ℝ (ψ p.1) (L p.1 p.2)) := by
    have hinner : Measurable (fun p : Phase × Phase =>
        inner ℝ (ψ p.1) (L p.1 p.2)) := by
      have hh : Measurable (fun p : Phase × Phase =>
          inner ℝ (ψ p.1) (L p.1 p.2)) :=
        continuous_inner.measurable.comp ((hψm.comp measurable_fst).prodMk hLm)
      exact hh
    exact hQm.mul hinner
  let g : Phase → ℝ := fun x =>
    ∫ y : Phase, Q x y * inner ℝ (ψ x) (L x y) ∂μs
  have hgm : Measurable g := by
    have h : Measurable (fun x : Phase =>
        ∫ y : Phase, Q x y * inner ℝ (ψ x) (L x y) ∂μs) :=
      hKm.stronglyMeasurable.integral_prod_right'.measurable
    exact h
  -- uniform bounds and integrability
  have hLb : ∀ x y : Phase, ‖L x y‖ ≤ 2 * a ^ (-2 : ℝ) :=
    fun x y => regularisedForceKernel_norm_le D hs ha x y
  obtain ⟨Crow, hCrow0, hrow⟩ :=
    regularisedForceKernel_row_sq_le hf hT0 hχ
  let K0 : ℝ := Cb * (Bs * (2 * a ^ (-2 : ℝ)))
  have hK00 : 0 ≤ K0 := by
    have h1 : 0 ≤ Bs := hBs0
    have h2 : 0 ≤ 2 * a ^ (-2 : ℝ) := by positivity
    positivity
  have hgbd : ∀ x : Phase, |g x| ≤ K0 := by
    intro x
    have hQx_m : Measurable (fun y : Phase => Q x y) := by
      have hcomp := hQm.comp ((measurable_const (a := x)).prodMk
        (measurable_id : Measurable fun y : Phase => y))
      change Measurable (fun y : Phase => Q x y) at hcomp
      exact hcomp
    have hLx_m : Measurable (fun y : Phase => L x y) := by
      have hcomp := hLm.comp ((measurable_const (a := x)).prodMk
        (measurable_id : Measurable fun y : Phase => y))
      change Measurable (fun y : Phase => L x y) at hcomp
      exact hcomp
    have hslice_m : Measurable (fun y : Phase =>
        Q x y * inner ℝ (ψ x) (L x y)) := by
      have hinner : Measurable (fun y : Phase =>
          inner ℝ (ψ x) (L x y)) := by
        have hh : Measurable (fun y : Phase => inner ℝ (ψ x) (L x y)) :=
          continuous_inner.measurable.comp (measurable_const.prodMk hLx_m)
        exact hh
      exact hQx_m.mul hinner
    have hslice_bd : ∀ y : Phase,
        |Q x y * inner ℝ (ψ x) (L x y)| ≤ K0 := by
      intro y
      have hinner : |inner ℝ (ψ x) (L x y)| ≤ Bs * (2 * a ^ (-2 : ℝ)) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hBs s hs x) (hLb x y) (norm_nonneg _) hBs0)
      rw [abs_mul]
      calc |Q x y| * |inner ℝ (ψ x) (L x y)|
          ≤ Cb * (Bs * (2 * a ^ (-2 : ℝ))) :=
            mul_le_mul (hQb x y) hinner (abs_nonneg _) hCb0
        _ = K0 := rfl
    have hslice_int : Integrable (fun y : Phase =>
        Q x y * inner ℝ (ψ x) (L x y)) μs :=
      integrable_bdd_prob hslice_m hslice_bd
    calc |g x| = |∫ y : Phase, Q x y * inner ℝ (ψ x) (L x y) ∂μs| := rfl
      _ ≤ ∫ y : Phase, |Q x y * inner ℝ (ψ x) (L x y)| ∂μs :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y : Phase, K0 ∂μs :=
          integral_mono hslice_int.abs (integrable_const _) hslice_bd
      _ = K0 := by rw [integral_const, probReal_univ]; simp
  -- pointwise Cauchy–Schwarz in the second variable
  have hg_sq_pt : ∀ x : Phase, (g x) ^ 2 ≤
      Bs ^ 2 * (∫ y : Phase, (Q x y) ^ 2 ∂μs) * (Crow * a ^ (-1 : ℝ)) := by
    intro x
    have hQx_m : Measurable (fun y : Phase => Q x y) := by
      have hcomp := hQm.comp ((measurable_const (a := x)).prodMk
        (measurable_id : Measurable fun y : Phase => y))
      change Measurable (fun y : Phase => Q x y) at hcomp
      exact hcomp
    have hLx_m : Measurable (fun y : Phase => L x y) := by
      have hcomp := hLm.comp ((measurable_const (a := x)).prodMk
        (measurable_id : Measurable fun y : Phase => y))
      change Measurable (fun y : Phase => L x y) at hcomp
      exact hcomp
    let f : Phase → ℝ := fun y => |Q x y|
    let k : Phase → ℝ := fun y => ‖L x y‖
    have hfm : AEMeasurable f μs := hQx_m.abs.aemeasurable
    have hkm : AEMeasurable k μs := hLx_m.norm.aemeasurable
    have hfI : Integrable (fun y : Phase => f y ^ 2) μs := by
      refine integrable_bdd_prob (hQx_m.abs.pow_const 2) (C := Cb ^ 2) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa [f] using pow_le_pow_left₀ (abs_nonneg (Q x y)) (hQb x y) 2
    have hkI : Integrable (fun y : Phase => k y ^ 2) μs := by
      refine integrable_bdd_prob (hLx_m.norm.pow_const 2)
        (C := (2 * a ^ (-2 : ℝ)) ^ 2) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hLb x y) 2
    have hCS0 := RieszChaos.ProofsB.SoftGrad.real_abs_integral_mul_le
      (μ := μs) hfm hkm hfI hkI
    have hfk_nonneg : 0 ≤ ∫ y : Phase, f y * k y ∂μs :=
      integral_nonneg fun y => mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have hCS : ∫ y : Phase, f y * k y ∂μs ≤
        Real.sqrt (∫ y : Phase, f y ^ 2 ∂μs) *
          Real.sqrt (∫ y : Phase, k y ^ 2 ∂μs) := by
      rw [← abs_of_nonneg hfk_nonneg]
      exact hCS0
    have hinner_bd : ∀ y : Phase,
        |Q x y * inner ℝ (ψ x) (L x y)| ≤ Bs * (f y * k y) := by
      intro y
      have hi : |inner ℝ (ψ x) (L x y)| ≤ Bs * ‖L x y‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hBs s hs x) (le_rfl) (norm_nonneg _) hBs0)
      rw [abs_mul]
      calc |Q x y| * |inner ℝ (ψ x) (L x y)|
          ≤ |Q x y| * (Bs * ‖L x y‖) :=
            mul_le_mul_of_nonneg_left hi (abs_nonneg _)
        _ = Bs * (f y * k y) := by dsimp [f, k]; ring
    have hfk_int : Integrable (fun y : Phase => f y * k y) μs := by
      refine integrable_bdd_prob ((hQx_m.abs).mul hLx_m.norm)
        (C := Cb * (2 * a ^ (-2 : ℝ))) (fun y => ?_)
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (hQb x y) (hLb x y) (norm_nonneg _) hCb0
    have hslice_int : Integrable (fun y : Phase =>
        Q x y * inner ℝ (ψ x) (L x y)) μs := by
      refine integrable_bdd_prob ?_ (C := Bs * (Cb * (2 * a ^ (-2 : ℝ)))) (fun y => ?_)
      · have hinner : Measurable (fun y : Phase =>
            inner ℝ (ψ x) (L x y)) := by
          have hh : Measurable (fun y : Phase =>
              inner ℝ (ψ x) (L x y)) :=
            continuous_inner.measurable.comp (measurable_const.prodMk hLx_m)
          exact hh
        exact hQx_m.mul hinner
      · have h := hinner_bd y
        calc |Q x y * inner ℝ (ψ x) (L x y)|
            ≤ Bs * (f y * k y) := h
          _ ≤ Bs * (Cb * (2 * a ^ (-2 : ℝ))) := by
              have hfk : f y * k y ≤ Cb * (2 * a ^ (-2 : ℝ)) := by
                dsimp [f, k]
                exact mul_le_mul (hQb x y) (hLb x y) (norm_nonneg _) hCb0
              exact mul_le_mul_of_nonneg_left hfk hBs0
    have hg_abs_le : |g x| ≤ Bs * ∫ y : Phase, f y * k y ∂μs := by
      calc |g x| = |∫ y : Phase,
            Q x y * inner ℝ (ψ x) (L x y) ∂μs| := rfl
        _ ≤ ∫ y : Phase, |Q x y * inner ℝ (ψ x) (L x y)| ∂μs :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y : Phase, Bs * (f y * k y) ∂μs :=
            integral_mono hslice_int.abs (hfk_int.const_mul Bs) hinner_bd
        _ = Bs * ∫ y : Phase, f y * k y ∂μs := integral_const_mul _ _
    have hg_abs_le2 : |g x| ≤ Bs *
        (Real.sqrt (∫ y : Phase, f y ^ 2 ∂μs) *
          Real.sqrt (∫ y : Phase, k y ^ 2 ∂μs)) :=
      hg_abs_le.trans (mul_le_mul_of_nonneg_left hCS hBs0)
    have hf2_eq : ∫ y : Phase, f y ^ 2 ∂μs =
        ∫ y : Phase, (Q x y) ^ 2 ∂μs := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp [f]
      exact sq_abs (Q x y)
    have hk2_le : ∫ y : Phase, k y ^ 2 ∂μs ≤ Crow * a ^ (-1 : ℝ) := by
      simpa [k, L] using hrow a ha ha1 s hs x
    have hsqrt_le : Real.sqrt (∫ y : Phase, k y ^ 2 ∂μs) ≤
        Real.sqrt (Crow * a ^ (-1 : ℝ)) := Real.sqrt_le_sqrt hk2_le
    have hQx0 : 0 ≤ ∫ y : Phase, (Q x y) ^ 2 ∂μs :=
      integral_nonneg fun y => sq_nonneg _
    have hCrow_a0 : 0 ≤ Crow * a ^ (-1 : ℝ) :=
      mul_nonneg hCrow0 (Real.rpow_nonneg ha.le _)
    have hg_abs_le3 : |g x| ≤ Bs *
        (Real.sqrt (∫ y : Phase, (Q x y) ^ 2 ∂μs) *
          Real.sqrt (Crow * a ^ (-1 : ℝ))) := by
      rw [← hf2_eq]
      exact hg_abs_le2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)) hBs0)
    have hsquare := pow_le_pow_left₀ (abs_nonneg _) hg_abs_le3 2
    have hpow : (Bs * (Real.sqrt (∫ y : Phase, (Q x y) ^ 2 ∂μs) *
          Real.sqrt (Crow * a ^ (-1 : ℝ)))) ^ 2 =
        Bs ^ 2 * (∫ y : Phase, (Q x y) ^ 2 ∂μs) * (Crow * a ^ (-1 : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQx0, Real.sq_sqrt hCrow_a0]
      ring
    calc (g x) ^ 2 = |g x| ^ 2 := (sq_abs (g x)).symm
      _ ≤ _ := hsquare
      _ = Bs ^ 2 * (∫ y : Phase, (Q x y) ^ 2 ∂μs) * (Crow * a ^ (-1 : ℝ)) := hpow
  -- integrate over `x`
  have hg_bound_for_sq : ∀ x : Phase, |g x| ≤ K0 := hgbd
  have hgsq_le : (∫ x : Phase, g x ∂μs) ^ 2 ≤ ∫ x : Phase, (g x) ^ 2 ∂μs :=
    sq_integral_le_integral_sq (ν := μs) hgm hg_bound_for_sq
  have hQint : Integrable (fun p : Phase × Phase => (Q p.1 p.2) ^ 2)
      (μs.prod μs) := by
    refine integrable_bdd_prob (hQm.pow_const 2) (C := Cb ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb p.1 p.2) 2
  have hslice_sq_int : ∀ x : Phase,
      Integrable (fun y : Phase => (Q x y) ^ 2) μs := by
    intro x
    have hQx_m : Measurable (fun y : Phase => Q x y) := by
      have hcomp := hQm.comp ((measurable_const (a := x)).prodMk
        (measurable_id : Measurable fun y : Phase => y))
      change Measurable (fun y : Phase => Q x y) at hcomp
      exact hcomp
    refine integrable_bdd_prob (hQx_m.pow_const 2) (C := Cb ^ 2) (fun y => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb x y) 2
  have hgsq_int : Integrable (fun x : Phase => (g x) ^ 2) μs := by
    refine integrable_bdd_prob (hgm.pow_const 2) (C := K0 ^ 2) (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgbd x) 2
  have hpt_int_bound : ∀ x : Phase, (g x) ^ 2 ≤
      Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) * (∫ y : Phase, (Q x y) ^ 2 ∂μs) := by
    intro x
    have := hg_sq_pt x
    nlinarith [this] -- reorder multiplication only
  have houter_int : Integrable (fun x : Phase =>
      Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) * (∫ y : Phase, (Q x y) ^ 2 ∂μs)) μs :=
    (hQint.integral_prod_left.const_mul _)
  have hgsq_le2 : ∫ x : Phase, (g x) ^ 2 ∂μs ≤
      Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) *
        ∫ x : Phase, (∫ y : Phase, (Q x y) ^ 2 ∂μs) ∂μs := by
    have hmono := integral_mono hgsq_int houter_int hpt_int_bound
    rw [integral_const_mul] at hmono
    exact hmono
  have hiter_le : ∫ x : Phase, (∫ y : Phase, (Q x y) ^ 2 ∂μs) ∂μs ≤ Q2 := by
    rw [← integral_prod (fun p : Phase × Phase => (Q p.1 p.2) ^ 2) hQint]
    exact hQ2
  refine ⟨Bs ^ 2 * Crow, by positivity, ?_⟩
  have h3 : (∫ x : Phase, g x ∂μs) ^ 2 ≤
      Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) * Q2 := by
    calc (∫ x : Phase, g x ∂μs) ^ 2
        ≤ ∫ x : Phase, (g x) ^ 2 ∂μs := hgsq_le
      _ ≤ Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) *
            ∫ x : Phase, (∫ y : Phase, (Q x y) ^ 2 ∂μs) ∂μs := hgsq_le2
      _ ≤ Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) * Q2 := by gcongr
  rw [← hI2]
  calc _ ≤ Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) * Q2 := h3
    _ = Bs ^ 2 * Crow * a ^ (-1 : ℝ) * Q2 := by ring

end RieszChaos.ProofsB.E4Inc
