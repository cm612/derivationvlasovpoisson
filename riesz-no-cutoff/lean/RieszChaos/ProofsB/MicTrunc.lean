module

public import RieszChaos.ProofsB.MicTruncLambda
public import RieszChaos.ProofsB.MicLag
public import RieszChaos.Estimates.MicroDefs
public import RieszChaos.ProofsB.TailLocalization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Truncation of a transport-differentiable observable (M7)

For a time-dependent observable `P` with transport residual `D_N P + B = E`, the truncated
observable `P' = Λ_λ ∘ P`, `Λ_λ(x) = λΛ(x/λ)`, satisfies
`D_N P' + B = Λ'(P/λ) E + (1 - Λ'(P/λ)) B`.  Since `0 ≤ Λ' ≤ 1` and `Λ' = 1` on `[-1,1]`,
the residual of `P'` is bounded by `|E| + |B| 1{λ < |P|}` and therefore

  `‖D_N P' + B‖_{L¹} ≤ ‖E‖_{L¹} + ‖B‖_{L²} · δ^{1/2}`,  when `P{|P| > λ} ≤ δ`.

`mic_trunc_observable` states this with `configL1Norm` and `MicroIntegrable`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- The scaled truncation `x ↦ λ Λ(x/λ)` (`Λ_λ`). -/
noncomputable def micTrunc (Λ : ℝ → ℝ) (lam x : ℝ) : ℝ := lam * Λ (x / lam)

/-- The truncated observable `P' = Λ_λ ∘ P`. -/
noncomputable def micTruncObs {N : ℕ} (Λ : ℝ → ℝ) (lam : ℝ) (P : ConfigObservable N) :
    ConfigObservable N :=
  fun r Z => micTrunc Λ lam (P r Z)

lemma micTrunc_hasDerivAt {Λ : ℝ → ℝ} (hΛc : Differentiable ℝ Λ) {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) : HasDerivAt (micTrunc Λ lam) (deriv Λ (x / lam)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y / lam) (1 / lam) x := by
    simpa using (hasDerivAt_id x).div_const lam
  have h2 := (hΛc (x / lam)).hasDerivAt.comp x h1
  have h3 := h2.const_mul lam
  have key : deriv Λ (x / lam) = lam * (deriv Λ (x / lam) * (1 / lam)) := by
    field_simp
  rw [key]
  exact h3

lemma micTrunc_abs_le {Λ : ℝ → ℝ} (hΛb : ∀ x, |Λ x| ≤ 2) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |micTrunc Λ lam x| ≤ 2 * lam := by
  unfold micTrunc
  rw [abs_mul, abs_of_pos hlam, mul_comm]
  exact mul_le_mul_of_nonneg_right (hΛb _) hlam.le

lemma micTrunc_continuous {Λ : ℝ → ℝ} (hΛc : Continuous Λ) {lam : ℝ} :
    Continuous (micTrunc Λ lam) :=
  continuous_const.mul (hΛc.comp (continuous_id.div_const lam))

/-- Transport derivative of the truncated observable: the chain rule along the flow. -/
lemma micTrunc_transportDeriv {α T : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) (hT : 0 < T) {Λ : ℝ → ℝ} (hΛc : Differentiable ℝ Λ)
    {lam : ℝ} (hlam : 0 < lam) (P : ConfigObservable N)
    (hP : TransportDifferentiable T S P) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    particleTransportDerivative T S (micTruncObs Λ lam P) s Z =
      deriv Λ (P s Z / lam) * particleTransportDerivative T S P s Z := by
  have hg : DifferentiableWithinAt ℝ (fun t : ℝ => P t (S (t - s) Z)) (profileTimeInterval T) s :=
    hP s hs Z hZ
  have hgd := hg.hasDerivWithinAt
  have hout := micTrunc_hasDerivAt hΛc hlam (P s (S (s - s) Z))
  have hcomp := hout.comp_hasDerivWithinAt s hgd
  have hd := hcomp.derivWithin (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1) s hs)
  have hfun : (fun t : ℝ => micTruncObs Λ lam P t (S (t - s) Z)) =
      micTrunc Λ lam ∘ (fun t : ℝ => P t (S (t - s) Z)) := rfl
  unfold particleTransportDerivative
  rw [hfun, hd]
  simp only [sub_self, hS.zero]

/-- M7, truncation of a transport-differentiable observable: the observable `Λ_λ ∘ P` is
measurable, transport differentiable, bounded by `2λ`, `MicroIntegrable` with the same kernel
`Q`, and its residual satisfies `‖D_N P' + B‖_{L¹} ≤ ‖D_N P + B‖_{L¹} + ‖B‖_{L²} √δ`, where
`δ ≥ P{|P| > λ}` and `B = B_N(Q_s)`. -/
theorem mic_trunc_observable {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (hT : 0 < T)
    {Λ : ℝ → ℝ} (hΛc : ContDiff ℝ 1 Λ) (hΛ1 : ∀ x, |x| ≤ 1 → deriv Λ x = 1)
    (hΛb : ∀ x, |Λ x| ≤ 2) (hΛd : ∀ x, 0 ≤ deriv Λ x ∧ deriv Λ x ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (P : ConfigObservable N) (Q : ℝ → Phase → Phase → ℝ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (hfs : Measurable (f s))
    [IsFiniteMeasure (productLaw f s N)] (hP : TransportDifferentiable T S P)
    (hPm : Measurable (Function.uncurry P))
    (hint : MicroIntegrable T f S P Q s) (e b δ : ℝ) (hb : 0 ≤ b)
    (hB : MemLp (fun Z : Config N => pairKernelAverage (Q s) Z) 2 (productLaw f s N))
    (hBb : eLpNorm (fun Z : Config N => pairKernelAverage (Q s) Z) 2 (productLaw f s N) ≤
      ENNReal.ofReal b)
    (he : configL1Norm f s (fun Z => particleTransportDerivative T S P s Z +
      pairKernelAverage (Q s) Z) ≤ e)
    (hδ : (productLaw f s N {Z : Config N | lam < |P s Z|}).toReal ≤ δ) :
    Measurable (Function.uncurry (micTruncObs Λ lam P)) ∧
      TransportDifferentiable T S (micTruncObs Λ lam P) ∧
      (∀ Z : Config N, |micTruncObs Λ lam P s Z| ≤ 2 * lam) ∧
      MicroIntegrable T f S (micTruncObs Λ lam P) Q s ∧
      configL1Norm f s (fun Z => particleTransportDerivative T S (micTruncObs Λ lam P) s Z +
        pairKernelAverage (Q s) Z) ≤ e + b * Real.sqrt δ := by
  have hΛd' : Differentiable ℝ Λ := hΛc.differentiable (by norm_num)
  have hΛcont : Continuous Λ := hΛc.continuous
  have hdc : Continuous (deriv Λ) := hΛc.continuous_deriv (by norm_num)
  have hPs : Measurable (fun Z : Config N => P s Z) :=
    hPm.comp (measurable_const.prodMk measurable_id)
  have hnull : productLaw f s N (collisionSet N) = 0 := productMeasure_collisionSet_eq_zero hfs N
  have hae : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro Z hZ
    simp only [Set.mem_setOf_eq] at hZ
    by_contra h
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr h)
  have hc_meas : Measurable (fun Z : Config N => deriv Λ (P s Z / lam)) :=
    hdc.measurable.comp (hPs.div_const lam)
  have hc01 : ∀ Z : Config N, 0 ≤ deriv Λ (P s Z / lam) ∧ deriv Λ (P s Z / lam) ≤ 1 :=
    fun Z => hΛd _
  have hEi : Integrable (fun Z : Config N => particleTransportDerivative T S P s Z +
      pairKernelAverage (Q s) Z) (productLaw f s N) := hint.2
  have hBi : Integrable (fun Z : Config N => pairKernelAverage (Q s) Z) (productLaw f s N) :=
    hB.integrable (by norm_num)
  have hid : ∀ Z : Config N, IsCollisionFree Z →
      particleTransportDerivative T S (micTruncObs Λ lam P) s Z + pairKernelAverage (Q s) Z =
        deriv Λ (P s Z / lam) * (particleTransportDerivative T S P s Z +
          pairKernelAverage (Q s) Z) + (1 - deriv Λ (P s Z / lam)) * pairKernelAverage (Q s) Z := by
    intro Z hZ
    rw [micTrunc_transportDeriv hS hT hΛd' hlam P hP hs hZ]
    ring
  -- pointwise bound of the residual of the truncation
  have habs : ∀ (c E B : ℝ), 0 ≤ c → c ≤ 1 →
      |c * E + (1 - c) * B| ≤ |E| + |B| := by
    intro c E B h0 h1
    calc |c * E + (1 - c) * B| ≤ |c * E| + |(1 - c) * B| := abs_add_le _ _
      _ = c * |E| + (1 - c) * |B| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - c)]
      _ ≤ |E| + |B| := by nlinarith [abs_nonneg E, abs_nonneg B]
  have hTD : TransportDifferentiable T S (micTruncObs Λ lam P) := by
    intro s' hs' Z hZ
    exact (micTrunc_hasDerivAt hΛd' hlam (P s' (S (s' - s') Z))).differentiableAt.comp_differentiableWithinAt
      s' (hP s' hs' Z hZ)
  have hmeasP' : Measurable (Function.uncurry (micTruncObs Λ lam P)) :=
    (micTrunc_continuous hΛcont).measurable.comp hPm
  have hbd : ∀ Z : Config N, |micTruncObs Λ lam P s Z| ≤ 2 * lam :=
    fun Z => micTrunc_abs_le hΛb hlam _
  have hP'i : Integrable (micTruncObs Λ lam P s) (productLaw f s N) := by
    refine Integrable.of_bound ?_ (2 * lam) (Filter.Eventually.of_forall fun Z => ?_)
    · exact ((micTrunc_continuous hΛcont).measurable.comp hPs).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hbd Z
  -- integrability of the truncated residual
  have hRHS : Integrable (fun Z : Config N => deriv Λ (P s Z / lam) *
      (particleTransportDerivative T S P s Z + pairKernelAverage (Q s) Z) +
        (1 - deriv Λ (P s Z / lam)) * pairKernelAverage (Q s) Z) (productLaw f s N) := by
    refine Integrable.mono' (hEi.norm.add hBi.norm) ?_ (Filter.Eventually.of_forall fun Z => ?_)
    · exact ((hc_meas.aestronglyMeasurable.mul hEi.aestronglyMeasurable).add
        (((measurable_const.sub hc_meas).aestronglyMeasurable).mul hBi.aestronglyMeasurable))
    · obtain ⟨h0, h1⟩ := hc01 Z
      simp only [Pi.add_apply, Real.norm_eq_abs]
      exact habs _ _ _ h0 h1
  have hid_ae : (fun Z : Config N => particleTransportDerivative T S (micTruncObs Λ lam P) s Z +
      pairKernelAverage (Q s) Z) =ᵐ[productLaw f s N] (fun Z : Config N =>
        deriv Λ (P s Z / lam) * (particleTransportDerivative T S P s Z +
          pairKernelAverage (Q s) Z) + (1 - deriv Λ (P s Z / lam)) * pairKernelAverage (Q s) Z) := by
    filter_upwards [hae] with Z hZ using hid Z hZ
  have hMI2 : Integrable (fun Z : Config N => particleTransportDerivative T S
      (micTruncObs Λ lam P) s Z + pairKernelAverage (Q s) Z) (productLaw f s N) :=
    hRHS.congr hid_ae.symm
  have hMI : MicroIntegrable T f S (micTruncObs Λ lam P) Q s := ⟨hP'i, hMI2⟩
  -- the indicator of the bad set `{λ < |P|}`
  have hbad : MeasurableSet {Z : Config N | lam < |P s Z|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hPs)
  set ind : Config N → ℝ := fun Z => Set.indicator {Z : Config N | lam < |P s Z|}
    (fun _ => (1 : ℝ)) Z with hind_def
  have hind_meas : Measurable ind := measurable_const.indicator hbad
  have hind01 : ∀ Z : Config N, 0 ≤ ind Z ∧ ind Z ≤ 1 := by
    intro Z
    by_cases hg : lam < |P s Z|
    · have : ind Z = 1 := by simp [hind_def, hg]
      rw [this]; norm_num
    · have : ind Z = 0 := by simp [hind_def, hg]
      rw [this]; norm_num
  have hbadint : Integrable (fun Z : Config N => ind Z * |pairKernelAverage (Q s) Z|)
      (productLaw f s N) := by
    refine Integrable.mono' hBi.norm ?_ (Filter.Eventually.of_forall fun Z => ?_)
    · exact (hind_meas.aestronglyMeasurable.mul hBi.aestronglyMeasurable.norm)
    · obtain ⟨h0, h1⟩ := hind01 Z
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (abs_nonneg _))]
      nlinarith [abs_nonneg (pairKernelAverage (Q s) Z)]
  -- pointwise residual bound on collision-free configurations
  have hpt : ∀ Z : Config N, IsCollisionFree Z →
      |particleTransportDerivative T S (micTruncObs Λ lam P) s Z + pairKernelAverage (Q s) Z| ≤
        |particleTransportDerivative T S P s Z + pairKernelAverage (Q s) Z| +
          ind Z * |pairKernelAverage (Q s) Z| := by
    intro Z hZ
    rw [hid Z hZ]
    by_cases hg : lam < |P s Z|
    · have hi : ind Z = 1 := by simp [hind_def, hg]
      rw [hi, one_mul]
      exact habs _ _ _ (hc01 Z).1 (hc01 Z).2
    · have hi : ind Z = 0 := by simp [hind_def, hg]
      have hle : |P s Z / lam| ≤ 1 := by
        rw [abs_div, abs_of_pos hlam, div_le_one hlam]; exact le_of_not_gt hg
      have hc1 : deriv Λ (P s Z / lam) = 1 := hΛ1 _ hle
      rw [hi, zero_mul, add_zero, hc1]
      simp
  -- L¹ bound
  have hL1 : ∫ Z, |particleTransportDerivative T S (micTruncObs Λ lam P) s Z +
      pairKernelAverage (Q s) Z| ∂(productLaw f s N) ≤
      ∫ Z, (|particleTransportDerivative T S P s Z + pairKernelAverage (Q s) Z| +
        ind Z * |pairKernelAverage (Q s) Z|) ∂(productLaw f s N) := by
    refine integral_mono_ae hMI2.abs (hEi.abs.add hbadint) ?_
    filter_upwards [hae] with Z hZ using hpt Z hZ
  rw [integral_add hEi.abs hbadint] at hL1
  -- Hölder bound for the bad part
  have hH : ∫ Z, ind Z * |pairKernelAverage (Q s) Z| ∂(productLaw f s N) ≤
      b * Real.sqrt δ := by
    have hpq : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]; norm_num
    have hmemf : MemLp (fun Z : Config N => |pairKernelAverage (Q s) Z|) (ENNReal.ofReal 2)
        (productLaw f s N) := by
      rw [ENNReal.ofReal_ofNat]
      have : (fun Z : Config N => |pairKernelAverage (Q s) Z|) =
          fun Z => ‖pairKernelAverage (Q s) Z‖ := funext fun Z => (Real.norm_eq_abs _).symm
      rw [this]; exact hB.norm
    have hmemg : MemLp ind (ENNReal.ofReal 2) (productLaw f s N) := by
      rw [ENNReal.ofReal_ofNat]
      exact MemLp.of_bound hind_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun Z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hind01 Z).1]; exact (hind01 Z).2)
    have key := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := productLaw f s N) hpq
      (f := fun Z : Config N => |pairKernelAverage (Q s) Z|) (g := ind)
      (Filter.Eventually.of_forall fun Z => abs_nonneg _)
      (Filter.Eventually.of_forall fun Z => (hind01 Z).1) hmemf hmemg
    have hreord : ∫ Z, ind Z * |pairKernelAverage (Q s) Z| ∂(productLaw f s N) =
        ∫ Z, |pairKernelAverage (Q s) Z| * ind Z ∂(productLaw f s N) :=
      integral_congr_ae (Filter.Eventually.of_forall fun Z => mul_comm _ _)
    rw [hreord]
    refine le_trans key ?_
    -- the two rpow factors
    have hi : (∫ Z, |pairKernelAverage (Q s) Z| ^ (2 : ℝ) ∂(productLaw f s N)) ^ (1 / (2 : ℝ)) ≤ b := by
      have hform := hB.eLpNorm_eq_integral_rpow_norm (p := 2) (by norm_num) (by norm_num)
      rw [hform] at hBb
      have h2 := (ENNReal.ofReal_le_ofReal_iff hb).mp hBb
      simp only [ENNReal.toReal_ofNat] at h2
      rw [one_div]
      convert h2 using 3
    have hind_sq : ∀ Z : Config N, ind Z ^ (2 : ℝ) = ind Z := by
      intro Z
      rw [Real.rpow_two]
      rcases (hind01 Z) with _
      by_cases hg : lam < |P s Z|
      · have : ind Z = 1 := by simp [hind_def, hg]
        rw [this]; norm_num
      · have : ind Z = 0 := by simp [hind_def, hg]
        rw [this]; norm_num
    have hint_ind : ∫ Z, ind Z ^ (2 : ℝ) ∂(productLaw f s N) ≤ δ := by
      simp only [hind_sq]
      have : ∫ Z, ind Z ∂(productLaw f s N) =
          (productLaw f s N {Z : Config N | lam < |P s Z|}).toReal := by
        rw [hind_def, integral_indicator_const _ hbad]
        simp [Measure.real]
      rw [this]; exact hδ
    have hii : (∫ Z, ind Z ^ (2 : ℝ) ∂(productLaw f s N)) ^ (1 / (2 : ℝ)) ≤
        Real.sqrt δ := by
      rw [Real.sqrt_eq_rpow, one_div]
      refine Real.rpow_le_rpow ?_ hint_ind (by norm_num)
      exact integral_nonneg fun Z => Real.rpow_nonneg (hind01 Z).1 _
    exact mul_le_mul hi hii (Real.rpow_nonneg (integral_nonneg fun Z =>
      Real.rpow_nonneg (hind01 Z).1 _) _) hb
  refine ⟨hmeasP', hTD, hbd, hMI, ?_⟩
  unfold configL1Norm
  have he' : ∫ Z, |particleTransportDerivative T S P s Z + pairKernelAverage (Q s) Z|
      ∂(productLaw f s N) ≤ e := he
  linarith [hL1, he', hH]

end RieszChaos.ProofsB
