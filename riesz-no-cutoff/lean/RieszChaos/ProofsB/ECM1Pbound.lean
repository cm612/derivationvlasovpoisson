module
public import RieszChaos.ProofsB.ECM1TimeIntegral
public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.Proofs.BeInitialCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Elementary exponential integral: for `s ≤ t`,
`b * ∫_s^t exp(b (t - u)) du = exp(b(t-s)) - 1`, including `b = 0`. -/
lemma m4_exp_integral_right {b s t : ℝ} (hst : s ≤ t) :
    b * ∫ u in s..t, Real.exp (b * (t - u)) = Real.exp (b * (t - s)) - 1 := by
  rcases eq_or_ne b 0 with rfl | hbne
  · simp
  have hderiv : ∀ u ∈ Set.uIcc s t,
      HasDerivAt (fun u : ℝ => -(1 / b) * Real.exp (b * (t - u)))
        (Real.exp (b * (t - u))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => b * (t - u)) (-b) u := by
      have := ((hasDerivAt_id u).const_sub t).const_mul b
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (b * (t - u)))
        (Real.exp (b * (t - u)) * (-b)) u := by
      have hexp : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp (b * (t - u))) (b * (t - u)) :=
        Real.hasDerivAt_exp _
      exact hexp.comp u h1
    have h3 := h2.const_mul (-(1 / b))
    convert h3 using 1
    field_simp
  have hcont : Continuous (fun u : ℝ => Real.exp (b * (t - u))) := by fun_prop
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (b * (t - u))) volume s t :=
    hcont.intervalIntegrable s t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  have htt : b * (t - t) = 0 := by ring
  simp only [htt, Real.exp_zero, mul_one]
  field_simp
  ring

lemma m4_exp_integral_left {b s t : ℝ} (hst : t ≤ s) :
    b * ∫ u in t..s, Real.exp (b * (u - t)) = Real.exp (b * (s - t)) - 1 := by
  rcases eq_or_ne b 0 with rfl | hbne
  · simp
  have hderiv : ∀ u ∈ Set.uIcc t s,
      HasDerivAt (fun u : ℝ => (1 / b) * Real.exp (b * (u - t)))
        (Real.exp (b * (u - t))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => b * (u - t)) b u := by
      have := ((hasDerivAt_id u).sub_const t).const_mul b
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (b * (u - t)))
        (Real.exp (b * (u - t)) * b) u := by
      have hexp : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp (b * (u - t))) (b * (u - t)) :=
        Real.hasDerivAt_exp _
      exact hexp.comp u h1
    have h3 := h2.const_mul (1 / b)
    convert h3 using 1
    field_simp
  have hcont : Continuous (fun u : ℝ => Real.exp (b * (u - t))) := by fun_prop
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (b * (u - t))) volume t s :=
    hcont.intervalIntegrable t s
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  have htt : b * (t - t) = 0 := by ring
  simp only [htt, Real.exp_zero, mul_one]
  field_simp

/-- Bound on a composition integral from a column `L¹` bound and a sup bound. -/
lemma m4_comp_abs_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {G H : Phase → ℝ} (hGc : Continuous G) (hHc : Continuous H)
    {CG CH CG' : ℝ} (hCG0 : 0 ≤ CG) (hCH0 : 0 ≤ CH)
    (hGb : ∀ w, |G w| ≤ CG') (hcol : ∫ w, |G w| ∂μ ≤ CG)
    (hHb : ∀ w, |H w| ≤ CH) :
    |∫ w, G w * H w ∂μ| ≤ CG * CH := by
  have hGint : Integrable (fun w => |G w|) μ :=
    Integrable.of_bound hGc.abs.aestronglyMeasurable CG' (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_abs]; exact hGb w)
  have hGHint : Integrable (fun w => |G w * H w|) μ := by
    refine Integrable.of_bound (hGc.mul hHc).abs.aestronglyMeasurable (CG' * CH) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_mul (hGb w) (hHb w) (abs_nonneg _) (le_trans (abs_nonneg _) (hGb w))
  have h1 : |∫ w, G w * H w ∂μ| ≤ ∫ w, |G w * H w| ∂μ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have h2 : ∫ w, |G w * H w| ∂μ ≤ ∫ w, |G w| * CH ∂μ := by
    refine integral_mono_ae hGHint (hGint.mul_const CH) (ae_of_all _ fun w => ?_)
    show |G w * H w| ≤ |G w| * CH
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hHb w) (abs_nonneg _)
  rw [integral_mul_const] at h2
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hcol hCH0))

/-- Pointwise bound on the symmetrised kernel integrand
`bi_Gk μ Kx Q u + (Kx u + Kx uᵀ)` from the column `L¹` bound of `Kx` and an
exponentially weighted sup bound on `Q`. -/
lemma m4_bi_Gk_add_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx Q : ℝ → Phase → Phase → ℝ}
    {T0 t Csup CR CH bcoef : ℝ}
    (hCsup0 : 0 ≤ Csup) (hCR0 : 0 ≤ CR) (hCH0 : 0 ≤ CH)
    (hbcoef : bcoef = 2 * CR)
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.1 q.2.2)
    (hQc : Continuous fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)
    (hKb : ∀ r z z', |Kx r z z'| ≤ Csup)
    (hcol : ∀ u ∈ Set.Icc 0 T0, ∀ z0 : Phase, ∫ w, |Kx u w z0| ∂μ ≤ CR)
    (hQdom : ∀ u ∈ Set.Icc 0 T0, ∀ z0 z1,
      |Q u z0 z1| ≤ CH * Real.exp (bcoef * |u - t|))
    {u : ℝ} (hu : u ∈ Set.Icc 0 T0) (z0 z1 : Phase) :
    |bi_Gk μ Kx Q u z0 z1 + (Kx u z0 z1 + Kx u z1 z0)| ≤
      bcoef * CH * Real.exp (bcoef * |u - t|) := by
  have hKslice : ∀ z : Phase, Continuous fun w : Phase => Kx u w z := fun z =>
    hKc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hQslice : ∀ z : Phase, Continuous fun w : Phase => Q u w z := fun z =>
    hQc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hQslice' : ∀ z : Phase, Continuous fun w : Phase => Q u z w := fun z =>
    hQc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hexp0 : 0 ≤ Real.exp (bcoef * |u - t|) := (Real.exp_pos _).le
  have hCHexp : 0 ≤ CH * Real.exp (bcoef * |u - t|) := mul_nonneg hCH0 hexp0
  have hcomp1 : |kernelComposition μ (transposedKernel (Kx u)) (Q u) z0 z1| ≤
      CR * (CH * Real.exp (bcoef * |u - t|)) := by
    have hc1 := m4_comp_abs_le (μ := μ)
      (G := fun w : Phase => Kx u w z0) (H := fun w : Phase => Q u w z1)
      (hKslice z0) (hQslice z1)
      (CG := CR) (CH := CH * Real.exp (bcoef * |u - t|)) (CG' := Csup)
      hCR0 hCHexp (fun w => hKb u w z0) (hcol u hu z0) (fun w => hQdom u hu w z1)
    simpa [kernelComposition, transposedKernel] using hc1
  have hcomp2 : |kernelComposition μ (Q u) (Kx u) z0 z1| ≤
      CR * (CH * Real.exp (bcoef * |u - t|)) := by
    have hc2 := m4_comp_abs_le (μ := μ)
      (G := fun w : Phase => Kx u w z1) (H := fun w : Phase => Q u z0 w)
      (hKslice z1) (hQslice' z0)
      (CG := CR) (CH := CH * Real.exp (bcoef * |u - t|)) (CG' := Csup)
      hCR0 hCHexp (fun w => hKb u w z1) (hcol u hu z1) (fun w => hQdom u hu z0 w)
    have hcomm : kernelComposition μ (Q u) (Kx u) z0 z1 =
        ∫ w : Phase, Kx u w z1 * Q u z0 w ∂μ := by
      simp only [kernelComposition]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [hcomm]
    exact hc2
  have hsplit : bi_Gk μ Kx Q u z0 z1 + (Kx u z0 z1 + Kx u z1 z0) =
      kernelComposition μ (transposedKernel (Kx u)) (Q u) z0 z1 +
        kernelComposition μ (Q u) (Kx u) z0 z1 := by
    simp only [bi_Gk, transposedKernel]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add hcomp1 hcomp2).trans ?_
  rw [hbcoef]
  exact le_of_eq (by ring)

/-- **Abstract Grönwall step.**  If a kernel family `Pk` satisfies the weak
backward identity `Pk t - Pk s = ∫_s^t bi_Gk μ Kx Pk` with `Pk t = 0`, if
`Kx` has a uniform sup bound and a column `L¹` bound `CR`, and if the
symmetrised time integral of `Kx` is bounded by `BH1 / R`, then `Pk s` is
bounded by `(BH1 / R) exp(4 CR T0)` on the whole interval `[0,T0]`. -/
lemma m4_gronwall_sup_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx Pk : ℝ → Phase → Phase → ℝ}
    {T0 t R BH1 CR Csup CP : ℝ}
    (hR : 0 < R) (hCR0 : 0 ≤ CR) (hBH10 : 0 ≤ BH1)
    (hCsup0 : 0 ≤ Csup) (hCP0 : 0 ≤ CP)
    (ht : t ∈ Set.Icc 0 T0)
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.1 q.2.2)
    (hPkcont : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    (hKb : ∀ r z z', |Kx r z z'| ≤ Csup)
    (hcol : ∀ u ∈ Set.Icc 0 T0, ∀ z0 : Phase, ∫ w, |Kx u w z0| ∂μ ≤ CR)
    (hPb : ∀ r z z', |Pk r z z'| ≤ CP)
    (hself : ∀ z z', Pk t z z' = 0)
    (hcore : ∀ s ∈ Set.Icc 0 T0, ∀ z z',
      Pk t z z' - Pk s z z' = ∫ u in s..t, bi_Gk μ Kx Pk u z z')
    (hH1 : ∀ s ∈ Set.Icc 0 T0, ∀ z z',
      |∫ u in s..t, (Kx u z z' + Kx u z' z)| ≤ BH1 / R) :
    ∀ s ∈ Set.Icc 0 T0, ∀ z z',
      |Pk s z z'| ≤ (BH1 * Real.exp (4 * CR * T0)) / R := by
  classical
  set bcoef : ℝ := 2 * CR with hbcoefdef
  have hbcoef0 : 0 ≤ bcoef := by positivity
  set Aconst : ℝ := BH1 / R with hAconstdef
  have hAconst0 : 0 ≤ Aconst := div_nonneg hBH10 hR.le
  let Sset : Set ℝ := { x : ℝ | ∃ s ∈ Set.Icc 0 T0, ∃ z0 z1 : Phase,
      x = Real.exp (-(bcoef * |s - t|)) * |Pk s z0 z1| }
  have hSbdd : BddAbove Sset := by
    refine ⟨CP, ?_⟩
    rintro x ⟨s0, hs0, z0, z1, rfl⟩
    have hexp : Real.exp (-(bcoef * |s0 - t|)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [abs_nonneg (s0 - t), hbcoef0]
    have hpp := hPb s0 z0 z1
    have hexp0 : 0 ≤ Real.exp (-(bcoef * |s0 - t|)) := (Real.exp_pos _).le
    have := mul_le_mul hexp hpp (abs_nonneg _) (by linarith [hCP0])
    simpa [hCP0] using this
  have hSne0 : (0 : ℝ) ∈ Sset := by
    refine ⟨t, ht, (0 : Phase), (0 : Phase), ?_⟩
    simp [hself]
  have hSne : Sset.Nonempty := ⟨0, hSne0⟩
  set Kval : ℝ := sSup Sset with hKvaldef
  have hKval0 : 0 ≤ Kval := le_csSup hSbdd hSne0
  have hKdom : ∀ u ∈ Set.Icc 0 T0, ∀ w w' : Phase,
      |Pk u w w'| ≤ Kval * Real.exp (bcoef * |u - t|) := by
    intro u hu w w'
    have hmem : Real.exp (-(bcoef * |u - t|)) * |Pk u w w'| ∈ Sset :=
      ⟨u, hu, w, w', rfl⟩
    have h1 : Real.exp (-(bcoef * |u - t|)) * |Pk u w w'| ≤ Kval := le_csSup hSbdd hmem
    have hexp : 0 < Real.exp (bcoef * |u - t|) := Real.exp_pos _
    have h2 := mul_le_mul_of_nonneg_left h1 hexp.le
    have h3 : Real.exp (bcoef * |u - t|) *
        (Real.exp (-(bcoef * |u - t|)) * |Pk u w w'|) = |Pk u w w'| := by
      rw [← mul_assoc, ← Real.exp_add]
      have hzero : bcoef * |u - t| + -(bcoef * |u - t|) = 0 := by ring
      rw [hzero, Real.exp_zero, one_mul]
    rw [h3] at h2
    rw [mul_comm Kval]
    exact h2
  have hcomp_le : ∀ u ∈ Set.Icc 0 T0, ∀ z0 z1 : Phase,
      |bi_Gk μ Kx Pk u z0 z1 + (Kx u z0 z1 + Kx u z1 z0)| ≤
        bcoef * Kval * Real.exp (bcoef * |u - t|) := by
    intro u hu z0 z1
    exact m4_bi_Gk_add_bound (μ := μ) (Kx := Kx) (Q := Pk) (T0 := T0) (t := t)
      (Csup := Csup) (CR := CR) (CH := Kval) (bcoef := bcoef)
      hCsup0 hCR0 hKval0 hbcoefdef hKc hPkcont hKb hcol hKdom hu z0 z1
  have hcontB : ∀ z0 z1 : Phase,
      Continuous (fun u : ℝ => Kx u z0 z1 + Kx u z1 z0) := fun z0 z1 => by
    have h1 : Continuous (fun u : ℝ => Kx u z0 z1) :=
      hKc.comp (by fun_prop : Continuous fun u : ℝ => ((u, (z0, z1)) : ℝ × (Phase × Phase)))
    have h2 : Continuous (fun u : ℝ => Kx u z1 z0) :=
      hKc.comp (by fun_prop : Continuous fun u : ℝ => ((u, (z1, z0)) : ℝ × (Phase × Phase)))
    exact h1.add h2
  have hcontG : ∀ z0 z1 : Phase,
      Continuous (fun u : ℝ => bi_Gk μ Kx Pk u z0 z1) := fun z0 z1 => by
    have h := bi_Gk_cont (μ := μ) (Kc := Kx) (Pk := Pk) hKc hKb hPkcont hPb
    exact h.comp (by fun_prop : Continuous fun u : ℝ => ((u, (z0, z1)) : ℝ × (Phase × Phase)))
  have hPk_sup_bound : ∀ s0 ∈ Set.Icc 0 T0, ∀ z0 z1 : Phase,
      |Pk s0 z0 z1| ≤ BH1 / R + Kval * (Real.exp (bcoef * |s0 - t|) - 1) := by
    intro s0 hs0 z0 z1
    have hcB := hcontB z0 z1
    have hcC : Continuous (fun u : ℝ => bi_Gk μ Kx Pk u z0 z1 +
        (Kx u z0 z1 + Kx u z1 z0)) := (hcontG z0 z1).add hcB
    have hcE : Continuous (fun u : ℝ => Real.exp (bcoef * |u - t|)) := by fun_prop
    by_cases hle : s0 ≤ t
    · have hcore_s := hcore s0 hs0 z0 z1
      have hself' := hself z0 z1
      have hintB : IntervalIntegrable (fun u : ℝ => Kx u z0 z1 + Kx u z1 z0)
          volume s0 t := hcB.intervalIntegrable s0 t
      have hCint : IntervalIntegrable (fun u : ℝ => bi_Gk μ Kx Pk u z0 z1 +
          (Kx u z0 z1 + Kx u z1 z0)) volume s0 t := hcC.intervalIntegrable s0 t
      have hsplitint : ∫ u in s0..t, bi_Gk μ Kx Pk u z0 z1 =
          -(∫ u in s0..t, (Kx u z0 z1 + Kx u z1 z0))
            + ∫ u in s0..t, (bi_Gk μ Kx Pk u z0 z1 +
                (Kx u z0 z1 + Kx u z1 z0)) := by
        calc ∫ u in s0..t, bi_Gk μ Kx Pk u z0 z1
            = ∫ u in s0..t, (-(Kx u z0 z1 + Kx u z1 z0)) +
                (bi_Gk μ Kx Pk u z0 z1 + (Kx u z0 z1 + Kx u z1 z0)) := by
              apply intervalIntegral.integral_congr
              intro u _; ring
          _ = (∫ u in s0..t, (-(Kx u z0 z1 + Kx u z1 z0))) +
                ∫ u in s0..t, (bi_Gk μ Kx Pk u z0 z1 +
                  (Kx u z0 z1 + Kx u z1 z0)) :=
              intervalIntegral.integral_add hintB.neg hCint
          _ = -(∫ u in s0..t, (Kx u z0 z1 + Kx u z1 z0)) +
                ∫ u in s0..t, (bi_Gk μ Kx Pk u z0 z1 +
                  (Kx u z0 z1 + Kx u z1 z0)) := by
              rw [intervalIntegral.integral_neg]
      have hPkexpr : Pk s0 z0 z1 =
          (∫ u in s0..t, (Kx u z0 z1 + Kx u z1 z0))
            - (∫ u in s0..t, (bi_Gk μ Kx Pk u z0 z1 +
                (Kx u z0 z1 + Kx u z1 z0))) := by
        have h1' : Pk s0 z0 z1 = -∫ u in s0..t, bi_Gk μ Kx Pk u z0 z1 := by
          rw [hself'] at hcore_s
          linarith
        rw [h1', hsplitint]
        ring
      have hBbound : |∫ u in s0..t, (Kx u z0 z1 + Kx u z1 z0)| ≤ BH1 / R :=
        hH1 s0 hs0 z0 z1
      have hCbound : |∫ u in s0..t, (bi_Gk μ Kx Pk u z0 z1 +
            (Kx u z0 z1 + Kx u z1 z0))| ≤
          ∫ u in s0..t, bcoef * Kval * Real.exp (bcoef * |u - t|) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
        refine intervalIntegral.integral_mono_on hle (hcC.intervalIntegrable s0 t).abs
          ((hcE.const_mul (bcoef * Kval)).intervalIntegrable s0 t) (fun u hu => ?_)
        exact hcomp_le u ⟨le_trans hs0.1 hu.1, le_trans hu.2 ht.2⟩ z0 z1
      have hexpint : ∫ u in s0..t, bcoef * Kval * Real.exp (bcoef * |u - t|) =
          Kval * (Real.exp (bcoef * |s0 - t|) - 1) := by
        have hcongr : ∫ u in s0..t, bcoef * Kval * Real.exp (bcoef * |u - t|)
            = ∫ u in s0..t, bcoef * Kval * Real.exp (bcoef * (t - u)) := by
          refine intervalIntegral.integral_congr (fun u hu => ?_)
          rw [Set.uIcc_of_le hle] at hu
          have htu : |u - t| = t - u := by
            rw [abs_of_nonpos (show u - t ≤ 0 by linarith [hu.2])]; ring
          rw [htu]
        rw [hcongr, intervalIntegral.integral_const_mul]
        have hthis := m4_exp_integral_right (b := bcoef) (s := s0) (t := t) hle
        have habs : |s0 - t| = t - s0 := by
          rw [abs_of_nonpos (show s0 - t ≤ 0 by linarith)]; ring
        calc bcoef * Kval * ∫ u in s0..t, Real.exp (bcoef * (t - u))
            = Kval * (bcoef * ∫ u in s0..t, Real.exp (bcoef * (t - u))) := by ring
          _ = Kval * (Real.exp (bcoef * (t - s0)) - 1) := by rw [hthis]
          _ = Kval * (Real.exp (bcoef * |s0 - t|) - 1) := by rw [habs]
      have htri : |Pk s0 z0 z1| ≤
          |∫ u in s0..t, (Kx u z0 z1 + Kx u z1 z0)| +
            |∫ u in s0..t, (bi_Gk μ Kx Pk u z0 z1 +
              (Kx u z0 z1 + Kx u z1 z0))| := by
        rw [hPkexpr]
        exact abs_sub _ _
      rw [hexpint] at hCbound
      linarith [htri, hBbound, hCbound]
    · have hle' : t ≤ s0 := le_of_lt (not_le.mp hle)
      have hcore_s := hcore s0 hs0 z0 z1
      have hself' := hself z0 z1
      have hsymm : ∫ u in s0..t, bi_Gk μ Kx Pk u z0 z1 =
          -∫ u in t..s0, bi_Gk μ Kx Pk u z0 z1 :=
        intervalIntegral.integral_symm t s0
      have hintB : IntervalIntegrable (fun u : ℝ => Kx u z0 z1 + Kx u z1 z0)
          volume t s0 := hcB.intervalIntegrable t s0
      have hCint : IntervalIntegrable (fun u : ℝ => bi_Gk μ Kx Pk u z0 z1 +
          (Kx u z0 z1 + Kx u z1 z0)) volume t s0 := hcC.intervalIntegrable t s0
      have hsplitint : ∫ u in t..s0, bi_Gk μ Kx Pk u z0 z1 =
          -(∫ u in t..s0, (Kx u z0 z1 + Kx u z1 z0))
            + ∫ u in t..s0, (bi_Gk μ Kx Pk u z0 z1 +
                (Kx u z0 z1 + Kx u z1 z0)) := by
        calc ∫ u in t..s0, bi_Gk μ Kx Pk u z0 z1
            = ∫ u in t..s0, (-(Kx u z0 z1 + Kx u z1 z0)) +
                (bi_Gk μ Kx Pk u z0 z1 + (Kx u z0 z1 + Kx u z1 z0)) := by
              apply intervalIntegral.integral_congr
              intro u _; ring
          _ = (∫ u in t..s0, (-(Kx u z0 z1 + Kx u z1 z0))) +
                ∫ u in t..s0, (bi_Gk μ Kx Pk u z0 z1 +
                  (Kx u z0 z1 + Kx u z1 z0)) :=
              intervalIntegral.integral_add hintB.neg hCint
          _ = -(∫ u in t..s0, (Kx u z0 z1 + Kx u z1 z0)) +
                ∫ u in t..s0, (bi_Gk μ Kx Pk u z0 z1 +
                  (Kx u z0 z1 + Kx u z1 z0)) := by
              rw [intervalIntegral.integral_neg]
      have hPkexpr : Pk s0 z0 z1 =
          -(∫ u in t..s0, (Kx u z0 z1 + Kx u z1 z0))
            + (∫ u in t..s0, (bi_Gk μ Kx Pk u z0 z1 +
                (Kx u z0 z1 + Kx u z1 z0))) := by
        have h1' : Pk s0 z0 z1 = ∫ u in t..s0, bi_Gk μ Kx Pk u z0 z1 := by
          rw [hself'] at hcore_s
          rw [hsymm] at hcore_s
          linarith
        rw [h1', hsplitint]
      have hBbound : |∫ u in t..s0, (Kx u z0 z1 + Kx u z1 z0)| ≤ BH1 / R := by
        rw [intervalIntegral.integral_symm s0 t, abs_neg]
        exact hH1 s0 hs0 z0 z1
      have hCbound : |∫ u in t..s0, (bi_Gk μ Kx Pk u z0 z1 +
            (Kx u z0 z1 + Kx u z1 z0))| ≤
          ∫ u in t..s0, bcoef * Kval * Real.exp (bcoef * |u - t|) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hle').trans ?_
        refine intervalIntegral.integral_mono_on hle' (hcC.intervalIntegrable t s0).abs
          ((hcE.const_mul (bcoef * Kval)).intervalIntegrable t s0) (fun u hu => ?_)
        exact hcomp_le u ⟨le_trans ht.1 hu.1, le_trans hu.2 hs0.2⟩ z0 z1
      have hexpint : ∫ u in t..s0, bcoef * Kval * Real.exp (bcoef * |u - t|) =
          Kval * (Real.exp (bcoef * |s0 - t|) - 1) := by
        have hcongr : ∫ u in t..s0, bcoef * Kval * Real.exp (bcoef * |u - t|)
            = ∫ u in t..s0, bcoef * Kval * Real.exp (bcoef * (u - t)) := by
          refine intervalIntegral.integral_congr (fun u hu => ?_)
          rw [Set.uIcc_of_le hle'] at hu
          have htu : |u - t| = u - t := by
            rw [abs_of_nonneg (show 0 ≤ u - t by linarith [hu.1])]
          rw [htu]
        rw [hcongr, intervalIntegral.integral_const_mul]
        have hthis := m4_exp_integral_left (b := bcoef) (s := s0) (t := t) hle'
        have habs : |s0 - t| = s0 - t := by
          rw [abs_of_nonneg (show 0 ≤ s0 - t by linarith)]
        calc bcoef * Kval * ∫ u in t..s0, Real.exp (bcoef * (u - t))
            = Kval * (bcoef * ∫ u in t..s0, Real.exp (bcoef * (u - t))) := by ring
          _ = Kval * (Real.exp (bcoef * (s0 - t)) - 1) := by rw [hthis]
          _ = Kval * (Real.exp (bcoef * |s0 - t|) - 1) := by rw [habs]
      have htri : |Pk s0 z0 z1| ≤
          |∫ u in t..s0, (Kx u z0 z1 + Kx u z1 z0)| +
            |∫ u in t..s0, (bi_Gk μ Kx Pk u z0 z1 +
              (Kx u z0 z1 + Kx u z1 z0))| := by
        rw [hPkexpr]
        have h := abs_add_le (-(∫ u in t..s0, (Kx u z0 z1 + Kx u z1 z0)))
          (∫ u in t..s0, (bi_Gk μ Kx Pk u z0 z1 +
              (Kx u z0 z1 + Kx u z1 z0)))
        rwa [abs_neg] at h
      rw [hexpint] at hCbound
      linarith [htri, hBbound, hCbound]
  have hKval_le : Kval ≤ Aconst + Kval * (1 - Real.exp (-(bcoef * T0))) := by
    refine csSup_le hSne ?_
    rintro x ⟨s0, hs0, z0, z1, rfl⟩
    have h1 := hPk_sup_bound s0 hs0 z0 z1
    have hst0 : |s0 - t| ≤ T0 := by
      rw [abs_le]
      constructor <;> linarith [hs0.1, hs0.2, ht.1, ht.2]
    have hexp_ge : Real.exp (-(bcoef * T0)) ≤ Real.exp (-(bcoef * |s0 - t|)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hst0, hbcoef0]
    have hexp_le1 : Real.exp (-(bcoef * |s0 - t|)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [abs_nonneg (s0 - t), hbcoef0]
    have hexp0 : 0 ≤ Real.exp (-(bcoef * |s0 - t|)) := (Real.exp_pos _).le
    have hmul : Real.exp (-(bcoef * |s0 - t|)) * Real.exp (bcoef * |s0 - t|) = 1 := by
      rw [← Real.exp_add]
      have hz : -(bcoef * |s0 - t|) + bcoef * |s0 - t| = 0 := by ring
      rw [hz, Real.exp_zero]
    have hright : Real.exp (-(bcoef * |s0 - t|)) *
        (Aconst + Kval * (Real.exp (bcoef * |s0 - t|) - 1)) ≤
        Aconst + Kval * (1 - Real.exp (-(bcoef * T0))) := by
      have hA : Real.exp (-(bcoef * |s0 - t|)) * Aconst ≤ Aconst := by
        nlinarith [hAconst0, hexp_le1, hexp0]
      have hK : Real.exp (-(bcoef * |s0 - t|)) *
          (Kval * (Real.exp (bcoef * |s0 - t|) - 1)) =
          Kval - Kval * Real.exp (-(bcoef * |s0 - t|)) := by
        have he : Real.exp (-(bcoef * |s0 - t|)) *
            (Kval * (Real.exp (bcoef * |s0 - t|) - 1))
            = Kval * (Real.exp (-(bcoef * |s0 - t|)) * Real.exp (bcoef * |s0 - t|))
              - Kval * Real.exp (-(bcoef * |s0 - t|)) := by ring
        rw [he, hmul]; ring
      have h3 : Kval * Real.exp (-(bcoef * T0)) ≤
          Kval * Real.exp (-(bcoef * |s0 - t|)) :=
        mul_le_mul_of_nonneg_left hexp_ge hKval0
      calc Real.exp (-(bcoef * |s0 - t|)) *
            (Aconst + Kval * (Real.exp (bcoef * |s0 - t|) - 1))
          = Real.exp (-(bcoef * |s0 - t|)) * Aconst +
              Real.exp (-(bcoef * |s0 - t|)) *
                (Kval * (Real.exp (bcoef * |s0 - t|) - 1)) := by ring
        _ ≤ Aconst + (Kval - Kval * Real.exp (-(bcoef * |s0 - t|))) := by
            rw [hK]; exact add_le_add hA le_rfl
        _ = Aconst + Kval * (1 - Real.exp (-(bcoef * |s0 - t|))) := by ring
        _ ≤ Aconst + Kval * (1 - Real.exp (-(bcoef * T0))) := by nlinarith [h3]
    have hprod : Real.exp (-(bcoef * |s0 - t|)) * |Pk s0 z0 z1| ≤
        Real.exp (-(bcoef * |s0 - t|)) *
          (Aconst + Kval * (Real.exp (bcoef * |s0 - t|) - 1)) :=
      mul_le_mul_of_nonneg_left h1 hexp0
    exact hprod.trans hright
  have hKval_final : Kval ≤ Aconst * Real.exp (bcoef * T0) := by
    have hEpos : 0 < Real.exp (-(bcoef * T0)) := Real.exp_pos _
    have h2 : Kval * Real.exp (-(bcoef * T0)) ≤ Aconst := by
      have hlin : Kval * (1 - Real.exp (-(bcoef * T0))) =
          Kval - Kval * Real.exp (-(bcoef * T0)) := by ring
      linarith [hKval_le, hlin]
    have hEmul : Real.exp (-(bcoef * T0)) * Real.exp (bcoef * T0) = 1 := by
      rw [← Real.exp_add]
      have hz : -(bcoef * T0) + bcoef * T0 = 0 := by ring
      rw [hz, Real.exp_zero]
    calc Kval = (Kval * Real.exp (-(bcoef * T0))) * Real.exp (bcoef * T0) := by
          rw [mul_assoc, hEmul, mul_one]
      _ ≤ Aconst * Real.exp (bcoef * T0) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  intro s0 hs0 z0 z1
  have hmemS : Real.exp (-(bcoef * |s0 - t|)) * |Pk s0 z0 z1| ∈ Sset :=
    ⟨s0, hs0, z0, z1, rfl⟩
  have h1 : Real.exp (-(bcoef * |s0 - t|)) * |Pk s0 z0 z1| ≤ Kval := le_csSup hSbdd hmemS
  have hexp_pos : 0 < Real.exp (bcoef * |s0 - t|) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_left h1 hexp_pos.le
  have h3 : Real.exp (bcoef * |s0 - t|) *
      (Real.exp (-(bcoef * |s0 - t|)) * |Pk s0 z0 z1|) = |Pk s0 z0 z1| := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : bcoef * |s0 - t| + -(bcoef * |s0 - t|) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [h3] at h2
  have hst0 : |s0 - t| ≤ T0 := by
    rw [abs_le]
    constructor <;> linarith [hs0.1, hs0.2, ht.1, ht.2]
  have hexple : Real.exp (bcoef * |s0 - t|) ≤ Real.exp (bcoef * T0) :=
    Real.exp_le_exp.mpr (by nlinarith [hst0, hbcoef0])
  calc |Pk s0 z0 z1| ≤ Real.exp (bcoef * |s0 - t|) * Kval := h2
    _ ≤ Real.exp (bcoef * T0) * Kval := mul_le_mul_of_nonneg_right hexple hKval0
    _ = Kval * Real.exp (bcoef * T0) := by ring
    _ ≤ (Aconst * Real.exp (bcoef * T0)) * Real.exp (bcoef * T0) :=
        mul_le_mul_of_nonneg_right hKval_final (Real.exp_pos _).le
    _ = (BH1 * Real.exp (4 * CR * T0)) / R := by
        simp only [Aconst, hbcoefdef]
        have he : Real.exp (2 * CR * T0) * Real.exp (2 * CR * T0) =
            Real.exp (4 * CR * T0) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc BH1 / R * Real.exp (2 * CR * T0) * Real.exp (2 * CR * T0)
            = BH1 * (Real.exp (2 * CR * T0) * Real.exp (2 * CR * T0)) / R := by ring
          _ = BH1 * Real.exp (4 * CR * T0) / R := by rw [he]

/-- **Full-range `C/d_N` bound for the canonical kernel `m6CanonP`.** -/
theorem m4_canonP_bounded_all {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        |m6CanonP hb hΦ N s t z z'| ≤ C / softCutoffScale σ N := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hσ0 : 0 < σ := hb.hσ0
  have hΦf : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨C₁, hC10, hC1⟩ := m4_Kx_bound hf hΦf hT0 hχ
  obtain ⟨CR, hCR0, hCR⟩ := m4_Kx_rowcol hf hΦf hT0 hχ
  obtain ⟨BH1, hBH10, hH1⟩ := m4_H1 hb hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hmeas0 : Measurable (f 0) :=
    (hf.regularity.slice_contDiff 0 ⟨le_rfl, hT0.le⟩).continuous.measurable
  haveI hopen : (vlasovMeasure f 0).IsOpenPosMeasure :=
    be_openPos_of_pos hmeas0 hf.positive
  refine ⟨BH1 * Real.exp (4 * CR * T0), by positivity, fun N hN s hs t ht z z' => ?_⟩
  set R : ℝ := softCutoffScale σ N with hRdef
  have hR : 0 < R := by
    rw [hRdef]; exact softCutoffScale_pos (σ := σ) (by omega)
  have hR1 : R ≤ 1 := by
    rw [hRdef]
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; exact le_of_eq (softCutoffScale_one σ)
    · exact le_of_lt (softCutoffScale_lt_one hσ0 h)
  let Kx : ℝ → Phase → Phase → ℝ := fun r z0 z1 =>
    regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z0 z1
  have hK : WKernel (vlasovMeasure f 0) Kx :=
    m6W (R := R) hf hΦf hT0 hχ hR
  have hKrep : ∀ r, RepresentsIntegralOperator (Kx r) (m6TX hb hΦ N r) :=
    m6TX_rep hb hΦ hN
  have hTc : Continuous (m6TX hb hΦ N) := m6TX_cont hb hΦ hN
  obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN
  have hKc : Continuous (fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.1 q.2.2) := hK.cont
  have hKb : ∀ r z0 z1, |Kx r z0 z1| ≤ C₁ / R ^ 2 := by
    intro r z0 z1
    exact hC1 R hR hR1 (kpProj 0 T0 r)
      ⟨(kpProj_mem hT0.le r).1, (kpProj_mem hT0.le r).2⟩ z0 z1
  have hKslice : ∀ r z0, Continuous (fun w : Phase => Kx r w z0) := fun r z0 =>
    kp_cont_sliceL hK r z0
  have hcol_int : ∀ u ∈ Set.Icc 0 T0, ∀ z0 : Phase,
      ∫ w : Phase, |Kx u w z0| ∂(vlasovMeasure f 0) ≤ CR := by
    intro u hu z0
    have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
      ⟨(kpProj_mem hT0.le u).1, (kpProj_mem hT0.le u).2⟩
    have hlin := (hCR R hR (kpProj 0 T0 u) hmem).2 z0
    exact m4_abs_integral_le_of_lintegral (hKslice u z0) hCR0 hlin
  let Pk : ℝ → Phase → Phase → ℝ := fun r z0 z1 =>
    kp10P hK (m6TX hb hΦ N) (kpProj 0 T0 r) t z0 z1
  let Pc : ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) := fun r =>
    bi_Pg (m6TX hb hΦ N) t (kpProj 0 T0 r)
  have hPkcont : Continuous (fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2) := by
    have hj := kp10_joint_cont hK hTc hM
    have hmap : Continuous (fun q : ℝ × (Phase × Phase) =>
        ((kpProj 0 T0 q.1, t), q.2)) :=
      (((kpProj_continuous 0 T0).comp continuous_fst).prodMk continuous_const).prodMk
        continuous_snd
    have hcomp := hj.comp hmap
    have hcongr : (fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
        = fun q : ℝ × (Phase × Phase) =>
            kp10P hK (m6TX hb hΦ N) (kpProj 0 T0 q.1) t q.2.1 q.2.2 := rfl
    rw [hcongr]
    exact hcomp
  have hPc_cont : Continuous Pc := by
    have hPgc : Continuous (fun u : ℝ => bi_Pg (m6TX hb hΦ N) t u) := by
      have hV : Continuous fun u => pr_U (m6TX hb hΦ N) t u :=
        (kp_pr_U_cont hTc hM).comp (continuous_const.prodMk continuous_id)
      have hA : Continuous fun u => (pr_U (m6TX hb hΦ N) t u)† :=
        ContinuousLinearMap.adjoint.isometry.continuous.comp hV
      unfold bi_Pg
      exact continuous_const.sub (hA.mul hV)
    exact hPgc.comp (kpProj_continuous 0 T0)
  have hPrep : ∀ r, RepresentsIntegralOperator (Pk r) (Pc r) := by
    intro r
    have h := kp10_represents hK hTc hM hKrep (kpProj 0 T0 r) t
    have hop : P_R (fun a b => pr_U (m6TX hb hΦ N) a b) (kpProj 0 T0 r) t =
        bi_Pg (m6TX hb hΦ N) t (kpProj 0 T0 r) := by
      simp only [P_R, bi_Pg, ContinuousLinearMap.mul_def]
    change RepresentsIntegralOperator
      (kp10P hK (m6TX hb hΦ N) (kpProj 0 T0 r) t)
      (bi_Pg (m6TX hb hΦ N) t (kpProj 0 T0 r))
    rw [← hop]
    exact h
  obtain ⟨CP, hCP0, hCP⟩ := kp10_bdd_R (μ := vlasovMeasure f 0) hK hTc hM (R := T0) hT0.le
  have hPb : ∀ r z0 z1, |Pk r z0 z1| ≤ CP := by
    intro r z0 z1
    have hmem := kpProj_mem hT0.le r
    refine hCP (kpProj 0 T0 r) ⟨by linarith [hmem.1], hmem.2⟩ t
      ⟨by linarith [ht.1], ht.2⟩ z0 z1
  have hPcI : ∀ r ∈ Set.Icc 0 T0, Pc r = bi_Pg (m6TX hb hΦ N) t r := by
    intro r hr
    simp only [Pc, kpProj_of_mem hr]
  have hPk_self : ∀ z0 z1, Pk t z0 z1 = 0 := by
    intro z0 z1
    have hmem : kpProj 0 T0 t = t := kpProj_of_mem ⟨ht.1, ht.2⟩
    simp only [Pk, hmem, kp10P, kpC]
    simp
  have hcore : ∀ s0 ∈ Set.Icc 0 T0, ∀ z0 z1 : Phase,
      Pk t z0 z1 - Pk s0 z0 z1 =
        ∫ u in s0..t, bi_Gk (vlasovMeasure f 0) Kx Pk u z0 z1 := by
    intro s0 hs0 z0 z1
    have ht' : t ∈ Set.Icc (0 : ℝ) T0 := ⟨ht.1, ht.2⟩
    exact bi_core (μ := vlasovMeasure f 0) hTc hM hKc hKb hKrep hPkcont hPb
      hPc_cont hPrep hPcI (a := 0) (b := T0) (t := t) hs0 ht' z0 z1
  have hH1' : ∀ s0 ∈ Set.Icc 0 T0, ∀ z0 z1 : Phase,
      |∫ u in s0..t, (Kx u z0 z1 + Kx u z1 z0)| ≤ BH1 / R := by
    intro s0 hs0 z0 z1
    have := hH1 N hN s0 ⟨hs0.1, hs0.2⟩ t ⟨ht.1, ht.2⟩ z0 z1
    simpa [Kx, R] using this
  have hres := m4_gronwall_sup_bound (μ := vlasovMeasure f 0) (Kx := Kx) (Pk := Pk)
    (T0 := T0) (t := t) (R := R) (BH1 := BH1) (CR := CR) (Csup := C₁ / R ^ 2)
    (CP := CP) hR hCR0 hBH10 (by positivity) hCP0 ⟨ht.1, ht.2⟩ hKc hPkcont hKb
    hcol_int hPb hPk_self hcore hH1' s ⟨hs.1, hs.2⟩ z z'
  have hm6 : m6CanonP hb hΦ N s t z z' = Pk s z z' := by
    have hN0 : N ≠ 0 := by omega
    simp only [m6CanonP, Pk]
    rw [dite_eq_right hN0, kpProj_of_mem ⟨hs.1, hs.2⟩]
  rw [hm6]
  simpa [R, hRdef] using hres

end RieszChaos.ProofsB.M6
