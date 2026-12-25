module

public import RieszChaos.ProofsB.S9.MicJWeightedAux
public import RieszChaos.ProofsB.S9.MicJSpatialIntegrate
public import RieszChaos.ProofsB.S9.MicJSpatialPointwise
public import RieszChaos.ProofsB.S3.GoodBounds
public import RieszChaos.ProofsB.N2.N2Shell
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# S9 spatial shell estimate: fixed-offset estimates

Auxiliary measurability and majorant bounds for the spatial-shell part of
`MicJSpatialShellBound` (TeX 1590–1596), and the fixed-offset inner integral
bound obtained by covering relative-position space with the inner ball, a
finite dyadic family of balls, and a far tail.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Fixed-offset spatial-shell bound: covering relative-position space by the
inner ball `‖Y‖ ≤ lval`, the dyadic balls of radius
`shellA (R/2) j` (`j < shellJ (R/2) lval`), and the far tail `‖Y‖ > R`
gives the stated bound for the second-mark integral. -/
lemma micJ_spatial_inner_le
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos)
    {h0 Cw : ℝ} (hh0pos : 0 < h0) (hCw0 : 0 ≤ Cw)
    (hshl : ∀ r : ℝ, 0 < r → r ≤ h0 →
      ∀ s' ∈ Set.Icc (0 : ℝ) T, ∀ u : ℝ, 0 ≤ u → u ≤ h0 →
      ∀ (ζ' : Pos) (zi : Phase),
        ∫⁻ zj : Phase, ENNReal.ofReal
          (Set.indicator
            {zj : Phase | ‖position (flow.Φ (s' + u) s' zi) -
                position (flow.Φ (s' + u) s' zj)‖ ≤ 2 * r}
            (fun zj => ‖rieszKernel α (position zj - ζ')‖) zj)
          ∂(vlasovMeasure f s') ≤
        ENNReal.ofReal (Cw * r ^ 3 * (r + u) ^ (-2 + (row.d : ℝ))))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) (hRh0 : R ≤ h0) (hlR : lval ≤ R)
    (Kr : ℝ) (hKr0 : 0 ≤ Kr)
    (hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
      (vlasovMeasure f s))
    (hKbound : ∫ z' : Phase, ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) ≤ Kr)
    {u : ℝ} (hu0 : 0 ≤ u) (huR : u ≤ R) :
    ∫ z' : Phase,
        predictionM row N lval
          (position (independentRel flow.Φ s u z z'))
          (velocity (independentRel flow.Φ s u z z')) *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)
      ≤ 2 * Cw * lval ^ (row.d : ℝ) * (lval + u) ^ (-2 + (row.d : ℝ)) +
        (∑ j ∈ Finset.range (RieszChaos.N2.shellJ (R / 2) lval),
          16 * Cw * (RieszChaos.N2.shellA (R / 2) j) ^ (row.d : ℝ) *
            (RieszChaos.N2.shellA (R / 2) j + u) ^ (-2 + (row.d : ℝ))) +
        (1 + R ^ (-3 + (row.d : ℝ))) * Kr := by
  have hrow_d0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hrow_dhalf : (row.d : ℝ) < 1 / 2 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hrow_dlt : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_le_signH row hrow hN
    · exact signBPrime_le_signH row hrow hN
  have hl1 : lval ≤ 1 := le_trans hlR hR1
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  -- abbreviations
  let Yf : Phase → Pos := fun z' => position (independentRel flow.Φ s u z z')
  let Wf : Phase → Pos := fun z' => velocity (independentRel flow.Φ s u z z')
  let Kf : Phase → ℝ := fun z' => ‖rieszKernel α (position z' - ζ)‖
  let Mf : Phase → ℝ := fun z' =>
    predictionM row N lval (Yf z') (Wf z')
  let Ke : Phase → ENNReal := fun z' => ENNReal.ofReal (Kf z')
  let B : ℝ := R / 2
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hBle1 : B ≤ 1 := by dsimp [B]; linarith
  have h2B : 2 * B = R := by dsimp [B]; ring
  let r : ℕ → ℝ := fun j => RieszChaos.N2.shellA B j
  have hr_pos : ∀ j, 0 < r j := fun j => RieszChaos.N2.shellA_pos hBpos j
  have hr_le_R : ∀ j, r j ≤ R := by
    intro j
    have h := RieszChaos.N2.shellA_le_twoB hBpos j
    simpa [r, h2B] using h
  let J : ℕ := RieszChaos.N2.shellJ B lval
  have hJspec : RieszChaos.N2.shellA B J ≤ lval :=
    RieszChaos.N2.shellJ_spec hBpos hlpos
  have hJmin : ∀ j, j < J → lval < r j := fun j hj =>
    RieszChaos.N2.shellJ_min hBpos hlpos hj
  -- measurability
  have hYnorm_meas : Measurable (fun z' : Phase => ‖Yf z'‖) := by
    simpa [Yf] using micJ_measurable_independentRel_norm (flow := flow) s u z
  have hKmeas : Measurable Kf := by
    dsimp [Kf]
    exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      (measurable_fst.sub measurable_const)).norm
  have hKe_meas : Measurable Ke := ENNReal.measurable_ofReal.comp hKmeas
  let Ain : Set Phase := {z' : Phase | ‖Yf z'‖ ≤ lval}
  let Atail : Set Phase := {z' : Phase | R < ‖Yf z'‖}
  let Ball : ℕ → Set Phase := fun j => {z' : Phase | ‖Yf z'‖ ≤ r j}
  have hAin_meas : MeasurableSet Ain := measurableSet_le hYnorm_meas measurable_const
  have hAtail_meas : MeasurableSet Atail := measurableSet_lt measurable_const hYnorm_meas
  have hBall_meas : ∀ j, MeasurableSet (Ball j) := fun j =>
    measurableSet_le hYnorm_meas measurable_const
  -- kernel lintegral and majorant integrability
  have hKlinteq : ENNReal.ofReal (∫ z' : Phase, Kf z' ∂(vlasovMeasure f s)) =
      ∫⁻ z' : Phase, Ke z' ∂(vlasovMeasure f s) := by
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hKint
      (Eventually.of_forall fun z' => norm_nonneg _)
  have hKlin_le : ∫⁻ z' : Phase, Ke z' ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kr := by
    rw [← hKlinteq]
    exact ENNReal.ofReal_le_ofReal hKbound
  have hMKint : Integrable (fun z' : Phase => Mf z' * Kf z') (vlasovMeasure f s) := by
    simpa [Mf, Yf, Wf, Kf] using
      predictionM_mul_kernel_integrable hbase flow hframe hα row hrow hN hlpos hlh hs z ζ u
  have hM_nonneg : ∀ z' : Phase, 0 ≤ Mf z' := fun z' =>
    predictionM_nonneg row hN hlpos _ _
  have hK_nonneg : ∀ z' : Phase, 0 ≤ Kf z' := fun z' => norm_nonneg _
  -- constants and their nonnegativity
  let Cin : ℝ := 2 * lval ^ (-3 + (row.d : ℝ))
  let Csh : ℕ → ℝ := fun j => 16 * r j ^ (-3 + (row.d : ℝ))
  let Ctail : ℝ := 1 + R ^ (-3 + (row.d : ℝ))
  have hCin_nn : 0 ≤ Cin := by
    dsimp [Cin]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hlpos.le _)
  have hCsh_nn : ∀ j, 0 ≤ Csh j := fun j => by
    dsimp [Csh]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hr_pos j).le _)
  have hCtail_nn : 0 ≤ Ctail := by
    dsimp [Ctail]
    have := Real.rpow_nonneg hR0.le (-3 + (row.d : ℝ))
    linarith
  have hind_nn : ∀ (S : Set Phase) (z' : Phase),
      0 ≤ S.indicator Kf z' := fun S z' =>
    Set.indicator_nonneg (fun a _ => norm_nonneg _) z'
  -- pointwise ENNReal cover inequality
  have hEnn_point : ∀ z' : Phase, ENNReal.ofReal (Mf z' * Kf z') ≤
      ENNReal.ofReal Cin * (Ain.indicator Ke z') +
        (∑ j ∈ Finset.range J,
          ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z')) +
        ENNReal.ofReal Ctail * (Atail.indicator Ke z') := by
    intro z'
    simpa [Mf, Yf, Wf, Kf, Ke, Ain, Ball, Atail, Cin, Csh, Ctail, J, r, B]
      using micJ_spatial_enn_pointwise (flow := flow) hrow hN hlval s u z ζ hR0 hR1 hlR z'
  -- individual lintegral bounds
  have hAin_meas_ind : Measurable (Ain.indicator Ke) := hKe_meas.indicator hAin_meas
  have hAtail_meas_ind : Measurable (Atail.indicator Ke) := hKe_meas.indicator hAtail_meas
  have hBall_meas_ind : ∀ j, Measurable ((Ball j).indicator Ke) :=
    fun j => hKe_meas.indicator (hBall_meas j)
  let Lin : ENNReal := ∫⁻ z' : Phase, Ain.indicator Ke z' ∂(vlasovMeasure f s)
  let Lj : ℕ → ENNReal := fun j =>
    ∫⁻ z' : Phase, (Ball j).indicator Ke z' ∂(vlasovMeasure f s)
  let Ltail : ENNReal := ∫⁻ z' : Phase, Atail.indicator Ke z' ∂(vlasovMeasure f s)
  let Bin : ℝ := Cw * lval ^ 3 * (lval + u) ^ (-2 + (row.d : ℝ))
  let Bj : ℕ → ℝ := fun j =>
    Cw * (r j) ^ 3 * (r j + u) ^ (-2 + (row.d : ℝ))
  have hBin_nn : 0 ≤ Bin := by
    dsimp [Bin]
    have hlupos : 0 < lval + u := add_pos_of_pos_of_nonneg hlpos hu0
    exact mul_nonneg (mul_nonneg hCw0 (pow_nonneg hlpos.le 3))
      (Real.rpow_nonneg hlupos.le _)
  have hBj_nn : ∀ j, 0 ≤ Bj j := fun j => by
    dsimp [Bj]
    have hrjupos : 0 < r j + u := add_pos_of_pos_of_nonneg (hr_pos j) hu0
    exact mul_nonneg (mul_nonneg hCw0 (pow_nonneg (hr_pos j).le 3))
      (Real.rpow_nonneg hrjupos.le _)
  have hYeq : ∀ z' : Phase, Yf z' =
      position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z') := by
    intro z'; rfl
  have hLin_le : Lin ≤ ENNReal.ofReal Bin := by
    have hsh := hshl lval hlpos (le_trans hlR hRh0) s hs u hu0
      (le_trans huR hRh0) ζ z
    have hmono : Lin ≤ ∫⁻ zj : Phase, ENNReal.ofReal
        (Set.indicator
          {zj : Phase | ‖position (flow.Φ (s + u) s z) -
              position (flow.Φ (s + u) s zj)‖ ≤ 2 * lval}
          (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
        ∂(vlasovMeasure f s) := by
      refine lintegral_mono (fun z' => ?_)
      by_cases hz : z' ∈ Ain
      · have hmem : z' ∈ {zj : Phase | ‖position (flow.Φ (s + u) s z) -
            position (flow.Φ (s + u) s zj)‖ ≤ 2 * lval} := by
          have hle : ‖Yf z'‖ ≤ lval := hz
          have hEq : ‖Yf z'‖ = ‖position (flow.Φ (s + u) s z) -
              position (flow.Φ (s + u) s z')‖ := by
            rw [hYeq z']
          have h2 : lval ≤ 2 * lval := by linarith
          rw [Set.mem_ofPred_eq, ← hEq]
          exact le_trans hle h2
        rw [Set.indicator_of_mem hz Ke,
          micJ_ofReal_indicator_eq (fun zj : Phase =>
            ‖rieszKernel α (position zj - ζ)‖) z',
          Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hz Ke]
        exact zero_le
    calc Lin ≤ _ := hmono
      _ ≤ ENNReal.ofReal Bin := by
        simpa [Bin, Kf, Ke] using hsh
  have hLj_le : ∀ j, Lj j ≤
      ENNReal.ofReal (Cw * (r j) ^ 3 * (r j + u) ^ (-2 + (row.d : ℝ))) := by
    intro j
    have hsh := hshl (r j) (hr_pos j) (le_trans (hr_le_R j) hRh0)
      s hs u hu0 (le_trans huR hRh0) ζ z
    have hmono : Lj j ≤ ∫⁻ zj : Phase, ENNReal.ofReal
        (Set.indicator
          {zj : Phase | ‖position (flow.Φ (s + u) s z) -
              position (flow.Φ (s + u) s zj)‖ ≤ 2 * (r j)}
          (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
        ∂(vlasovMeasure f s) := by
      refine lintegral_mono (fun z' => ?_)
      by_cases hz : z' ∈ Ball j
      · have hle : ‖Yf z'‖ ≤ r j := hz
        have hmem : z' ∈ {zj : Phase | ‖position (flow.Φ (s + u) s z) -
            position (flow.Φ (s + u) s zj)‖ ≤ 2 * (r j)} := by
          have hEq : ‖Yf z'‖ = ‖position (flow.Φ (s + u) s z) -
              position (flow.Φ (s + u) s z')‖ := by
            rw [hYeq z']
          have h2 : r j ≤ 2 * r j := by linarith [hr_pos j]
          rw [Set.mem_ofPred_eq, ← hEq]
          exact le_trans hle h2
        rw [Set.indicator_of_mem hz Ke,
          micJ_ofReal_indicator_eq (fun zj : Phase =>
            ‖rieszKernel α (position zj - ζ)‖) z',
          Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hz Ke]
        exact zero_le
    calc Lj j ≤ _ := hmono
      _ ≤ ENNReal.ofReal (Cw * (r j) ^ 3 * (r j + u) ^ (-2 + (row.d : ℝ))) := by
        simpa [Kf, Ke] using hsh
  have hLtail_le : Ltail ≤ ENNReal.ofReal Kr := by
    have hmono : Ltail ≤ ∫⁻ z' : Phase, Ke z' ∂(vlasovMeasure f s) := by
      refine lintegral_mono (fun z' => ?_)
      by_cases hz : z' ∈ Atail
      · rw [Set.indicator_of_mem hz Ke]
      · rw [Set.indicator_of_notMem hz]; exact zero_le
    exact le_trans hmono hKlin_le
  -- lintegral of the pointwise bound
  have hfIn_meas : Measurable (fun z' : Phase =>
      ENNReal.ofReal Cin * (Ain.indicator Ke z')) :=
    hAin_meas_ind.const_mul _
  have hfSum_meas : Measurable (fun z' : Phase =>
      ∑ j ∈ Finset.range J,
        ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z')) :=
    Finset.measurable_sum _ (fun j _ => (hBall_meas_ind j).const_mul _)
  have hfTail_meas : Measurable (fun z' : Phase =>
      ENNReal.ofReal Ctail * (Atail.indicator Ke z')) :=
    hAtail_meas_ind.const_mul _
  have hlin_integral_eq :
      ∫⁻ z' : Phase, (ENNReal.ofReal Cin * (Ain.indicator Ke z') +
          (∑ j ∈ Finset.range J,
            ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z')) +
          ENNReal.ofReal Ctail * (Atail.indicator Ke z'))
        ∂(vlasovMeasure f s) =
      ENNReal.ofReal Cin * Lin +
        (∑ j ∈ Finset.range J, ENNReal.ofReal (Csh j) * Lj j) +
        ENNReal.ofReal Ctail * Ltail := by
    rw [lintegral_add_right _ hfTail_meas]
    rw [lintegral_add_left hfIn_meas
      (fun z' => ∑ j ∈ Finset.range J,
        ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z'))]
    rw [lintegral_finsetSum _ (fun j _ => (hBall_meas_ind j).const_mul _)]
    have hsum_lint : ∀ j : ℕ,
        ∫⁻ z' : Phase, ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z')
          ∂(vlasovMeasure f s) =
        ENNReal.ofReal (Csh j) * Lj j := fun j =>
      lintegral_const_mul _ (hBall_meas_ind j)
    simp_rw [hsum_lint]
    rw [lintegral_const_mul _ hAin_meas_ind, lintegral_const_mul _ hAtail_meas_ind]
  have hlin_le_sum :
      ∫⁻ z' : Phase, ENNReal.ofReal (Mf z' * Kf z') ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal Cin * ENNReal.ofReal Bin +
          (∑ j ∈ Finset.range J, ENNReal.ofReal (Csh j) * ENNReal.ofReal (Bj j)) +
          ENNReal.ofReal Ctail * ENNReal.ofReal Kr := by
    calc
      ∫⁻ z' : Phase, ENNReal.ofReal (Mf z' * Kf z') ∂(vlasovMeasure f s)
        ≤ ∫⁻ z' : Phase, (ENNReal.ofReal Cin * (Ain.indicator Ke z') +
            (∑ j ∈ Finset.range J,
              ENNReal.ofReal (Csh j) * ((Ball j).indicator Ke z')) +
            ENNReal.ofReal Ctail * (Atail.indicator Ke z'))
          ∂(vlasovMeasure f s) := lintegral_mono hEnn_point
      _ = ENNReal.ofReal Cin * Lin +
            (∑ j ∈ Finset.range J, ENNReal.ofReal (Csh j) * Lj j) +
            ENNReal.ofReal Ctail * Ltail := hlin_integral_eq
      _ ≤ ENNReal.ofReal Cin * ENNReal.ofReal Bin +
            (∑ j ∈ Finset.range J, ENNReal.ofReal (Csh j) * ENNReal.ofReal (Bj j)) +
            ENNReal.ofReal Ctail * ENNReal.ofReal Kr := by
        have h1 : ENNReal.ofReal Cin * Lin ≤
            ENNReal.ofReal Cin * ENNReal.ofReal Bin :=
          mul_le_mul_of_nonneg_left hLin_le (zero_le)
        have h2 : (∑ j ∈ Finset.range J, ENNReal.ofReal (Csh j) * Lj j) ≤
            ∑ j ∈ Finset.range J, ENNReal.ofReal (Csh j) * ENNReal.ofReal (Bj j) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hLj_le j) (zero_le))
        have h3 : ENNReal.ofReal Ctail * Ltail ≤
            ENNReal.ofReal Ctail * ENNReal.ofReal Kr :=
          mul_le_mul_of_nonneg_left hLtail_le (zero_le)
        exact add_le_add (add_le_add h1 h2) h3
  -- assemble the final real bound
  let BigReal : ℝ := Cin * Bin +
    (∑ j ∈ Finset.range J, Csh j * Bj j) + Ctail * Kr
  have hBig_nn : 0 ≤ BigReal := by
    dsimp [BigReal]
    exact add_nonneg (add_nonneg (mul_nonneg hCin_nn hBin_nn)
      (Finset.sum_nonneg (fun j _ => mul_nonneg (hCsh_nn j) (hBj_nn j))))
      (mul_nonneg hCtail_nn hKr0)
  have hof_big : ENNReal.ofReal BigReal =
      ENNReal.ofReal Cin * ENNReal.ofReal Bin +
        (∑ j ∈ Finset.range J,
          ENNReal.ofReal (Csh j) * ENNReal.ofReal (Bj j)) +
        ENNReal.ofReal Ctail * ENNReal.ofReal Kr := by
    have hsum_eq : (∑ j ∈ Finset.range J,
        ENNReal.ofReal (Csh j) * ENNReal.ofReal (Bj j)) =
        ∑ j ∈ Finset.range J, ENNReal.ofReal (Csh j * Bj j) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← ENNReal.ofReal_mul (hCsh_nn j)]
    dsimp [BigReal]
    rw [hsum_eq,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hCsh_nn j) (hBj_nn j)),
      ← ENNReal.ofReal_mul hCin_nn, ← ENNReal.ofReal_mul hCtail_nn,
      ← ENNReal.ofReal_add (mul_nonneg hCin_nn hBin_nn)
        (Finset.sum_nonneg (fun j _ => mul_nonneg (hCsh_nn j) (hBj_nn j))),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hCin_nn hBin_nn)
        (Finset.sum_nonneg (fun j _ => mul_nonneg (hCsh_nn j) (hBj_nn j))))
        (mul_nonneg hCtail_nn hKr0)]
  have hlinM : ENNReal.ofReal
      (∫ z' : Phase, Mf z' * Kf z' ∂(vlasovMeasure f s)) =
      ∫⁻ z' : Phase, ENNReal.ofReal (Mf z' * Kf z') ∂(vlasovMeasure f s) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hMKint
      (Eventually.of_forall fun z' => mul_nonneg (hM_nonneg z') (hK_nonneg z'))
  have hfinal_enn : ENNReal.ofReal
      (∫ z' : Phase, Mf z' * Kf z' ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal BigReal := by
    calc ENNReal.ofReal (∫ z' : Phase, Mf z' * Kf z' ∂(vlasovMeasure f s))
        = ∫⁻ z' : Phase, ENNReal.ofReal (Mf z' * Kf z') ∂(vlasovMeasure f s) := hlinM
      _ ≤ ENNReal.ofReal Cin * ENNReal.ofReal Bin +
            (∑ j ∈ Finset.range J, ENNReal.ofReal (Csh j) * ENNReal.ofReal (Bj j)) +
            ENNReal.ofReal Ctail * ENNReal.ofReal Kr := hlin_le_sum
      _ = ENNReal.ofReal BigReal := hof_big.symm
  have hreal_big : ∫ z' : Phase, Mf z' * Kf z' ∂(vlasovMeasure f s) ≤ BigReal :=
    (ENNReal.ofReal_le_ofReal_iff hBig_nn).mp hfinal_enn
  -- identify `BigReal` with the displayed bound
  have hlval_pow : lval ^ (-3 + (row.d : ℝ)) * lval ^ 3 = lval ^ (row.d : ℝ) := by
    rw [← Real.rpow_natCast lval 3, ← Real.rpow_add hlpos]
    congr 1; ring
  have hr_pow : ∀ j, r j ^ (-3 + (row.d : ℝ)) * (r j) ^ 3 = r j ^ (row.d : ℝ) := by
    intro j
    rw [← Real.rpow_natCast (r j) 3, ← Real.rpow_add (hr_pos j)]
    congr 1; ring
  have htermIn_eq : Cin * Bin =
      2 * Cw * lval ^ (row.d : ℝ) * (lval + u) ^ (-2 + (row.d : ℝ)) := by
    dsimp [Cin, Bin]
    calc (2 * lval ^ (-3 + (row.d : ℝ))) *
          (Cw * lval ^ 3 * (lval + u) ^ (-2 + (row.d : ℝ)))
        = 2 * Cw * (lval ^ (-3 + (row.d : ℝ)) * lval ^ 3) *
            (lval + u) ^ (-2 + (row.d : ℝ)) := by ring
      _ = 2 * Cw * lval ^ (row.d : ℝ) *
            (lval + u) ^ (-2 + (row.d : ℝ)) := by rw [hlval_pow]
  have htermSh_eq : ∀ j, Csh j * Bj j =
      16 * Cw * (r j) ^ (row.d : ℝ) * ((r j) + u) ^ (-2 + (row.d : ℝ)) := by
    intro j
    dsimp [Csh, Bj]
    calc (16 * (r j) ^ (-3 + (row.d : ℝ))) *
          (Cw * (r j) ^ 3 * ((r j) + u) ^ (-2 + (row.d : ℝ)))
        = 16 * Cw * ((r j) ^ (-3 + (row.d : ℝ)) * (r j) ^ 3) *
            ((r j) + u) ^ (-2 + (row.d : ℝ)) := by ring
      _ = 16 * Cw * (r j) ^ (row.d : ℝ) *
            ((r j) + u) ^ (-2 + (row.d : ℝ)) := by rw [hr_pow j]
  have hBig_eq : BigReal =
      2 * Cw * lval ^ (row.d : ℝ) * (lval + u) ^ (-2 + (row.d : ℝ)) +
        (∑ j ∈ Finset.range J,
          16 * Cw * (r j) ^ (row.d : ℝ) * ((r j) + u) ^ (-2 + (row.d : ℝ))) +
        Ctail * Kr := by
    dsimp [BigReal]
    rw [htermIn_eq]
    have hsum_eq : (∑ j ∈ Finset.range J, Csh j * Bj j) =
        ∑ j ∈ Finset.range J,
          16 * Cw * (r j) ^ (row.d : ℝ) * ((r j) + u) ^ (-2 + (row.d : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro j _; exact htermSh_eq j
    rw [hsum_eq]
  have hJ_rfl : J = RieszChaos.N2.shellJ (R / 2) lval := rfl
  rw [hBig_eq] at hreal_big
  have hr_eq : ∀ j, r j = RieszChaos.N2.shellA (R / 2) j := fun j => rfl
  have hJ_eq : J = RieszChaos.N2.shellJ (R / 2) lval := rfl
  have hCtail_eq : Ctail = 1 + R ^ (-3 + (row.d : ℝ)) := rfl
  simpa [Mf, Yf, Wf, Kf, hJ_eq, hCtail_eq] using hreal_big


end RieszChaos
