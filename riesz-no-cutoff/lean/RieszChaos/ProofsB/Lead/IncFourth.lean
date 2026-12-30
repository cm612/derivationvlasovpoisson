module

public import RieszChaos.ProofsB.Lead.LkiC
public import RieszChaos.ProofsB.M2FourthPair.FourthMain
public import RieszChaos.ProofsB.E3.RowPkernel
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPairCore
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinalCore
public import RieszChaos.ProofsB.M2TruncatedQuadraticAvg
public import RieszChaos.ProofsB.ExactCoulombLeadingDefs

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc
namespace RieszChaos.ProofsB

lemma incPairAvg_neg {N : ℕ} (P : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun z z' => -P z z') Z = -pairKernelAverage P Z := by
  unfold pairKernelAverage
  have hite : ∀ i j : Fin N, (if i < j then -P (Z i) (Z j) else 0)
      = -(if i < j then P (Z i) (Z j) else 0) := by
    intro i j
    split_ifs <;> simp
  simp only [hite, Finset.sum_neg_distrib, mul_neg]

lemma incPairAvg_abs_le {N : ℕ} (P : Phase → Phase → ℝ) {L : ℝ} (hL0 : 0 ≤ L)
    (hPb : ∀ z z', |P z z'| ≤ L) (Z : Config N) :
    |pairKernelAverage P Z| ≤ (N : ℝ) * L := by
  unfold pairKernelAverage
  have hS : |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
      ≤ (N : ℝ) * (N : ℝ) * L := by
    calc |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
        ≤ ∑ i : Fin N, |∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, |(if i < j then P (Z i) (Z j) else 0)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, L :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact hPb _ _
            · simpa using hL0
      _ = (N : ℝ) * (N : ℝ) * L := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  refine (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr (Nat.cast_nonneg N))).trans ?_
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have e : (N : ℝ)⁻¹ * ((N : ℝ) * (N : ℝ) * L) = (N : ℝ) * L := by
      rw [show (N : ℝ) * (N : ℝ) * L = (N : ℝ) * ((N : ℝ) * L) by ring, ← mul_assoc,
        inv_mul_cancel₀ hNpos.ne', one_mul]
    exact e.le

lemma incPairAvg_measurable {N : ℕ} {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) :
    Measurable (fun Z : Config N => pairKernelAverage P Z) := by
  unfold pairKernelAverage
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hmap : Measurable (fun Z : Config N => ((Z i, Z j) : Phase × Phase)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hPm.comp hmap
  · simp only [hij, if_false]
    exact measurable_const

lemma incPairAvg_pow4_integrable {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    {P : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    {L : ℝ} (hL0 : 0 ≤ L) (hPb : ∀ z z', |P z z'| ≤ L) :
    Integrable (fun Z : Config N => (pairKernelAverage P Z) ^ 4)
      (Measure.pi fun _ : Fin N => μ) := by
  haveI hprobN : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  have hm := incPairAvg_measurable (N := N) hPm
  refine Integrable.of_bound (hm.pow_const 4).aestronglyMeasurable (((N : ℝ) * L) ^ 4) ?_
  refine Filter.Eventually.of_forall fun Z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb := incPairAvg_abs_le P hL0 hPb Z
  have hnn : 0 ≤ (N : ℝ) * L := mul_nonneg (Nat.cast_nonneg N) hL0
  have h2 : (pairKernelAverage P Z) ^ 2 ≤ ((N : ℝ) * L) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc (pairKernelAverage P Z) ^ 4 = ((pairKernelAverage P Z) ^ 2) ^ 2 := by ring
    _ ≤ (((N : ℝ) * L) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ = ((N : ℝ) * L) ^ 4 := by ring

/-- Generic fourth-moment bound for a pair average from the row sup bound. -/
lemma incPairAvg_sub {N : ℕ} (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage P Z - pairKernelAverage Q Z =
      pairKernelAverage (fun z z' => P z z' - Q z z') Z := by
  unfold pairKernelAverage
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

lemma incFourth_generic {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ} (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hHb : ∀ z z', |H z z'| ≤ L)
    {A : ℝ} (hA0 : 0 ≤ A) (hrow : ∀ x, ∫ y, (H x y) ^ 2 ∂μ ≤ A)
    (N : ℕ) (hN : 1 ≤ N) :
    ∫ Z : Config N, (pairKernelAverage H Z) ^ 4 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 100 * A ^ 2 + 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 * A := by
  haveI hprobN : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  have hfour := M2PairFourth.pairKernelAverage_fourth_le hHm hHcent hL0 hHb N hN
  have hK0 : 0 ≤ kernelHSSq μ H := by
    unfold kernelHSSq
    exact integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  have hsq : Measurable (fun p : Phase × Phase => (H p.1 p.2) ^ 2) := hHm.pow_const 2
  have hrow_meas : Measurable (fun x : Phase => ∫ y, (H x y) ^ 2 ∂μ) :=
    (hsq.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hrow_int : Integrable (fun x : Phase => ∫ y, (H x y) ^ 2 ∂μ) μ := by
    refine integrable_of_bounded_measurable_prob hrow_meas hA0 fun x => ?_
    rw [abs_of_nonneg (integral_nonneg fun y => sq_nonneg _)]
    exact hrow x
  have hK : kernelHSSq μ H ≤ A := by
    unfold kernelHSSq
    calc ∫ x, (∫ y, (H x y) ^ 2 ∂μ) ∂μ ≤ ∫ _x : Phase, A ∂μ :=
          integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun x => integral_nonneg fun y => sq_nonneg _)
            (integrable_const A) (Filter.Eventually.of_forall hrow)
      _ = A := by simp
  have hJ : ∫ x, (∫ y, (H x y) ^ 2 ∂μ) ^ 2 ∂μ ≤ A * kernelHSSq μ H := by
    unfold kernelHSSq
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hrow_int.const_mul A) ?_
    · exact Filter.Eventually.of_forall fun x => sq_nonneg _
    · refine Filter.Eventually.of_forall fun x => ?_
      have ha0 : 0 ≤ ∫ y, (H x y) ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
      calc (∫ y, (H x y) ^ 2 ∂μ) ^ 2 = (∫ y, (H x y) ^ 2 ∂μ) * (∫ y, (H x y) ^ 2 ∂μ) := sq _
        _ ≤ A * (∫ y, (H x y) ^ 2 ∂μ) := mul_le_mul_of_nonneg_right (hrow x) ha0
  have hAK : A * kernelHSSq μ H ≤ A ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hK hA0
  have hsecond : 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 * kernelHSSq μ H ≤
      100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 * A :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  calc ∫ Z : Config N, (pairKernelAverage H Z) ^ 4 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 100 * (∫ x, (∫ y, (H x y) ^ 2 ∂μ) ^ 2 ∂μ) +
          100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 * kernelHSSq μ H := hfour
    _ ≤ 100 * A ^ 2 + 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 * A := by
          linarith [hJ, hAK, hsecond]

/-- Scalar estimate combining the two terms. -/
lemma incFinal_scalar (Cr CP Cinc d n Δ ℓ : ℝ) (hCr0 : 0 ≤ Cr) (hCP0 : 0 ≤ CP)
    (hCinc0 : 0 ≤ Cinc) (hd : 0 < d) (hnd : n ≤ d ^ 3) (hΔ : 0 ≤ Δ) (hℓ : 0 ≤ ℓ) :
    100 * (Cr ^ 2 * (Δ * (1 + ℓ))) ^ 2
        + 100 * n * ((2 * CP / d) * (Cinc * Δ / d ^ 2)) * (Cr ^ 2 * (Δ * (1 + ℓ)))
      ≤ (100 * Cr ^ 4 + 200 * CP * Cinc * Cr ^ 2) * (1 + ℓ) ^ 2 * Δ ^ 2 := by
  have hK0 : 0 ≤ 200 * CP * Cinc * Cr ^ 2 * Δ ^ 2 * (1 + ℓ) := by
    have h := mul_nonneg (mul_nonneg hCP0 hCinc0)
      (mul_nonneg (sq_nonneg Cr) (mul_nonneg (sq_nonneg Δ) (by linarith : (0 : ℝ) ≤ 1 + ℓ)))
    linarith [h]
  have hq1 : n / d ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr hnd
  have h1ℓ : (1 : ℝ) ≤ 1 + ℓ := by linarith
  have e1 : 100 * (Cr ^ 2 * (Δ * (1 + ℓ))) ^ 2
        + 100 * n * ((2 * CP / d) * (Cinc * Δ / d ^ 2)) * (Cr ^ 2 * (Δ * (1 + ℓ)))
      = 100 * Cr ^ 4 * (1 + ℓ) ^ 2 * Δ ^ 2
        + 200 * CP * Cinc * Cr ^ 2 * Δ ^ 2 * (1 + ℓ) * (n / d ^ 3) := by
    field_simp
    ring
  rw [e1]
  have hA := mul_le_of_le_one_right hK0 hq1
  have hB := le_mul_of_one_le_right hK0 h1ℓ
  nlinarith [hA, hB]

set_option maxHeartbeats 800000 in
/-- **Fourth moment of the increments of the leading pair statistic.** -/
theorem inc_BN_fourth {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → t' ≤ T0 →
      Integrable (fun Z : Config N =>
          (exactCoulombLeadingBN D N t' Z - exactCoulombLeadingBN D N t Z) ^ 4)
          (productLaw f 0 N) ∧
        ∫ Z : Config N, (exactCoulombLeadingBN D N t' Z - exactCoulombLeadingBN D N t Z) ^ 4
            ∂(productLaw f 0 N)
          ≤ C * (1 + softLogScale σ N) ^ 2 * (t' - t) ^ 2 := by
  obtain ⟨Cr, hCr0, hrowN⟩ := E3.eq_softgrad_row_Pkernel D D.base.hT0 le_rfl
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Cinc, hCinc0, hinc⟩ := lead_Pkernel_increment D
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  have hσ0 : 0 < σ := D.base.hσ0
  have hσ6 : σ < 1 / 6 := D.base.hσ
  have h0T : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  refine ⟨100 * Cr ^ 4 + 200 * CP * Cinc * Cr ^ 2, ?_, ?_⟩
  · have h1 : 0 ≤ CP * Cinc * Cr ^ 2 := mul_nonneg (mul_nonneg hCP0 hCinc0) (sq_nonneg _)
    have h2 : 0 ≤ Cr ^ 4 := by positivity
    linarith [h1, h2]
  filter_upwards [hrowN, Filter.eventually_ge_atTop 1] with N hrowN' hN1
  intro t t' ht htt' ht'T0
  have htT : t ∈ softTimeInterval T0 := ⟨ht, htt'.trans ht'T0⟩
  have ht'T : t' ∈ softTimeInterval T0 := ⟨ht.trans htt', ht'T0⟩
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hℓ0 : 0 ≤ Real.log (1 / softCutoffScale σ N) :=
    E4Inc.log_one_div_softCutoffScale_nonneg hσ0 hN1
  have hΔ : 0 ≤ t' - t := sub_nonneg.mpr htt'
  -- measurability and centring of the increment kernel
  have hm1 : Measurable (Function.uncurry (D.ops.Pkernel N 0 t')) :=
    (D.ops.Pkernel_phase_contDiff N 0 h0T t' ht'T).continuous.measurable
  have hm2 : Measurable (Function.uncurry (D.ops.Pkernel N 0 t)) :=
    (D.ops.Pkernel_phase_contDiff N 0 h0T t htT).continuous.measurable
  have hHm : Measurable (Function.uncurry (qKernelD D N 0 t t')) := hm1.sub hm2
  have hcent : IsSeparatelyCentred (vlasovMeasure f 0) (qKernelD D N 0 t t') :=
    isSeparatelyCentred_sub_kernel (P := D.ops.Pkernel N 0 t') (Q := D.ops.Pkernel N 0 t)
      hm1 hm2 (div_nonneg hCP0 hd.le) (div_nonneg hCP0 hd.le)
      (fun z z' => hCP N hN1 0 h0T t' ht'T z z') (fun z z' => hCP N hN1 0 h0T t htT z z')
      (D.ops.Pkernel_centred N 0 h0T t' ht'T) (D.ops.Pkernel_centred N 0 h0T t htT)
  -- pointwise bounds
  have ha0 : 0 ≤ 2 * CP / softCutoffScale σ N := div_nonneg (by linarith) hd.le
  have hb0 : 0 ≤ Cinc * (t' - t) / softCutoffScale σ N ^ 2 :=
    div_nonneg (mul_nonneg hCinc0 hΔ) (sq_nonneg _)
  have hHbA : ∀ z z', |qKernelD D N 0 t t' z z'| ≤ 2 * CP / softCutoffScale σ N := by
    intro z z'
    show |D.ops.Pkernel N 0 t' z z' - D.ops.Pkernel N 0 t z z'| ≤ _
    have h1 := hCP N hN1 0 h0T t' ht'T z z'
    have h2 := hCP N hN1 0 h0T t htT z z'
    have h3 := abs_sub (D.ops.Pkernel N 0 t' z z') (D.ops.Pkernel N 0 t z z')
    have h4 : 2 * CP / softCutoffScale σ N = CP / softCutoffScale σ N + CP / softCutoffScale σ N := by
      ring
    linarith
  have hHbB : ∀ z z', |qKernelD D N 0 t t' z z'| ≤ Cinc * (t' - t) / softCutoffScale σ N ^ 2 :=
    fun z z' => hinc N hN1 0 t t' le_rfl ht htt' ht'T0 z z'
  have hHbL : ∀ z z', |qKernelD D N 0 t t' z z'| ≤
      Real.sqrt ((2 * CP / softCutoffScale σ N) * (Cinc * (t' - t) / softCutoffScale σ N ^ 2)) := by
    intro z z'
    apply Real.abs_le_sqrt
    have hm := mul_le_mul (hHbA z z') (hHbB z z') (abs_nonneg _) ha0
    have hsq : (qKernelD D N 0 t t' z z') ^ 2 = |qKernelD D N 0 t t' z z'| * |qKernelD D N 0 t t' z z'| := by
      rw [abs_mul_abs_self]; ring
    rw [hsq]
    exact hm
  have hL0 : 0 ≤ Real.sqrt ((2 * CP / softCutoffScale σ N) * (Cinc * (t' - t) / softCutoffScale σ N ^ 2)) :=
    Real.sqrt_nonneg _
  -- row bound
  have hX0 : 0 ≤ (t' - t) * (1 + Real.log (1 / softCutoffScale σ N)) :=
    mul_nonneg hΔ (by linarith)
  have hsq_eq : ∀ x : Phase, ∫ y, (qKernelD D N 0 t t' x y) ^ 2 ∂(vlasovMeasure f 0)
      ≤ Cr ^ 2 * ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N))) := by
    intro x
    have hrowx : SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N 0 t t') x ≤
        Cr * Real.sqrt ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N))) := by
      refine (qKernelD_rowL2_le_rowSupL2 D hN1 h0T htT ht'T x).trans ?_
      refine (hrowN' 0 ⟨le_rfl, D.base.hT0.le⟩ t ⟨ht, htt'.trans ht'T0⟩ t' ⟨htt', ht'T0⟩).trans ?_
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hCr0
    have hint0 : 0 ≤ ∫ y, (qKernelD D N 0 t t' x y) ^ 2 ∂(vlasovMeasure f 0) :=
      integral_nonneg fun y => sq_nonneg _
    have hsqeq : ∫ y, (qKernelD D N 0 t t' x y) ^ 2 ∂(vlasovMeasure f 0)
        = (SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N 0 t t') x) ^ 2 := by
      rw [SoftGrad.rowL2, Real.sq_sqrt hint0]
    rw [hsqeq]
    calc (SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N 0 t t') x) ^ 2
        ≤ (Cr * Real.sqrt ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N)))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hrowx 2
      _ = Cr ^ 2 * ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N))) := by
          rw [mul_pow, Real.sq_sqrt hX0]
  have hA0 : 0 ≤ Cr ^ 2 * ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N))) :=
    mul_nonneg (sq_nonneg _) hX0
  have hgen := incFourth_generic (μ := vlasovMeasure f 0) hHm hcent hL0 hHbL hA0 hsq_eq N hN1
  rw [Real.sq_sqrt (mul_nonneg ha0 hb0)] at hgen
  -- the exponent bound N^{-1/2} ≤ d^3
  have hd3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ softCutoffScale σ N ^ 3 := by
    have h3 : softCutoffScale σ N ^ 3 = (N : ℝ) ^ (-(3 * σ)) := by
      unfold softCutoffScale
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      congr 1
      push_cast
      ring
    rw [h3]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  have hBN : ∀ Z : Config N, exactCoulombLeadingBN D N t' Z - exactCoulombLeadingBN D N t Z
      = -pairKernelAverage (qKernelD D N 0 t t') Z := by
    intro Z
    have h1 : pairKernelAverage (fun z z' : Phase => -D.ops.Pkernel N 0 t' z z'
        - -D.ops.Pkernel N 0 t z z') Z
        = exactCoulombLeadingBN D N t' Z - exactCoulombLeadingBN D N t Z :=
      (incPairAvg_sub (fun z z' : Phase => -D.ops.Pkernel N 0 t' z z')
        (fun z z' : Phase => -D.ops.Pkernel N 0 t z z') Z).symm
    have h2 : (fun z z' : Phase => -D.ops.Pkernel N 0 t' z z' - -D.ops.Pkernel N 0 t z z')
        = fun z z' : Phase => -(qKernelD D N 0 t t' z z') := by
      funext z z'
      simp only [qKernelD]
      ring
    rw [h2, incPairAvg_neg (qKernelD D N 0 t t')] at h1
    exact h1.symm
  have hpull : (fun Z : Config N =>
      (exactCoulombLeadingBN D N t' Z - exactCoulombLeadingBN D N t Z) ^ 4)
      = fun Z : Config N => (pairKernelAverage (qKernelD D N 0 t t') Z) ^ 4 := by
    funext Z
    rw [hBN Z]
    ring
  have hPL : productLaw f 0 N = Measure.pi (fun _ : Fin N => vlasovMeasure f 0) := rfl
  rw [hPL, hpull]
  refine ⟨incPairAvg_pow4_integrable hHm hL0 hHbL, ?_⟩
  refine le_trans hgen ?_
  exact incFinal_scalar Cr CP Cinc (softCutoffScale σ N) ((N : ℝ) ^ (-(1 / 2 : ℝ))) (t' - t)
    (Real.log (1 / softCutoffScale σ N)) hCr0 hCP0 hCinc0 hd hd3 hΔ hℓ0

end RieszChaos.ProofsB
