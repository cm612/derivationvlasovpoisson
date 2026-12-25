module

public import RieszChaos.ProofsB.IndDbIn
public import RieszChaos.ProofsB.IndDbBall
public import RieszChaos.ProofsB.IndDbMeas
public import RieszChaos.ProofsB.IndDBnd0
public import RieszChaos.ProofsB.IndDResid
public import RieszChaos.ProofsB.IndDSplit
public import RieszChaos.ProofsB.IndInt

@[expose] public section

/-!
# Final assembly of `ind_independent_thm` (`IndDb`, task 7)

Decomposes the residual `particleTransport + pairAvg` a.e. into `pairAvg(h⁻¹ shlHint)` plus
`N⁻¹ Σ_{i≠j} ind_g (acc - E)`, splits the latter by `indd_alg` into `-T0 + T1 + T2in + T2out`,
and bounds each piece in `L¹`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

set_option maxHeartbeats 800000 in
/-- An `ENNReal` lintegral bound on `|F|` gives integrability and the real `L¹` bound. -/
theorem inddb_integrable_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (hF : AEStronglyMeasurable F P)
    (h : ∫⁻ ω, ENNReal.ofReal |F ω| ∂P ≤ ENNReal.ofReal B) :
    Integrable F P ∧ ∫ ω, |F ω| ∂P ≤ B := by
  have key : ∀ ω, ‖F ω‖ₑ = ENNReal.ofReal |F ω| := fun ω => Real.eNorm_eq_ofReal_abs (F ω)
  have hfin : HasFiniteIntegral F P := by
    unfold HasFiniteIntegral
    simp_rw [key]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hF, hfin⟩, ?_⟩
  have hn : ∫ ω, |F ω| ∂P = ∫ ω, ‖F ω‖ ∂P := by simp_rw [Real.norm_eq_abs]
  rw [hn, integral_norm_eq_lintegral_enorm hF]
  simp_rw [key]
  exact ENNReal.toReal_le_of_le_ofReal hB h

set_option maxHeartbeats 800000 in
theorem inddb_ind_g_sum2_meas {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ}
    (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2))
    (v : Fin N → Fin N → Config N → Pos) (hv : ∀ i j, Measurable (v i j)) :
    Measurable (fun Z : Config N => ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j) (v i j Z) else 0)) := by
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  by_cases hij : i ≠ j
  · simp only [if_pos hij]
    have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
      Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
    have hpv : Measurable (fun Z : Config N => ((Z i, Z j), v i j Z)) := hpair.prodMk (hv i j)
    have hc := (inddb_ind_g_apply_meas hG).comp hpv
    exact hc
  · simp only [if_neg hij]; exact measurable_const

set_option maxHeartbeats 800000 in
theorem inddb_ind_g_sum3_meas {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ}
    (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2))
    (v : Fin N → Fin N → Fin N → Config N → Pos) (hv : ∀ i j k, Measurable (v i j k)) :
    Measurable (fun Z : Config N => ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j) (v i j k Z) else 0)) := by
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _
    (fun j _ => Finset.measurable_sum _ (fun k _ => ?_)))
  by_cases hc : i ≠ j ∧ j ≠ k ∧ i ≠ k
  · simp only [if_pos hc]
    have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
      Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
    have hpv : Measurable (fun Z : Config N => ((Z i, Z j), v i j k Z)) := hpair.prodMk (hv i j k)
    have hc := (inddb_ind_g_apply_meas hG).comp hpv
    exact hc
  · simp only [if_neg hc]; exact measurable_const

set_option maxHeartbeats 800000 in
theorem inddb_ind_kin_pair_meas {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ} [SFinite (vlasovMeasure f s)]
    (α b : ℝ) (i k : Fin N) :
    Measurable (fun Z : Config N => ind_kin α f b s (Z i) (Z k)) := by
  have hpik : Measurable (fun Z : Config N => (Z i, Z k)) :=
    Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply k)
  have hc := (inddb_ind_kin_meas (f := f) (s := s) α b).comp hpik
  exact hc

set_option maxHeartbeats 800000 in
/-- Integrability of the pair average of `h⁻¹ shlHint` (bound copied from `indd_bnd0`). -/
theorem inddb_pairAvg_integrable {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun Z : Config N =>
      pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z) (productLaw f s N) := by
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  haveI : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hbase.isProbabilityMeasure_vlasovMeasure hframe hs')
  obtain ⟨Cβ, hCβ0, hCβ⟩ := msh_shell_bounded hα hbase hχ hr
  have hbdH : ∀ z z' : Phase, |shlHint T h α χ r f Φ s z z'| ≤ Cβ * h := by
    intro z z'
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := Cβ)
      (f := fun u => shellSymmetrisedKernel α χ r f (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))
      (fun u _ => by rw [Real.norm_eq_abs]; exact hCβ _ (micClamp_mem hT _) _ _)
    rw [sub_zero, abs_of_pos hh, Real.norm_eq_abs] at this
    exact this
  have hqbd : ∀ z z' : Phase, |h⁻¹ * shlHint T h α χ r f Φ s z z'| ≤ Cβ := by
    intro z z'
    rw [abs_mul, abs_of_pos (inv_pos.2 hh)]
    calc h⁻¹ * |shlHint T h α χ r f Φ s z z'| ≤ h⁻¹ * (Cβ * h) :=
          mul_le_mul_of_nonneg_left (hbdH z z') (inv_nonneg.2 hh.le)
      _ = Cβ := by field_simp
  have hqc : Continuous (fun p : Phase × Phase => h⁻¹ * shlHint T h α χ r f Φ s p.1 p.2) :=
    continuous_const.mul (indd_shlHint_continuous hα hbase hframe hχ hr hs)
  exact ind_pairAvg_integrable _ hqc hCβ0 hqbd


theorem inddb_abs_four (x y z w : ℝ) : |-x + y + z + w| ≤ |x| + |y| + |z| + |w| :=
  abs_le.mpr ⟨by linarith [le_abs_self x, neg_abs_le y, neg_abs_le z, neg_abs_le w],
    by linarith [neg_le_abs x, le_abs_self y, le_abs_self z, le_abs_self w]⟩

set_option maxHeartbeats 800000 in
/-- **Task 7: the independence estimate** (`IndTarget`), assembled from the residual
decomposition, the bounds `T0`, `T1`, `T2in`, the outer bound `IndOuter`, and `indd_bnd0`. -/
theorem ind_independent_thm {α T d : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hd0 : 0 < d) (hdα : d ≤ 2 - α) (hd : d < 1 / 2)
    (hχ : SmoothCutoff χ) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hM1 : IndM1 α T d χ f Φ) (hM2 : IndM2 α T d χ f Φ) (hM3 : IndM3 α T d χ f Φ)
    (hO : IndOuter α T d χ f Φ) :
    IndTarget α T d χ f Φ := by
  obtain ⟨h1, hp1, C1m, hC1m0, hM1b⟩ := hM1.2
  obtain ⟨h3, hp3, C3, hC30, hM3a⟩ := hM3.1
  obtain ⟨h4, hp4, C4, hC40, hM3b⟩ := hM3.2
  obtain ⟨h5, hp5, CO, hCO0, hOb⟩ := hO
  obtain ⟨CE, hCE0, hE⟩ := inddb_field_unif hα hbase hframe
  obtain ⟨CK, hCK0, hCK⟩ := inddb_kin_bound hα hbase
  have hC0 : 0 ≤ (C1m + 2 * CE * C3 + C4 + CO) + 2 * C3 * CK + CO := by
    have e1 := mul_nonneg (mul_nonneg two_pos.le hCE0) hC30
    have e2 := mul_nonneg (mul_nonneg two_pos.le hC30) hCK0
    linarith
  refine ⟨min (min h1 h3) (min h4 (min h5 1)),
    lt_min (lt_min hp1 hp3) (lt_min hp4 (lt_min hp5 one_pos)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
    (C1m + 2 * CE * C3 + C4 + CO) + 2 * C3 * CK + CO, hC0, ?_⟩
  intro N hN S hS r h b s hr hrh hh hb hb1 hs
  have hN1 : 1 ≤ N := by omega
  have hh1 : h ≤ h1 := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh3 : h ≤ h3 := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh4 : h ≤ h4 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh5 : h ≤ h5 := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhone : h ≤ 1 := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr1 : r ≤ 1 := hrh.trans hhone
  have hh0 : 0 < h := lt_of_lt_of_le hr (le_trans hrh le_rfl) |>.trans_le le_rfl
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  haveI : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hbase.isProbabilityMeasure_vlasovMeasure hframe hs')
  have hG := indd_shlP_differentiable hα hbase hframe hχ hr hh0 hs
  have hEm : Measurable (rieszField α f s) := inddb_rieszField_meas hα hbase hframe hs'
  have hEb : ∀ x : Pos, ‖rieszField α f s x‖ ≤ CE := hE s hs'
  have hL1 : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C3 * h ^ 2 * r ^ d) :=
    fun z => ((hM3a r h s hr hrh hh3 hs).2.1 z)
  have hW : ∀ (z : Phase) (ζ : Pos), ∫⁻ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w *
      ‖rieszKernel α (position w - ζ)‖) ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C4 * r ^ d) :=
    fun z ζ => ((hM3b r h s hr hr1 hrh hh4 hs) z ζ).1 hd0
  have hr0 : 0 ≤ r ^ d := Real.rpow_nonneg hr.le d
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hX0 : 0 ≤ C3 * h ^ 2 * r ^ d := mul_nonneg (mul_nonneg hC30 hh2) hr0
  -- the a.e. decomposition of the residual
  have hnull : productLaw f s N (collisionSet N) = 0 :=
    productMeasure_collisionSet_eq_zero (hbase.schwartz.contDiff s hs').continuous.measurable N
  have hae : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro Z hZ
    simp only [Set.mem_setOf_eq] at hZ
    by_contra hc
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hc)
  have hres : ∀ᵐ Z ∂(productLaw f s N),
      particleTransportDerivative T S (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ) s Z +
        pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z =
      pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
            (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0) := by
    filter_upwards [hae] with Z hZ
    exact indd_residual_cf hα hbase hframe hS hχ hr hh0 hs hZ
  -- the a-term
  have hA_int := inddb_pairAvg_integrable (N := N) hα hbase hframe hχ hr hh0 hs
  have hA_bnd := indd_bnd0 (N := N) (C := C1m) hα hbase hframe hχ hr hh0 hs hC1m0
    (fun z => (hM1b r h s hr hrh hh1 hs).2.2 z)
  -- the B-terms
  have hmeas0 : Measurable (fun Z : Config N => (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i))) else 0)) :=
    measurable_const.mul (inddb_ind_g_sum2_meas hG (fun i j Z => rieszField α f s (position (Z i)))
      (fun i j => hEm.comp (measurable_fst.comp (measurable_pi_apply i))))
  have hT0 := inddb_T0_bound (N := N) hG hN1 CE C3 hCE0 hEb hL1
  have hT0i := inddb_integrable_of_lintegral (B := CE * (C3 * h ^ 2 * r ^ d))
    (mul_nonneg hCE0 hX0)
    hmeas0.aestronglyMeasurable (hT0.trans_eq (ENNReal.ofReal_mul hCE0).symm)
  have hmeas1 : Measurable (fun Z : Config N => (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
        (rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i))) else 0)) :=
    measurable_const.mul (inddb_ind_g_sum2_meas hG
      (fun i j Z => rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i)))
      (fun i j => ((indd_kernel_meas α).comp
          ((measurable_fst.comp (measurable_pi_apply i)).sub
            (measurable_fst.comp (measurable_pi_apply j)))).sub
        (hEm.comp (measurable_fst.comp (measurable_pi_apply i)))))
  have hT1 := inddb_T1_bound (N := N) hα hG hN1 CE C3 C4 hCE0 hEb hL1 hW
  have hsum1 : ENNReal.ofReal (C4 * r ^ d) + ENNReal.ofReal CE * ENNReal.ofReal (C3 * h ^ 2 * r ^ d)
      = ENNReal.ofReal (C4 * r ^ d + CE * (C3 * h ^ 2 * r ^ d)) := by
    rw [ENNReal.ofReal_add (mul_nonneg hC40 hr0) (mul_nonneg hCE0 hX0), ENNReal.ofReal_mul hCE0]
  have hT1i := inddb_integrable_of_lintegral (B := C4 * r ^ d + CE * (C3 * h ^ 2 * r ^ d))
    (add_nonneg (mul_nonneg hC40 hr0) (mul_nonneg hCE0 hX0))
    hmeas1.aestronglyMeasurable (hT1.trans_eq hsum1)
  have hmeas2 : Measurable (fun Z : Config N => (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
      ∑ k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
        (ind_kin α f b s (Z i) (Z k)) else 0)) :=
    measurable_const.mul (inddb_ind_g_sum3_meas hG
      (fun i j k Z => ind_kin α f b s (Z i) (Z k))
      (fun i j k => inddb_ind_kin_pair_meas α b i k))
  have hT2 := inddb_T2in_bound (N := N) hG hN1 C3 CK hC30 hCK0 hr.le hb hb1 hdα hL1
    (fun x => hCK s hs' b hb x)
  have hT2i := inddb_integrable_of_lintegral
    (B := (N : ℝ) * (C3 * h ^ 2 * r ^ d) * (2 * CK * b ^ (1 + d)))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hX0)
      (mul_nonneg (mul_nonneg two_pos.le hCK0) (Real.rpow_nonneg hb.le _)))
    hmeas2.aestronglyMeasurable hT2
  obtain ⟨hT3i, hT3b⟩ := hOb N hN r h b s hr hrh hh5 hb hb1 hs
  -- pointwise identity from the algebra lemma
  have hpt : ∀ Z : Config N, (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
        (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0) =
      -((N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i))) else 0))
        + (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
            (rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i))) else 0)
        + (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
            (ind_kin α f b s (Z i) (Z k)) else 0)
        + (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
            (ind_kout α f b s (Z i) (Z k)) else 0) := by
    intro Z
    have hA := indd_alg (N := N) (fun i j => ind_g T h α χ r f Φ s (Z i) (Z j))
      (fun i => position (Z i)) (rieszKernel α) (ind_Kin α b) (ind_Kout α b) (rieszField α f s)
      (fun x => ∫ w : Phase, ind_Kin α b (x - position w) ∂(vlasovMeasure f s))
      (fun x => ∫ w : Phase, ind_Kout α b (x - position w) ∂(vlasovMeasure f s))
      (fun v => by unfold ind_Kout; abel) (fun x => indd_field_split hα hbase hframe hs' b x)
    exact hA
  have hB1i : Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
        (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0))
      (productLaw f s N) :=
    (((hT0i.1.neg.add hT1i.1).add hT2i.1).add hT3i).congr
      (Eventually.of_forall fun Z => (hpt Z).symm)
  have hB1le : ∫ Z : Config N, |(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
        (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0)| ∂(productLaw f s N)
      ≤ ∫ Z : Config N, (|(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i))) else 0)|
        + |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
            (rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i))) else 0)|
        + |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
            (ind_kin α f b s (Z i) (Z k)) else 0)|
        + |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
            (ind_kout α f b s (Z i) (Z k)) else 0)|) ∂(productLaw f s N) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun Z => abs_nonneg _) ?_
      (Eventually.of_forall fun Z => ?_)
    · exact (((hT0i.1.abs.add hT1i.1.abs).add hT2i.1.abs).add hT3i.abs)
    · simp only [hpt Z]
      exact inddb_abs_four _ _ _ _
  have hsplit : ∫ Z : Config N, (|(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i))) else 0)|
        + |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
            (rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i))) else 0)|
        + |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
            (ind_kin α f b s (Z i) (Z k)) else 0)|
        + |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
            (ind_kout α f b s (Z i) (Z k)) else 0)|) ∂(productLaw f s N)
      = (∫ Z : Config N, |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j) (rieszField α f s (position (Z i))) else 0)|
        ∂(productLaw f s N))
        + (∫ Z : Config N, |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
            (rieszKernel α (position (Z i) - position (Z j)) - rieszField α f s (position (Z i))) else 0)|
          ∂(productLaw f s N))
        + (∫ Z : Config N, |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
            (ind_kin α f b s (Z i) (Z k)) else 0)| ∂(productLaw f s N))
        + (∫ Z : Config N, |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
            (ind_kout α f b s (Z i) (Z k)) else 0)| ∂(productLaw f s N)) := by
    rw [integral_add, integral_add, integral_add]
    all_goals first
      | exact hT3i.abs
      | exact hT2i.1.abs
      | exact hT1i.1.abs
      | exact hT0i.1.abs
      | exact (hT0i.1.abs.add hT1i.1.abs)
      | exact ((hT0i.1.abs.add hT1i.1.abs).add hT2i.1.abs)
  rw [hsplit] at hB1le
  have hF_ae : (fun Z : Config N => |particleTransportDerivative T S
        (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ) s Z +
        pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z|) =ᵐ[productLaw f s N]
      (fun Z : Config N => |pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
            (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0)|) := by
    filter_upwards [hres] with Z hZ
    rw [hZ]
  unfold configL1Norm
  rw [integral_congr_ae hF_ae]
  have hmid : ∫ Z : Config N, |pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z +
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
          (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0)| ∂(productLaw f s N)
      ≤ ∫ Z : Config N, (|pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z| +
        |(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
            (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0)|) ∂(productLaw f s N) :=
    integral_mono_of_nonneg (Eventually.of_forall fun Z => abs_nonneg _)
      (hA_int.abs.add hB1i.abs) (Eventually.of_forall fun Z => abs_add_le _ _)
  refine le_trans hmid ?_
  rw [integral_add hA_int.abs hB1i.abs]
  -- elementary bounds in terms of `X1 = h^(-1/2) r^d`, `X2`, `X3`
  have hone' : 1 ≤ h ^ (-(1 / 2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh0 hhone (by norm_num)
  have k1 : h ^ 2 * r ^ d ≤ h ^ (-(1 / 2 : ℝ)) * r ^ d :=
    mul_le_mul_of_nonneg_right ((pow_le_one₀ hh0.le hhone).trans hone') hr0
  have k2 : r ^ d ≤ h ^ (-(1 / 2 : ℝ)) * r ^ d := le_mul_of_one_le_left hr0 hone'
  have k1' : C3 * h ^ 2 * r ^ d ≤ C3 * (h ^ (-(1 / 2 : ℝ)) * r ^ d) := by
    have := mul_le_mul_of_nonneg_left k1 hC30
    linarith
  have m1 := mul_le_mul_of_nonneg_left k1' hCE0
  have m2 := mul_le_mul_of_nonneg_left k2 hC40
  have hX1 : 0 ≤ h ^ (-(1 / 2 : ℝ)) * r ^ d := mul_nonneg (Real.rpow_nonneg hh0.le _) hr0
  have hX2 : 0 ≤ (N : ℝ) * h ^ 2 * r ^ d * b ^ (1 + d) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hh2) hr0) (Real.rpow_nonneg hb.le _)
  have hX3 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * h ^ (3 / 2 : ℝ) * r ^ (-1 + d) * b ^ (-1 / 2 + d) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (Real.rpow_nonneg hh0.le _)) (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hb.le _)
  have hAn : 0 ≤ C1m + 2 * CE * C3 + C4 + CO := by
    linarith [mul_nonneg (mul_nonneg two_pos.le hCE0) hC30]
  have hBn : 0 ≤ 2 * C3 * CK := mul_nonneg (mul_nonneg two_pos.le hC30) hCK0
  have p1 := mul_nonneg (show 0 ≤ 2 * C3 * CK + CO by linarith) hX1
  have p2 := mul_nonneg (show 0 ≤ (C1m + 2 * CE * C3 + C4 + CO) + CO by linarith) hX2
  have p3 := mul_nonneg (show 0 ≤ (C1m + 2 * CE * C3 + C4 + CO) + 2 * C3 * CK by linarith) hX3
  linarith [hA_bnd, hT0i.2, hT1i.2, hT2i.2, hT3b, m1, m2, p1, p2, p3, hB1le]


end RieszChaos.ProofsB
