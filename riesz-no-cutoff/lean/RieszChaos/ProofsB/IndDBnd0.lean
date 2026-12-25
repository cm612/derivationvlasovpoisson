module

public import RieszChaos.ProofsB.IndDCentre
public import RieszChaos.ProofsB.IndA0
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# Bound (0) of `eq:independent`: the `L¹` norm of `B_N(b̄)` (`IndDBnd0`)

For `b̄ = h⁻¹ shlHint`, centred in both variables and square integrable under `μ ⊗ μ`, the pair
average `B_N(b̄) = N⁻¹ Σ_{i<j} b̄(z_i,z_j)` satisfies, by `inda_A0` and Jensen's inequality for the
probability measure `G_s`,
`‖B_N(b̄)‖_{L¹(G_s)} ≤ (∫ b̄² d(μ⊗μ))^{1/2} ≤ C h^{-1/2} r^d`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- `L¹` norm bounded by the `L²` norm of a square integrable function on a probability space. -/
lemma indd_l1_le_l2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℝ) (hB : MemLp B 2 μ) :
    (∫ ω, |B ω| ∂μ) ^ 2 ≤ ∫ ω, B ω ^ 2 ∂μ := by
  have hv := ProbabilityTheory.variance_nonneg (fun ω => |B ω|) μ
  have hm : MemLp (fun ω => |B ω|) 2 μ := hB.abs
  rw [ProbabilityTheory.variance_eq_sub hm] at hv
  have hsq : ((fun ω => |B ω|) ^ 2 : Ω → ℝ) = fun ω => B ω ^ 2 := by
    funext ω
    simp [Pi.pow_apply, sq_abs]
  rw [hsq] at hv
  simp only [Pi.pow_apply] at hv
  linarith

/-- A pair average with a kernel bounded by `c` is bounded by `N c`. -/
lemma indd_pairAvg_bound {N : ℕ} (P : Phase → Phase → ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ z z' : Phase, |P z z'| ≤ c) (Z : Config N) :
    |pairKernelAverage P Z| ≤ (N : ℝ) * c := by
  unfold pairKernelAverage
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  have hcell : ∀ i j : Fin N, |if i < j then P (Z i) (Z j) else 0| ≤ c := by
    intro i j
    split_ifs
    · exact hc _ _
    · simpa using hc0
  have hb : |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| ≤
      (N : ℝ) * ((N : ℝ) * c) := by
    calc |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
        ≤ ∑ i : Fin N, |∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, c :=
          Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => hcell i j)
      _ = (N : ℝ) * ((N : ℝ) * c) := by
          simp [Finset.sum_const, Finset.card_univ]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = (N : ℝ) * c := by
        rcases Nat.eq_zero_or_pos N with hN | hN
        · simp [hN]
        · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
          rw [inv_mul_cancel_left₀ hN'.ne']

/-- Continuity of the weight-one shell average `shlHint` in the two phase variables. -/
lemma indd_shlHint_continuous {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) (hr : 0 < r)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Continuous (fun p : Phase × Phase => shlHint T h α χ r f Φ s p.1 p.2) := by
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hβc := msh_shell_continuousOn hα hbase hχ hr
  have hΦ := msh_Phi_continuousOn hframe hs'
  have hu : Continuous (fun q : (Phase × Phase) × ℝ => micClamp T (s + q.2)) :=
    (micClamp_continuous T).comp (continuous_const.add continuous_snd)
  have hmemu : ∀ q : (Phase × Phase) × ℝ, micClamp T (s + q.2) ∈ profileTimeInterval T :=
    fun q => micClamp_mem hT _
  have hP1 : ContinuousOn (fun q : (Phase × Phase) × ℝ =>
      Φ (micClamp T (s + q.2)) s q.1.1) univ :=
    hΦ.comp (hu.prodMk (continuous_fst.comp continuous_fst)).continuousOn
      (fun q _ => ⟨hmemu q, mem_univ _⟩)
  have hP2 : ContinuousOn (fun q : (Phase × Phase) × ℝ =>
      Φ (micClamp T (s + q.2)) s q.1.2) univ :=
    hΦ.comp (hu.prodMk (continuous_snd.comp continuous_fst)).continuousOn
      (fun q _ => ⟨hmemu q, mem_univ _⟩)
  have hM : ContinuousOn (fun q : (Phase × Phase) × ℝ =>
      ((micClamp T (s + q.2), (Φ (micClamp T (s + q.2)) s q.1.1,
        Φ (micClamp T (s + q.2)) s q.1.2)) : ℝ × Phase × Phase)) univ :=
    hu.continuousOn.prodMk (hP1.prodMk hP2)
  have hG := hβc.comp hM (fun q _ => ⟨hmemu q, mem_univ _⟩)
  have hGc : Continuous (fun q : (Phase × Phase) × ℝ =>
      shellSymmetrisedKernel α χ r f (micClamp T (s + q.2)) (Φ (micClamp T (s + q.2)) s q.1.1)
        (Φ (micClamp T (s + q.2)) s q.1.2)) :=
    continuousOn_univ.mp hG
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (p : Phase × Phase) (u : ℝ) =>
      shellSymmetrisedKernel α χ r f (micClamp T (s + u)) (Φ (micClamp T (s + u)) s p.1)
        (Φ (micClamp T (s + u)) s p.2)) (by
      have := hGc
      exact this) 0 h
  exact hcont

/-- **Bound (0).** The `L¹(G_s)` norm of `B_N(h⁻¹ shlHint)` is at most `C h^{-1/2} r^d`, when the
`L²` bound of `shlHint` (IndM1) holds. -/
theorem indd_bnd0 {α T h r d C : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hC0 : 0 ≤ C)
    (hL2 : ∀ z : Phase, ∫⁻ z', ENNReal.ofReal (shlHint T h α χ r f Φ s z z' ^ 2)
        ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) :
    ∫ Z : Config N, |pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z|
        ∂(productLaw f s N) ≤ C * h ^ (-(1 / 2 : ℝ)) * r ^ d := by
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
  have hmeas : Measurable (fun p : Phase × Phase => h⁻¹ * shlHint T h α χ r f Φ s p.1 p.2) :=
    hqc.measurable
  have hI : Integrable (fun p : Phase × Phase => (h⁻¹ * shlHint T h α χ r f Φ s p.1 p.2) ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (Cβ ^ 2)
      (Eventually.of_forall fun p => ?_)
    have hb := hqbd p.1 p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (h⁻¹ * shlHint T h α χ r f Φ s p.1 p.2), sq_abs (h⁻¹ * shlHint T h α χ r f Φ s p.1 p.2)]
  have hcL : ∀ y : Phase, ∫ x, h⁻¹ * shlHint T h α χ r f Φ s x y ∂(vlasovMeasure f s) = 0 := by
    intro y
    rw [integral_const_mul, indd_shlHint_centre_first hα hbase hframe hχ hr hh hs y, mul_zero]
  have hcR : ∀ x : Phase, ∫ y, h⁻¹ * shlHint T h α χ r f Φ s x y ∂(vlasovMeasure f s) = 0 := by
    intro x
    rw [integral_const_mul, indd_shlHint_centre_second hα hbase hframe hχ hr hh hs x, mul_zero]
  have hA0 := inda_A0 (N := N) (vlasovMeasure f s)
    (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') hmeas hI hcL hcR
  have hint : ∀ z : Phase, ∫ z', (h⁻¹ * shlHint T h α χ r f Φ s z z') ^ 2 ∂(vlasovMeasure f s) ≤
      h⁻¹ * (C ^ 2 * r ^ (2 * d)) := by
    intro z
    have hi : Integrable (fun z' => shlHint T h α χ r f Φ s z z' ^ 2) (vlasovMeasure f s) := by
      refine Integrable.of_bound
        (((indd_shlHint_continuous hα hbase hframe hχ hr hs).comp
          (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
        ((Cβ * h) ^ 2) (Eventually.of_forall fun z' => ?_)
      have hb := hbdH z z'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (shlHint T h α χ r f Φ s z z'), sq_abs (shlHint T h α χ r f Φ s z z')]
    have hof := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z' => sq_nonneg _)
    have hle : ∫ z', shlHint T h α χ r f Φ s z z' ^ 2 ∂(vlasovMeasure f s) ≤
        C ^ 2 * h * r ^ (2 * d) := by
      have hX : 0 ≤ C ^ 2 * h * r ^ (2 * d) :=
        mul_nonneg (mul_nonneg (sq_nonneg C) hh.le) (Real.rpow_nonneg hr.le _)
      rw [← ENNReal.ofReal_le_ofReal_iff hX, hof]
      exact hL2 z
    calc ∫ z', (h⁻¹ * shlHint T h α χ r f Φ s z z') ^ 2 ∂(vlasovMeasure f s)
        = (h⁻¹) ^ 2 * ∫ z', shlHint T h α χ r f Φ s z z' ^ 2 ∂(vlasovMeasure f s) := by
          simp only [mul_pow]
          rw [integral_const_mul]
      _ ≤ (h⁻¹) ^ 2 * (C ^ 2 * h * r ^ (2 * d)) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = h⁻¹ * (C ^ 2 * r ^ (2 * d)) := by field_simp
  have hq2 : ∫ p, (h⁻¹ * shlHint T h α χ r f Φ s p.1 p.2) ^ 2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ h⁻¹ * (C ^ 2 * r ^ (2 * d)) := by
    rw [integral_prod _ hI]
    calc ∫ x, ∫ y, (h⁻¹ * shlHint T h α χ r f Φ s x y) ^ 2 ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
        ≤ ∫ x, h⁻¹ * (C ^ 2 * r ^ (2 * d)) ∂(vlasovMeasure f s) :=
          integral_mono hI.integral_prod_left (integrable_const _) (fun x => hint x)
      _ = h⁻¹ * (C ^ 2 * r ^ (2 * d)) := by simp
  have hmeasB : Measurable (fun Z : Config N =>
      pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z) :=
    ind_pairAvg_measurable _ hqc
  have hMemLp : MemLp (fun Z : Config N =>
      pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z) 2 (productLaw f s N) :=
    MemLp.of_bound hmeasB.aestronglyMeasurable ((N : ℝ) * Cβ)
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs]
        exact indd_pairAvg_bound _ hCβ0 hqbd Z)
  have hJ := indd_l1_le_l2 (productLaw f s N) _ hMemLp
  have hA0' : ∫ W : Config N, pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') W ^ 2
      ∂(productLaw f s N) ≤ ∫ p, (h⁻¹ * shlHint T h α χ r f Φ s p.1 p.2) ^ 2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := hA0
  have hB2 := le_trans hA0' hq2
  have hK0 : 0 ≤ C * h ^ (-(1 / 2 : ℝ)) * r ^ d :=
    mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hh.le _)) (Real.rpow_nonneg hr.le _)
  have hsq : h⁻¹ * (C ^ 2 * r ^ (2 * d)) = (C * h ^ (-(1 / 2 : ℝ)) * r ^ d) ^ 2 := by
    have e1 : (h ^ (-(1 / 2 : ℝ))) ^ 2 = h⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
      norm_num
      exact Real.rpow_neg_one h
    have e2 : (r ^ d) ^ 2 = r ^ (2 * d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      ring_nf
    rw [mul_pow, mul_pow, e1, e2]
    ring
  have hx0 : 0 ≤ ∫ Z : Config N, |pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z|
      ∂(productLaw f s N) := integral_nonneg fun Z => abs_nonneg _
  have hsq2 := le_trans hJ (le_trans hB2 (le_of_eq hsq))
  nlinarith [hsq2, hK0, hx0]

end RieszChaos.ProofsB
