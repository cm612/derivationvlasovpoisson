module

public import RieszChaos.ProofsB.Cut.OuterAnnulusBounded
public import RieszChaos.ProofsB.IndDbFinal
public import RieszChaos.ProofsB.IndDCentre

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology
open scoped ENNReal

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

/-- The offset average before division by the time window. -/
noncomputable def cut_outer_annulus_unweighted (T h α : ℝ) (χ : ℝ → ℝ) (a r : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z w : Phase) : ℝ :=
  ∫ u in (0:ℝ)..h, bKernel (cut_annulus_pair α χ a r f) (micClamp T (s+u))
    (Φ (micClamp T (s+u)) s z) (Φ (micClamp T (s+u)) s w)

theorem cut_outer_annulus_mean_second {α T h a r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    ∫ z', cut_outer_annulus_unweighted T h α χ a r f Φ s z z' ∂(vlasovMeasure f s) = 0 := by
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨C, hC0, hC⟩ := cut_outer_annulus_bounded hα hbase hχ ha har
  have hβb : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      |bKernel (cut_annulus_pair α χ a r f) t z z'| ≤ C := by
    intro t ht z z'
    exact hC t ht z z'
  have hfub := indd_fub_weight_one hT hframe hh (cut_outer_annulus_continuousOn hα hbase hχ ha har) hβb hs' z
  have hsw := integral_integral_swap (f := fun (x : Phase) (u : ℝ) =>
      bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u)) (Φ (micClamp T (s + u)) s z)
        (Φ (micClamp T (s + u)) s x)) hfub
  have hcent : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f t) (bKernel (cut_annulus_pair α χ a r f) t) :=
    fun t ht => cut_outer_annulus_centred hα hbase hχ ha har ht
  have hz : ∀ u : ℝ, ∫ x, bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u))
      (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s x) ∂(vlasovMeasure f s) = 0 :=
    fun u => indd_key_centre hT hframe hcent
      (fun t ht w => (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har ht w).differentiableAt) hs' (micClamp T (s + u))
      (micClamp_mem hT _) (Φ (micClamp T (s + u)) s z)
  unfold cut_outer_annulus_unweighted
  simp only [intervalIntegral.integral_of_le hh.le]
  rw [hsw]
  simp only [hz, integral_zero]

/-- **Centring of `shlHint` in the first variable**, by the symmetry of the shell kernel. -/
theorem cut_outer_annulus_mean_first {α T h a r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) T) (z' : Phase) :
    ∫ z, cut_outer_annulus_unweighted T h α χ a r f Φ s z z' ∂(vlasovMeasure f s) = 0 := by
  have hsymH : ∀ z z' : Phase, cut_outer_annulus_unweighted T h α χ a r f Φ s z z' = cut_outer_annulus_unweighted T h α χ a r f Φ s z' z := by
    intro z z'
    unfold cut_outer_annulus_unweighted
    congr 1
    funext u
    exact add_comm _ _
  have hfn : (fun z => cut_outer_annulus_unweighted T h α χ a r f Φ s z z') =
      fun z => cut_outer_annulus_unweighted T h α χ a r f Φ s z' z := funext fun z => hsymH z z'
  simp only [hfn]
  exact cut_outer_annulus_mean_second hα hbase hframe hχ ha har hh hs z'
lemma cut_outer_annulus_mean_cont {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Continuous (fun p : Phase × Phase => cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2) := by
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hβc := cut_outer_annulus_continuousOn hα hbase hχ ha har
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
      bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + q.2)) (Φ (micClamp T (s + q.2)) s q.1.1)
        (Φ (micClamp T (s + q.2)) s q.1.2)) :=
    continuousOn_univ.mp hG
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (p : Phase × Phase) (u : ℝ) =>
      bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u)) (Φ (micClamp T (s + u)) s p.1)
        (Φ (micClamp T (s + u)) s p.2)) (by
      have := hGc
      exact this) 0 h
  exact hcont

set_option maxHeartbeats 700000 in
/-- **Bound (0).** The `L¹(G_s)` norm of `B_N(h⁻¹ shlHint)` is at most `C h^{-1/2} r^d`, when the
`L²` bound of `shlHint` (IndM1) holds. -/
theorem cut_outer_annulus_mean_bound {α T h a r d C : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hC0 : 0 ≤ C)
    (hL2 : ∀ z : Phase, ∫⁻ z', ENNReal.ofReal (cut_outer_annulus_unweighted T h α χ a r f Φ s z z' ^ 2)
        ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * d))) :
    ∫ Z : Config N, |pairKernelAverage (fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') Z|
        ∂(productLaw f s N) ≤ C * h ^ (-(1 / 2 : ℝ)) * r ^ d := by
  have hr := ha.trans_le har
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  haveI : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hbase.isProbabilityMeasure_vlasovMeasure hframe hs')
  obtain ⟨Cβ, hCβ0, hCβ⟩ := cut_outer_annulus_bounded hα hbase hχ ha har
  have hbdH : ∀ z z' : Phase, |cut_outer_annulus_unweighted T h α χ a r f Φ s z z'| ≤ Cβ * h := by
    intro z z'
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := Cβ)
      (f := fun u => bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))
      (fun u _ => by rw [Real.norm_eq_abs]; exact hCβ _ (micClamp_mem hT _) _ _)
    rw [sub_zero, abs_of_pos hh, Real.norm_eq_abs] at this
    exact this
  have hqbd : ∀ z z' : Phase, |h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z'| ≤ Cβ := by
    intro z z'
    rw [abs_mul, abs_of_pos (inv_pos.2 hh)]
    calc h⁻¹ * |cut_outer_annulus_unweighted T h α χ a r f Φ s z z'| ≤ h⁻¹ * (Cβ * h) :=
          mul_le_mul_of_nonneg_left (hbdH z z') (inv_nonneg.2 hh.le)
      _ = Cβ := by field_simp
  have hqc : Continuous (fun p : Phase × Phase => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2) :=
    continuous_const.mul (cut_outer_annulus_mean_cont hα hbase hframe hχ ha har hs)
  have hmeas : Measurable (fun p : Phase × Phase => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2) :=
    hqc.measurable
  have hI : Integrable (fun p : Phase × Phase => (h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2) ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (Cβ ^ 2)
      (Eventually.of_forall fun p => ?_)
    have hb := hqbd p.1 p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2), sq_abs (h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2)]
  have hcL : ∀ y : Phase, ∫ x, h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s x y ∂(vlasovMeasure f s) = 0 := by
    intro y
    rw [integral_const_mul, cut_outer_annulus_mean_first hα hbase hframe hχ ha har hh hs y, mul_zero]
  have hcR : ∀ x : Phase, ∫ y, h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s x y ∂(vlasovMeasure f s) = 0 := by
    intro x
    rw [integral_const_mul, cut_outer_annulus_mean_second hα hbase hframe hχ ha har hh hs x, mul_zero]
  have hA0 := inda_A0 (N := N) (vlasovMeasure f s)
    (fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') hmeas hI hcL hcR
  have hint : ∀ z : Phase, ∫ z', (h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') ^ 2 ∂(vlasovMeasure f s) ≤
      h⁻¹ * (C ^ 2 * r ^ (2 * d)) := by
    intro z
    have hi : Integrable (fun z' => cut_outer_annulus_unweighted T h α χ a r f Φ s z z' ^ 2) (vlasovMeasure f s) := by
      refine Integrable.of_bound
        (((cut_outer_annulus_mean_cont hα hbase hframe hχ ha har hs).comp
          (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
        ((Cβ * h) ^ 2) (Eventually.of_forall fun z' => ?_)
      have hb := hbdH z z'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (cut_outer_annulus_unweighted T h α χ a r f Φ s z z'), sq_abs (cut_outer_annulus_unweighted T h α χ a r f Φ s z z')]
    have hof := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z' => sq_nonneg _)
    have hle : ∫ z', cut_outer_annulus_unweighted T h α χ a r f Φ s z z' ^ 2 ∂(vlasovMeasure f s) ≤
        C ^ 2 * h * r ^ (2 * d) := by
      have hX : 0 ≤ C ^ 2 * h * r ^ (2 * d) :=
        mul_nonneg (mul_nonneg (sq_nonneg C) hh.le) (Real.rpow_nonneg hr.le _)
      rw [← ENNReal.ofReal_le_ofReal_iff hX, hof]
      exact hL2 z
    calc ∫ z', (h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') ^ 2 ∂(vlasovMeasure f s)
        = (h⁻¹) ^ 2 * ∫ z', cut_outer_annulus_unweighted T h α χ a r f Φ s z z' ^ 2 ∂(vlasovMeasure f s) := by
          simp only [mul_pow]
          rw [integral_const_mul]
      _ ≤ (h⁻¹) ^ 2 * (C ^ 2 * h * r ^ (2 * d)) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = h⁻¹ * (C ^ 2 * r ^ (2 * d)) := by field_simp
  have hq2 : ∫ p, (h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2) ^ 2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ h⁻¹ * (C ^ 2 * r ^ (2 * d)) := by
    rw [integral_prod _ hI]
    calc ∫ x, ∫ y, (h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s x y) ^ 2 ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
        ≤ ∫ x, h⁻¹ * (C ^ 2 * r ^ (2 * d)) ∂(vlasovMeasure f s) :=
          integral_mono hI.integral_prod_left (integrable_const _) (fun x => hint x)
      _ = h⁻¹ * (C ^ 2 * r ^ (2 * d)) := by simp
  have hmeasB : Measurable (fun Z : Config N =>
      pairKernelAverage (fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') Z) :=
    ind_pairAvg_measurable _ hqc
  have hMemLp : MemLp (fun Z : Config N =>
      pairKernelAverage (fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') Z) 2 (productLaw f s N) :=
    MemLp.of_bound hmeasB.aestronglyMeasurable ((N : ℝ) * Cβ)
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs]
        exact indd_pairAvg_bound _ hCβ0 hqbd Z)
  have hJ := indd_l1_le_l2 (productLaw f s N) _ hMemLp
  have hA0' : ∫ W : Config N, pairKernelAverage (fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') W ^ 2
      ∂(productLaw f s N) ≤ ∫ p, (h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2) ^ 2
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
  have hx0 : 0 ≤ ∫ Z : Config N, |pairKernelAverage (fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') Z|
      ∂(productLaw f s N) := integral_nonneg fun Z => abs_nonneg _
  have hsq2 := le_trans hJ (le_trans hB2 (le_of_eq hsq))
  nlinarith [hsq2, hK0, hx0]
theorem cut_outer_annulus_mean_integrable {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun Z : Config N =>
      pairKernelAverage (fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') Z) (productLaw f s N) := by
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  haveI : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hbase.isProbabilityMeasure_vlasovMeasure hframe hs')
  obtain ⟨Cβ, hCβ0, hCβ⟩ := cut_outer_annulus_bounded hα hbase hχ ha har
  have hbdH : ∀ z z' : Phase, |cut_outer_annulus_unweighted T h α χ a r f Φ s z z'| ≤ Cβ * h := by
    intro z z'
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := Cβ)
      (f := fun u => bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))
      (fun u _ => by rw [Real.norm_eq_abs]; exact hCβ _ (micClamp_mem hT _) _ _)
    rw [sub_zero, abs_of_pos hh, Real.norm_eq_abs] at this
    exact this
  have hqbd : ∀ z z' : Phase, |h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z'| ≤ Cβ := by
    intro z z'
    rw [abs_mul, abs_of_pos (inv_pos.2 hh)]
    calc h⁻¹ * |cut_outer_annulus_unweighted T h α χ a r f Φ s z z'| ≤ h⁻¹ * (Cβ * h) :=
          mul_le_mul_of_nonneg_left (hbdH z z') (inv_nonneg.2 hh.le)
      _ = Cβ := by field_simp
  have hqc : Continuous (fun p : Phase × Phase => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s p.1 p.2) :=
    continuous_const.mul (cut_outer_annulus_mean_cont hα hbase hframe hχ ha har hs)
  exact ind_pairAvg_integrable _ hqc hCβ0 hqbd



end RieszChaos.ProofsB
