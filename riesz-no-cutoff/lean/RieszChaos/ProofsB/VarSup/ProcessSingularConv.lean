module

public import RieszChaos.ProofsB.VarSup.ProcessAuxUniform
public import RieszChaos.ProofsB.VarSup.ProcessScaleDeriv
public import RieszChaos.ProofsB.VarSup.ProcessSmoothConv
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Differentiability of the subcritical force convolution (TeX 648–666) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

private noncomputable def kernelD (α : ℝ) (x : Pos) : Pos →L[ℝ] Pos := by
  classical
  exact if x = 0 then 0 else fderiv ℝ (rieszKernel α) x

private theorem kernelD_meas (α : ℝ) : Measurable (kernelD α) := by
  classical
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_fderiv ℝ _)

private theorem kernelD_bound (h1 : 1 < α) (x : Pos) :
    ‖kernelD α x‖ ≤ (2+α) * ‖rieszKernel (α+1) x‖ := by
  by_cases hz : x = 0
  · simp [hz,kernelD,rieszKernel_zero]
  rw [kernelD,ite_eq_right hz,norm_rieszKernel _ hz,add_comm α 1]
  exact norm_fderiv_rieszKernel_le h1 hz

private theorem conv_meas {W : Phase → Pos →L[ℝ] ℝ} (hm : Measurable W)
    {K : Pos → Pos} (hk : Measurable K) (x : Pos) :
    Measurable (fun y : Phase => W y (K (y.1 - x))) := by
  have h : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.measurable.comp (hm.prodMk (hk.comp (measurable_fst.sub measurable_const)))

private theorem convD_meas {W : Phase → Pos →L[ℝ] ℝ} (hm : Measurable W)
    {K : Pos → Pos →L[ℝ] Pos} (hk : Measurable K) (x : Pos) :
    Measurable (fun y : Phase => -(W y ∘L K (y.1 - x))) := by
  have h : Continuous (fun p : (Pos →L[ℝ] ℝ) × (Pos →L[ℝ] Pos) => -(p.1 ∘L p.2)) :=
    (continuous_fst.clm_comp continuous_snd).neg
  exact h.measurable.comp (hm.prodMk (hk.comp (measurable_fst.sub measurable_const)))

private theorem convD_bound {W : Phase → Pos →L[ℝ] ℝ} {B C : ℝ} (hB : 0 ≤ B)
    (hw : ∀ y, ‖W y‖ ≤ B) {K : Pos → Pos →L[ℝ] Pos}
    (hk : ∀ x, ‖K x‖ ≤ C * ‖rieszKernel (α+1) x‖) (x : Pos) (y : Phase) :
    ‖-(W y ∘L K (y.1 - x))‖ ≤ B * C * ‖rieszKernel (α+1) (y.1 - x)‖ := by
  rw [norm_neg,mul_assoc]
  exact ((W y).opNorm_comp_le _).trans (mul_le_mul (hw y) (hk _) (norm_nonneg _) hB)

private theorem convD_limit (hf : BaseProfile α T f)
    (h1 : 1 < α) (h2 : α < 2) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {W : Phase → Pos →L[ℝ] ℝ} (hm : Measurable W) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ y, ‖W y‖ ≤ B) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop (𝓝 0)) :
    TendstoUniformly
      (fun n => varSupConvD (vlasovMeasure f s) W (fderiv ℝ (regularisedKernel α χ (R n))))
      (varSupConvD (vlasovMeasure f s) W (kernelD α)) atTop := by
  obtain ⟨C,hC,hk⟩ := varSup_scale_deriv h1 hχ
  have hγ : IsRieszExponent (α + 1) := ⟨by linarith,by linarith⟩
  refine varSup_aux_uniform hf hγ hs hR hr
    (G := fun n x (y : Phase) => -(W y ∘L fderiv ℝ (regularisedKernel α χ (R n)) (y.1 - x)))
    (F := fun x (y : Phase) => -(W y ∘L kernelD α (y.1 - x)))
    (fun n x => (convD_meas hm (measurable_fderiv ℝ (regularisedKernel α χ (R n))) x).aestronglyMeasurable)
    (fun x => (convD_meas hm (kernelD_meas α) x).aestronglyMeasurable)
    (by positivity : 0 ≤ B * max C (2+α)) ?_ ?_ ?_
  · intro n
    exact convD_bound hB hw (fun x => (hk (R n) (hR n) x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  · exact convD_bound hB hw (fun x => (kernelD_bound h1 x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  · intro n x y hy
    have he : regularisedKernel α χ (R n) =ᶠ[𝓝 (y.1 - x)] rieszKernel α := by
      filter_upwards [(continuous_norm.tendsto (y.1 - x)).eventually_const_lt hy] with z hz
      exact rk_regKernel_eq_riesz_of_two_mul_le hχ (hR n) hz.le
    have hn : y.1 - x ≠ 0 := norm_pos_iff.mp ((mul_pos zero_lt_two (hR n) : 0 < 2 * R n).trans hy)
    rw [he.fderiv_eq,kernelD,ite_eq_right hn]


private theorem conv_cd (hf : BaseProfile α T f)
    (h1 : 1 < α) (h2 : α < 2) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {W : Phase → Pos →L[ℝ] ℝ} (hm : Measurable W) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ y, ‖W y‖ ≤ B) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop (𝓝 0)) :
    let μ := vlasovMeasure f s
    ContDiff ℝ 1 (varSupConv μ W (rieszKernel α)) ∧
      fderiv ℝ (varSupConv μ W (rieszKernel α)) = varSupConvD μ W (kernelD α) := by
  intro μ
  let _ : IsProbabilityMeasure μ := be_prob_vlasov hf hs
  have hα : IsRieszExponent α := ⟨h1,by linarith⟩
  let K (n : ℕ) := regularisedKernel α χ (R n)
  have hK (n : ℕ) : ContDiff ℝ 1 (K n) := rk_regKernel_contDiff h1 hχ (hR n)
  have hk (n : ℕ) (x : Pos) : ‖K n x‖ ≤ ‖rieszKernel α x‖ := by
    obtain ⟨hl,hu⟩ := hχ.mem_Icc (div_nonneg (norm_nonneg x) (hR n).le)
    rw [show K n x = _ from regularisedKernel_of_pos (hR n) x,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  obtain ⟨_,_,hi⟩ := varSup_aux_row hf hα
  have hc (n : ℕ) : (∀ x, HasFDerivAt (varSupConv μ W (K n))
      (varSupConvD μ W (fderiv ℝ (K n)) x) x) ∧
        Continuous (varSupConvD μ W (fderiv ℝ (K n))) := by
    obtain ⟨C,hC,hk'⟩ := rk_regKernel_fderiv_bound h1 hχ (hR n)
    apply varSup_smooth_conv hm hB hw (hK n) hC hk'
    intro x
    refine (hi s hs x).1.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (((hK n).continuous.measurable.comp
        (measurable_fst.sub measurable_const)).norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hk n _
  have hval : TendstoUniformly (fun n => varSupConv μ W (K n))
      (varSupConv μ W (rieszKernel α)) atTop := by
    refine varSup_aux_uniform hf hα hs hR hr
      (G := fun n x (y : Phase) => W y (K n (y.1 - x)))
      (F := fun x (y : Phase) => W y (rieszKernel α (y.1 - x)))
      (fun n x => (conv_meas hm (hK n).continuous.measurable x).aestronglyMeasurable)
      (fun x => (conv_meas hm (pr_rieszKernel_measurable α) x).aestronglyMeasurable)
      hB ?_ ?_ ?_
    · intro n x y
      exact ((W y).le_opNorm _).trans (mul_le_mul (hw y) (hk n _) (norm_nonneg _) hB)
    · intro x y
      exact ((W y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hw y) (norm_nonneg _))
    · intro n x y hy
      rw [show K n (y.1-x) = _ from rk_regKernel_eq_riesz_of_two_mul_le hχ (hR n) hy.le]
  have hd := convD_limit hf h1 h2 hs hm hB hw hχ hR hr
  have h := hasFDerivAt_of_tendstoUniformly hd
    (fun n x => (hc n).1 x) (fun x => hval.tendsto_at x)
  have he := funext fun x => (h x).fderiv
  exact ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (h x).differentiableAt,by
    rw [he]; exact hd.continuous (Eventually.of_forall fun n => (hc n).2).frequently⟩,he⟩

/-- Convolution with a bounded measurable linear form gains one spatial
derivative whenever the singularity after differentiation remains locally
integrable. The bound is uniform in time and linear in the weight. -/
theorem varSup_singular_conv (hf : BaseProfile α T f) (h1 : 1 < α) (h2 : α < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ (W : Phase → Pos →L[ℝ] ℝ),
      Measurable W → ∀ B : ℝ, 0 ≤ B → (∀ y, ‖W y‖ ≤ B) →
      let G := varSupConv (vlasovMeasure f s) W (rieszKernel α)
      ContDiff ℝ 1 G ∧ ∀ x, ‖fderiv ℝ G x‖ ≤ C * B := by
  have hγ : IsRieszExponent (α+1) := ⟨by linarith,by linarith⟩
  obtain ⟨M,hM,hk⟩ := varSup_aux_row hf hγ
  refine ⟨(2+α)*M,by positivity,?_⟩
  intro s hs W hm B hB hw G
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  let R (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr : Tendsto R atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hc,he⟩ := conv_cd hf h1 h2 hs hm hB hw hχ (R := R) (fun n => by unfold R; positivity) hr
  refine ⟨hc,fun x => ?_⟩
  dsimp only [G]
  rw [he,varSupConvD]
  refine (norm_integral_le_of_norm_le ((hk s hs x).1.const_mul (B * (2+α)))
    (ae_of_all _ (convD_bound hB hw (kernelD_bound h1) x))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hk s hs x).2 (by positivity : 0 ≤ B * (2+α))).trans_eq
    (by ring)

end RieszChaos.ProofsB
