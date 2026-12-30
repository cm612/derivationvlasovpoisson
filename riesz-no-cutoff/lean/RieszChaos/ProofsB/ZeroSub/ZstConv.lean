module

public import RieszChaos.ProofsB.VarSup.ProcessSingularConv

@[expose] public section

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped Topology

namespace RieszChaos.ProofsB

/-- Uniform integrability of the translated singular kernel for all admissible exponents. -/
def ZstKernelRows (μ : Measure Phase) : Prop :=
  ∀ β, IsRieszExponent β → ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Pos,
    Integrable (fun y : Phase => ‖rieszKernel β (y.1 - x)‖) μ ∧
    (∫ y : Phase, ‖rieszKernel β (y.1 - x)‖ ∂μ) ≤ M

/-- This estimate works for scalar and operator-valued convolutions. The
approximants and the limit need only satisfy the same integrable majorant
and agree outside twice the cutoff radius. -/
theorem zst_aux_uniform {γ : ℝ} {μ : Measure Phase}
    (hrow : ∀ β, IsRieszExponent β → ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Pos,
      Integrable (fun y : Phase => ‖rieszKernel β (y.1 - x)‖) μ ∧
      (∫ y : Phase, ‖rieszKernel β (y.1 - x)‖ ∂μ) ≤ M)
    (hγ : IsRieszExponent γ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop (𝓝 0))
    {G : ℕ → Pos → Phase → E} {F : Pos → Phase → E}
    (hg : ∀ n x, AEStronglyMeasurable (G n x) μ)
    (hm : ∀ x, AEStronglyMeasurable (F x) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n x (y : Phase), ‖G n x y‖ ≤ C * ‖rieszKernel γ (y.1 - x)‖)
    (ha : ∀ x (y : Phase), ‖F x y‖ ≤ C * ‖rieszKernel γ (y.1 - x)‖)
    (he : ∀ n x (y : Phase), 2 * R n < ‖y.1 - x‖ → G n x y = F x y) :
    TendstoUniformly (fun n x => ∫ y, G n x y ∂μ)
      (fun x => ∫ y, F x y ∂μ) atTop := by
  obtain ⟨β,hb₁,hb₂⟩ := exists_between hγ.2
  have hβ : IsRieszExponent β := ⟨hγ.1.trans hb₁,hb₂⟩
  obtain ⟨M,hM,hk⟩ := hrow β hβ
  obtain ⟨_,_,hgk⟩ := hrow γ hγ
  let a (n : ℕ) := (2*C) * ((2 * R n) ^ (β - γ))
  have hd := sub_pos.mpr hb₁
  have ht : Tendsto (fun n => a n * M) atTop (𝓝 0) := by
    have h := ((hr.const_mul 2).rpow_const (p := β - γ) (Or.inr hd.le))
    simpa [a, Real.zero_rpow hd.ne'] using (h.const_mul (2*C)).mul_const M
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro x
  have hp := hR n
  have ha0 : 0 ≤ a n := by unfold a; positivity
  have hi := (hgk x).1.const_mul C
  have hf' := hi.mono' (hm x) (ae_of_all _ (ha x))
  have hg' := hi.mono' (hg n x) (ae_of_all _ (hb n x))
  rw [dist_eq_norm,← integral_sub hf' hg']
  refine lt_of_le_of_lt ?_ hn
  have hi' := (hk x).1.const_mul (a n)
  refine (norm_integral_le_of_norm_le hi' (ae_of_all _ fun y => ?_)).trans ?_
  · by_cases hy : 2 * R n < ‖y.1 - x‖
    · rw [he n x y hy, sub_self,norm_zero]
      exact mul_nonneg ha0 (norm_nonneg _)
    have hw := varSup_riesz_gain hb₁ (by positivity : 0 < 2 * R n) (not_lt.mp hy)
    calc
      _ ≤ _ := (norm_sub_le (F x y) (G n x y)).trans (add_le_add (ha x y) (hb n x y))
      _ = 2*C * ‖rieszKernel γ (y.1 - x)‖ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*C)).trans_eq
        (mul_assoc _ _ _).symm
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hk x).2 ha0

/-- A smooth kernel with uniformly bounded derivative can be differentiated
under the convolution integral. The resulting derivative is continuous. -/
theorem zst_smooth_conv {μ : Measure Phase} [IsFiniteMeasure μ]
    {W : Phase → Pos →L[ℝ] ℝ} (hm : Measurable W)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ y, ‖W y‖ ≤ B)
    {K : Pos → Pos} (hc : ContDiff ℝ 1 K)
    {C : ℝ} (hC : 0 ≤ C) (hk : ∀ x, ‖fderiv ℝ K x‖ ≤ C)
    (hi : ∀ x : Pos, Integrable (fun y : Phase => ‖K (y.1 - x)‖) μ) :
    (∀ x, HasFDerivAt (varSupConv μ W K) (varSupConvD μ W (fderiv ℝ K) x) x) ∧
      Continuous (varSupConvD μ W (fderiv ℝ K)) := by
  let J := fderiv ℝ K
  let F (x : Pos) (y : Phase) := W y (K (y.1 - x))
  let G (x : Pos) (y : Phase) := -(W y ∘L J (y.1 - x))
  have hJ : Continuous J := hc.continuous_fderiv (by norm_num)
  have hF (x : Pos) : Measurable (F x) := by
    have hEval : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hEval.measurable.comp (hm.prodMk (hc.continuous.measurable.comp
      (measurable_fst.sub measurable_const)))
  have hG (x : Pos) : Measurable (G x) := by
    have hComp : Continuous (fun p : (Pos →L[ℝ] ℝ) × (Pos →L[ℝ] Pos) => -(p.1 ∘L p.2)) :=
      (continuous_fst.clm_comp continuous_snd).neg
    exact hComp.measurable.comp (hm.prodMk (hJ.measurable.comp
      (measurable_fst.sub measurable_const)))
  have hFint (x : Pos) : Integrable (F x) μ := by
    refine ((hi x).const_mul B).mono' (hF x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    exact ((W y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hw y) (norm_nonneg _))
  have hGbound (x : Pos) (y : Phase) : ‖G x y‖ ≤ B * C := by
    dsimp only [G]
    rw [norm_neg]
    exact ((W y).opNorm_comp_le _).trans (mul_le_mul (hw y) (hk _) (norm_nonneg _) hB)
  have hderiv (x : Pos) (y : Phase) : HasFDerivAt (fun u => F u y) (G x y) x := by
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y.1
    have hK := ((hc.differentiable (by norm_num)) (y.1 - x)).hasFDerivAt
    have hcomp := (W y).hasFDerivAt.comp x (hK.comp x hsub)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id, F, G, J] using hcomp
  refine ⟨?_, ?_⟩
  · intro x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := F) (F' := G)
      (s := univ) (x₀ := x) (bound := fun _ => B * C) univ_mem
      (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
      (hFint x) (hG x).aestronglyMeasurable
      (ae_of_all _ fun y u _ => hGbound u y) (integrable_const _)
      (ae_of_all _ fun y u _ => hderiv u y)
  · exact continuous_of_dominated (F := G) (bound := fun _ => B * C)
      (fun x => (hG x).aestronglyMeasurable) (fun x => ae_of_all _ (hGbound x))
      (integrable_const _) (ae_of_all _ fun y =>
        (continuous_const.clm_comp (hJ.comp (continuous_const.sub continuous_id))).neg)

variable {α : ℝ} {μ : Measure Phase} [IsFiniteMeasure μ]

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

private theorem convD_limit (hrow : ZstKernelRows μ)
    (h1 : 1 < α) (h2 : α < 2)
    {W : Phase → Pos →L[ℝ] ℝ} (hm : Measurable W) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ y, ‖W y‖ ≤ B) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop (𝓝 0)) :
    TendstoUniformly
      (fun n => varSupConvD μ W (fderiv ℝ (regularisedKernel α χ (R n))))
      (varSupConvD μ W (kernelD α)) atTop := by
  obtain ⟨C,hC,hk⟩ := varSup_scale_deriv h1 hχ
  have hγ : IsRieszExponent (α + 1) := ⟨by linarith,by linarith⟩
  refine zst_aux_uniform hrow hγ hR hr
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


private theorem conv_cd (hrow : ZstKernelRows μ)
    (h1 : 1 < α) (h2 : α < 2)
    {W : Phase → Pos →L[ℝ] ℝ} (hm : Measurable W) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ y, ‖W y‖ ≤ B) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop (𝓝 0)) :
    ContDiff ℝ 1 (varSupConv μ W (rieszKernel α)) ∧
      fderiv ℝ (varSupConv μ W (rieszKernel α)) = varSupConvD μ W (kernelD α) := by
  have hα : IsRieszExponent α := ⟨h1,by linarith⟩
  let K (n : ℕ) := regularisedKernel α χ (R n)
  have hK (n : ℕ) : ContDiff ℝ 1 (K n) := rk_regKernel_contDiff h1 hχ (hR n)
  have hk (n : ℕ) (x : Pos) : ‖K n x‖ ≤ ‖rieszKernel α x‖ := by
    obtain ⟨hl,hu⟩ := hχ.mem_Icc (div_nonneg (norm_nonneg x) (hR n).le)
    rw [show K n x = _ from regularisedKernel_of_pos (hR n) x,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  obtain ⟨_,_,hi⟩ := hrow α hα
  have hc (n : ℕ) : (∀ x, HasFDerivAt (varSupConv μ W (K n))
      (varSupConvD μ W (fderiv ℝ (K n)) x) x) ∧
        Continuous (varSupConvD μ W (fderiv ℝ (K n))) := by
    obtain ⟨C,hC,hk'⟩ := rk_regKernel_fderiv_bound h1 hχ (hR n)
    apply zst_smooth_conv hm hB hw (hK n) hC hk'
    intro x
    refine (hi x).1.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (((hK n).continuous.measurable.comp
        (measurable_fst.sub measurable_const)).norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hk n _
  have hval : TendstoUniformly (fun n => varSupConv μ W (K n))
      (varSupConv μ W (rieszKernel α)) atTop := by
    refine zst_aux_uniform hrow hα hR hr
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
  have hd := convD_limit hrow h1 h2 hm hB hw hχ hR hr
  have h := hasFDerivAt_of_tendstoUniformly hd
    (fun n x => (hc n).1 x) (fun x => hval.tendsto_at x)
  have he := funext fun x => (h x).fderiv
  exact ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (h x).differentiableAt,by
    rw [he]; exact hd.continuous (Eventually.of_forall fun n => (hc n).2).frequently⟩,he⟩

/-- Convolution with a bounded measurable linear form gains one spatial
derivative whenever the singularity after differentiation remains locally
integrable. The bound is uniform in time and linear in the weight. -/
theorem zst_singular_conv (hrow : ZstKernelRows μ) (h1 : 1 < α) (h2 : α < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Phase → Pos →L[ℝ] ℝ),
      Measurable W → ∀ B : ℝ, 0 ≤ B → (∀ y, ‖W y‖ ≤ B) →
      let G := varSupConv μ W (rieszKernel α)
      ContDiff ℝ 1 G ∧ ∀ x, ‖fderiv ℝ G x‖ ≤ C * B := by
  have hγ : IsRieszExponent (α+1) := ⟨by linarith,by linarith⟩
  obtain ⟨M,hM,hk⟩ := hrow (α + 1) hγ
  refine ⟨(2+α)*M,by positivity,?_⟩
  intro W hm B hB hw G
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  let R (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr : Tendsto R atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hc,he⟩ := conv_cd hrow h1 h2 hm hB hw hχ (R := R) (fun n => by unfold R; positivity) hr
  refine ⟨hc,fun x => ?_⟩
  dsimp only [G]
  rw [he,varSupConvD]
  refine (norm_integral_le_of_norm_le ((hk x).1.const_mul (B * (2+α)))
    (ae_of_all _ (convD_bound hB hw (kernelD_bound h1) x))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hk x).2 (by positivity : 0 ≤ B * (2+α))).trans_eq
    (by ring)

#print axioms zst_smooth_conv
#print axioms zst_aux_uniform
#print axioms zst_singular_conv

end RieszChaos.ProofsB
