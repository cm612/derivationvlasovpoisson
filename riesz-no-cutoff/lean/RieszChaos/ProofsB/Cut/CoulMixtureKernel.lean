module

public import RieszChaos.ProofsB.Cut.DiscardMixtureBounds
public import RieszChaos.ProofsB.Cut.CoulShellSource
public import RieszChaos.ProofsB.Cut.CoulSmallWitness
public import RieszChaos.ProofsB.MshKernel

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

theorem cut_coul_mix_integrable (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (N : ℕ) (t : ℝ)
    (ht : t ∈ profileTimeInterval D.T) : Integrable (D.F N t) := by
  obtain ⟨C,hC,H⟩ := cut_mix_density_bracket D hm 8
  have hJ : Integrable (fun z : Phase => japaneseBracket z ^ (-(8:ℝ))) :=
    pr_jb_rpow_integrable (r := 8) (by norm_num)
  refine (hJ.const_mul C).mono' ?_ (ae_of_all _ fun z => ?_)
  · obtain ⟨G,hpos,hcd,_,_,_,_,_,hF⟩ := hm.mixture
    have hmG : Measurable (fun z => G (D.flow.Φ 0 t z)) :=
      hcd.continuous.measurable.comp (D.frame.pushes_measure_backward t ht).measurable
    have hd : Measurable (fun z => (1-cut_mix_rate N)*D.g t z+cut_mix_rate N*G (D.flow.Φ 0 t z)) :=
      (measurable_const.mul (hm.schwartz.contDiff t ht).continuous.measurable).add
        (measurable_const.mul hmG)
    exact hd.aestronglyMeasurable.congr (ae_of_all _ fun z => (hF N t z ht).symm)
  · obtain ⟨hn,hb⟩ := H N t ht z
    rw [Real.norm_of_nonneg hn]
    simpa only [Nat.cast_ofNat] using hb

theorem cut_coul_mix_spatial_integrable (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (N : ℕ) (t : ℝ)
    (ht : t ∈ profileTimeInterval D.T) : Integrable (spatialDensity (D.F N) t) := by
  have hf := cut_coul_mix_integrable D hm N t ht
  rw [Measure.volume_eq_prod] at hf
  exact hf.integral_prod_left

theorem cut_coul_reg_spatial_integrable {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {f : ℝ → Phase → ℝ} {s : ℝ} (hf : Integrable (spatialDensity f s)) (x : Pos) :
    Integrable (fun y => spatialDensity f s y • regularisedKernel α χ R (x-y)) := by
  have hk : Measurable (fun y : Pos => regularisedKernel α χ R (x-y)) :=
    (pr_regKernel_measurable (α := α) hχ hR).comp (measurable_const.sub measurable_id)
  refine (hf.norm.const_mul (R^(-α))).mono'
    (hf.aestronglyMeasurable.smul hk.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_smul,mul_comm (R^(-α))]
  exact mul_le_mul_of_nonneg_left (pr_regKernel_bound hα hχ hR _) (norm_nonneg _)

theorem cut_coul_shell_difference_of_integrable {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {f : ℝ → Phase → ℝ} {s : ℝ} (hf : Integrable (spatialDensity f s)) (z w : Phase) :
    shellSymmetrisedKernel α χ r f s z w =
      bKernel (regularisedLinearisedKernel α χ (r/2) f) s z w -
        bKernel (regularisedLinearisedKernel α χ r f) s z w := by
  have hE (x : Pos) : shellRieszField α χ r f s x =
      regularisedRieszField α χ (r/2) f s x - regularisedRieszField α χ r f s x := by
    unfold shellRieszField regularisedRieszField
    rw [← integral_sub (cut_coul_reg_spatial_integrable hα hχ (half_pos hr) hf x)
      (cut_coul_reg_spatial_integrable hα hχ hr hf x)]
    congr 1
    funext y
    rw [msh_shellRieszKernel_eq_sub,smul_sub]
  have hK (z w : Phase) : shellLinearisedKernel α χ r f s z w =
      regularisedLinearisedKernel α χ (r/2) f s z w -
        regularisedLinearisedKernel α χ r f s z w := by
    unfold shellLinearisedKernel regularisedLinearisedKernel regularisedForceKernel
    simp only [hE,msh_shellRieszKernel_eq_sub,inner_sub_right]
    ring
  unfold shellSymmetrisedKernel bKernel symmetrisedKernel transposedKernel
  simp only [hK]
  ring

theorem cut_coul_shell_telescope_of_integrable {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Integrable (spatialDensity f s)) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {N : ℕ} (hN : 1 ≤ N) (z w : Phase) :
    bKernel (linearisedKernel 2 f) s z w =
      cut_coul_shell_kernel f χ N s z w + cut_coul_small_source f χ N s z w +
        bKernel (regularisedLinearisedKernel 2 χ (cut_coul_shell_top_at N) f) s z w := by
  let R := cut_coul_shell_top_at N
  have hR : 0 < R := (cut_coul_shell_outer_scale hN).1
  let K := fun r => bKernel (regularisedLinearisedKernel 2 χ r f) s z w
  have hT (n : ℕ) : (∑ k ∈ Finset.range n,
      shellSymmetrisedKernel 2 χ (R/(2:ℝ)^k) f s z w) = K (R/(2:ℝ)^n) - K R := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      have hp : 0 < R/(2:ℝ)^n := by positivity
      have hh := cut_coul_shell_difference_of_integrable
        (show IsRieszExponent (2:ℝ) by constructor <;> norm_num) hχ hp hf z w
      have he : R/(2:ℝ)^n/2 = R/(2:ℝ)^(n+1) := by rw [pow_succ,div_div]
      rw [hh,he]
      unfold K
      ring
  have hA : R/(2:ℝ)^cut_coul_shell_count_at N = signRstar scalesRowCoulomb N :=
    cut_coul_shell_anchor N
  have h := hT (cut_coul_shell_count_at N)
  rw [hA] at h
  change cut_coul_shell_kernel f χ N s z w = _ at h
  rw [h]
  unfold K cut_coul_small_source
  ring

end RieszChaos.ProofsB
