module

public import RieszChaos.ProofsB.Cut.AsmRefTailPoint
public import RieszChaos.ProofsB.Cut.TrpSection
public import RieszChaos.ProofsB.Cut.TrpMixture

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped BigOperators

theorem cut_asm_ref_tail_meas (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s R : ℝ) (hs : s ∈ profileTimeInterval D.T)
    (i j : Fin N) : Measurable (Function.uncurry (cut_asm_ref_tail_weight D n N s R i j)) := by
  have hr := (cut_triple_raw_measurable D n N s hN
    (cut_triple_symbol_continuous D N hN).measurable i j).comp measurable_swap
  have hT : Measurable (cut_asm_visit_clip_tail D s R i j) := by
    unfold cut_asm_visit_clip_tail
    apply Finset.measurable_fun_sum
    intro e _
    let P (Z : Config N) := (Z (cut_twoVisitMark i j e.2), Z e.1)
    have hp : Measurable P := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (((cut_asm_visit_multiplier_cont D hg hN s hs).measurable.comp hp).sub
      ((cut_asm_visit_clip_meas D hg hN s hs R).comp hp)).abs
  exact hr.abs.mul (hT.comp measurable_snd)

set_option maxHeartbeats 550000 in
/-- The late weighted tail is integrable and its per-pair integral gains
an arbitrary inverse power of the relative-speed threshold. -/
theorem cut_asm_ref_tail_integral (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k p : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n N : ℕ, 2 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ R A : ℝ, 0 < R → 0 ≤ A →
      ∀ i j : Fin N,
      let l := 20*signm D.row N
      let h := signH D.row N
      let μ := productLaw (D.F N) s N
      let Q := cut_asm_ref_tail_weight D n N s R i j
      l ≤ h →
      (∀ u ∈ Ioc l h, ∀ Z : Config N, |cut_raw D n N s i j u Z| ≤
        A*(japaneseBracket (Z i)^k+japaneseBracket (Z j)^k)) →
      Integrable (Function.uncurry Q) ((volume.restrict (Ioc l h)).prod μ) ∧
        (∫ u in l..h, ∫ Z, Q u Z ∂μ) ≤ 12*C*M*A*(N:ℝ)^2/(R/2)^p := by
  obtain ⟨C,hC,H⟩ := cut_asm_ref_tail_point D hg
  refine ⟨C,hC,?_⟩
  intro k p
  let d := k+p+1
  obtain ⟨M,hM,HM⟩ := cut_asm_bracket_moment D d
  refine ⟨M,hM,?_⟩
  intro n N hN s hs R A hR hA i j l h μ Q hlh hraw
  have hn : 1 ≤ N := by omega
  let ν := volume.restrict (Ioc l h)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hn s hs
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  let S (Z : Config N) := ∑ x : Fin N, japaneseBracket (Z x)^d
  let B := 12*C*A*(N:ℝ)/(R/2)^p
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcoord := fun x => cut_asm_bracket_eval_integrable D hn s hs d x
  have hS : Integrable S μ := integrable_finsetSum _ fun x _ => hcoord x
  have hSm : (∫ Z, S Z ∂μ) ≤ (N:ℝ)*M := by
    unfold S
    rw [integral_finsetSum _ fun x _ => hcoord x]
    calc
      _ ≤ ∑ _x : Fin N, M := Finset.sum_le_sum fun x _ =>
        (cut_repeat_sym_moment_eval (T := D.T) N x d).trans_le (HM N hn s hs).2
      _ = _ := by simp [nsmul_eq_mul]
  have hQ (u : ℝ) (hu : u ∈ Ioc l h) (Z : Config N) : ‖Q u Z‖ ≤ B*S Z := by
    have hnQ : 0 ≤ Q u Z := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [Real.norm_of_nonneg hnQ]
    exact H N hN s hs R hR n k p A hA i j u Z (hraw u hu Z)
  have hJ : Integrable (Function.uncurry Q) (ν.prod μ) := by
    refine ((hS.const_mul B).comp_snd ν).mono'
      (cut_asm_ref_tail_meas D hg n hn s R hs i j).aestronglyMeasurable ?_
    have hu : ∀ᵐ u ∂ν, u ∈ Ioc l h := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hu]
      with q hq
    exact hQ q.1 hq q.2
  refine ⟨hJ,?_⟩
  have hlen : h-l ≤ 1 := by
    have hl : 0 ≤ l := mul_nonneg (by norm_num) (signm_pos D.row hn).le
    linarith [signH_le_one D.hrow hn]
  calc
    _ = ∫ q, Q q.1 q.2 ∂(ν.prod μ) := by
      rw [intervalIntegral.integral_of_le hlh]
      exact (integral_prod _ hJ).symm
    _ ≤ ∫ q, B*S q.2 ∂(ν.prod μ) := by
      refine integral_mono_ae hJ ((hS.const_mul B).comp_snd ν) ?_
      have hu : ∀ᵐ u ∂ν, u ∈ Ioc l h := ae_restrict_mem measurableSet_Ioc
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hu]
        with q hq
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hQ q.1 hq q.2)
    _ = (h-l)*(B*(∫ Z, S Z ∂μ)) := by
      rw [integral_prod _ ((hS.const_mul B).comp_snd ν)]
      simp only [integral_const_mul, integral_const, smul_eq_mul]
      unfold ν
      rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter, Real.volume_real_Ioc]
      rw [max_eq_left (sub_nonneg.mpr hlh)]
      ring
    _ ≤ (1:ℝ)*(B*((N:ℝ)*M)) := by
      refine mul_le_mul hlen (mul_le_mul_of_nonneg_left hSm hB) ?_ (by norm_num)
      exact mul_nonneg hB (integral_nonneg fun Z => Finset.sum_nonneg fun x _ =>
        pow_nonneg (japaneseBracket_pos (Z x)).le _)
    _ = _ := by unfold B; ring

end RieszChaos.ProofsB
