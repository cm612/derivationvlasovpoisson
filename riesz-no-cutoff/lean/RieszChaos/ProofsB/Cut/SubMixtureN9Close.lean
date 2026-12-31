module

public import RieszChaos.ProofsB.Cut.SubMixtureN9Rows

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

set_option maxHeartbeats 720000 in
/-- N9 closes with the same uniform scale and cutoff on the genuinely
(N)-dependent mixture law. -/
theorem cut_sub_mix_n9_close (D : CutTrial) {P Z : ℝ → (N : ℕ) → ConfigObservable N}
    {W : ℝ → (N : ℕ) → ℝ → Config N → ℝ} (H : cut_sub_mix_n9_rows D P Z W) :
    cut_sub_mix_midpoint_shells D := by
  classical
  let q := shellMidScaleDataSubcritical
  let P' := cut_sub_mix_truncated P Z
  let M (z : ℝ) (N : ℕ) (s : ℝ) (X : Config N) :=
    particleTransportDerivative D.T (D.S N) (P' z N) s X + cut_sub_mix_B D z N s X
  let b (z : ℝ) (N : ℕ) (s : ℝ) := midRawL2 (D.F N) s (cut_sub_mix_B D z N s)
  let w (z : ℝ) (N : ℕ) (s : ℝ) := midRawL2 (D.F N) s (W z N s)
  let a (z : ℝ) (N : ℕ) (s : ℝ) := midRawL2 (D.F N) s (Z z N s)
  let pTail (z : ℝ) (N : ℕ) (s : ℝ) :=
    (productLaw (D.F N) s N).real {X | cut_sub_mix_lambda N/2 < |P z N s X|}
  have HH := H.fixed.and (eventually_ge_atTop (1:ℕ))
  have hfixed N (hN : 1 ≤ N) z
      (hFix : ContDiffOn ℝ 1 (Function.uncurry (P z N)) _
        ∧ ContDiffOn ℝ 1 (Function.uncurry (Z z N)) _
        ∧ cut_nine_fixed D.T (D.F N) (cut_sub_mix_midpoint_kernel D z N) (D.S N)
          (P z N) (Z z N) (W z N) ∧ ∀ s ∈ Icc 0 D.T,
          AEStronglyMeasurable (cut_sub_mix_B D z N s) (productLaw (D.F N) s N) ∧
          Integrable (fun X => cut_sub_mix_B D z N s X^2) (productLaw (D.F N) s N))
      s (hs : s ∈ Icc 0 D.T) :=
    cut_sub_mix_n9_fixed D hN z P Z W hFix.1 hFix.2.1 hFix.2.2.1 s hs
      (hFix.2.2.2 s hs).1 (hFix.2.2.2 s hs).2
  have hs₀ : (0:ℝ) ∈ Icc 0 D.T := ⟨le_rfl,D.hT.le⟩
  obtain ⟨CT,hCT,HT⟩ := mid_uniform_tail_budget q D.T b w a pTail
    (fun _ _ _ => Real.sqrt_nonneg _) (fun _ _ _ => Real.sqrt_nonneg _)
    (fun _ _ _ => Real.sqrt_nonneg _) H.Bsecond H.Wsecond H.Zsecond H.Ptail
  obtain ⟨CQ,hCQ,HQ⟩ := mid_uniform_raw_residual q
  apply cut_sub_mixture_midpoint_of_core D (P := P') (main := M) (defect := fun _ _ _ _ => 0)
  constructor
  · filter_upwards [HH] with N ⟨HF,hN⟩ z hz
    exact ⟨(hfixed N hN z (HF z hz) 0 hs₀).1,
      fun s hs => (hfixed N hN z (HF z hz) s hs).2.1⟩
  · refine ⟨q.delta/8,by linarith [q.delta_pos],4,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN z hz s hs X
    have hLam : 0 < cut_sub_mix_lambda N := midCutoffLam_pos q.delta N
    have hbound : |P' z N s X| ≤ 4*cut_sub_mix_lambda N := by
      unfold P' cut_sub_mix_truncated mthree_cutoff
      split
      · exact (micTrunc_abs_le micLambda_abs_le_two hLam _).trans (by linarith)
      · exact (abs_add_le _ _).trans
          ((add_le_add (micTrunc_abs_le micLambda_abs_le_two hLam _)
            (micTrunc_abs_le micLambda_abs_le_two hLam _)).trans_eq (by ring))
    refine hbound.trans_eq ?_
    unfold cut_sub_mix_lambda midCutoffLam
    rw [max_eq_left hN,show -q.delta/8 = -(q.delta/8) by ring]
  · filter_upwards [HH] with N ⟨HF,hN⟩ z hz s hs μ
    have HI := (hfixed N hN z (HF z hz) s hs).2.1
    exact ⟨HI.2,integrable_zero _ _ _,ae_of_all _ fun _ => by simp [M,cut_sub_mix_B]⟩
  · refine ⟨q.delta/2,by linarith [q.delta_pos],?_⟩
    intro η hη
    obtain ⟨CR,hCR,HR⟩ := H.residual η hη
    refine ⟨CR*(CQ+1)+CT,by positivity,?_⟩
    filter_upwards [HH,HT,HQ,HR,q.positive_lengths] with
      N ⟨HF,hN⟩ hT hQ hR hPos
    intro z hz s hs
    let sc := expScalesSubcritical z
    have hz' : z ∈ Icc ((17:ℝ)/100) (5612/10000) := hz
    let base := sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d
    let dec := (N:ℝ)^(-(q.delta/2))*sc.H N
    have ⟨hr,hh,hc,hB,hL,he,hν⟩ := hPos z hz'
    have hbase : 0 ≤ base := by unfold base; positivity
    have hH₀ : 0 ≤ sc.H N := by simp [sc,expScalesSubcritical,expScales,lengthScale]
    have hdec : 0 ≤ dec := by unfold dec; positivity
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hh₁ : sc.h N ≤ 1 := by
      change (N:ℝ)^(-(midSubXi*z)) ≤ 1
      exact Real.rpow_le_one_of_one_le_of_nonpos hn
        (neg_nonpos.mpr (mul_nonneg (by norm_num [midSubXi]) (by linarith [hz'.1])))
    have hd : midD sc N/sc.h N ≤ base := by
      unfold midD base
      rw [show sc.h N ^ 2 * sc.r N ^ sc.d / sc.h N = sc.h N * sc.r N ^ sc.d by field_simp]
      exact mul_le_mul_of_nonneg_right (hh₁.trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh₁ (by norm_num))) (by positivity)
    have hRaw : midRawResidualScale sc N ≤ CQ*(base+dec) :=
      (hQ z hz').trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
          (by linarith [q.delta_pos])) hH₀)) hCQ)
    have hRaw₀ : 0 ≤ midRawResidualScale sc N := by
      simp only [midRawResidualScale,mid1First,mid1Second,mid2First,mid2Second,mid3,midU,midD,midG,midC1,midC2,midM1,midM2,midX,midKappa]
      positivity
    have hD : 0 ≤ midD sc N/sc.h N := by unfold midD; positivity
    have hE₀ : 0 ≤ configL1Norm (D.F N) s (M z N s) := integral_nonneg fun _ => abs_nonneg _
    change ‖configL1Norm (D.F N) s (M z N s)‖ ≤ (CR*(CQ+1)+CT)*(N:ℝ)^η*‖base+dec‖
    rw [Real.norm_of_nonneg hE₀,Real.norm_of_nonneg (add_nonneg hbase hdec)]
    have hM := (hfixed N hN z (HF z hz) s hs).2.2
    refine hM.trans ?_
    let E₁ (X : Config N) := particleTransportDerivative D.T (D.S N) (P z N) s X +
      cut_sub_mix_B D z N s X + W z N s X
    let E₂ (X : Config N) := particleTransportDerivative D.T (D.S N) (Z z N) s X - W z N s X
    have hR₀ : 0 ≤ configL1Norm (D.F N) s E₁ + configL1Norm (D.F N) s E₂ :=
      add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
    have hA := hR z hz s hs
    change ‖configL1Norm (D.F N) s E₁ + configL1Norm (D.F N) s E₂‖ ≤
      CR*(N:ℝ)^η*‖midRawResidualScale sc N + midD sc N/sc.h N‖ at hA
    rw [Real.norm_of_nonneg hR₀,Real.norm_of_nonneg (add_nonneg hRaw₀ hD)] at hA
    have hR' := hA.trans (mul_le_mul_of_nonneg_left ((add_le_add hRaw hd).trans
      (show CQ*(base+dec)+base ≤ (CQ+1)*(base+dec) by linarith only [hdec])) (by positivity : 0 ≤ CR*(N:ℝ)^η))
    have hT' := hT z hz' s hs
    rw [show -q.delta/2 = -(q.delta/2) by ring] at hT'
    have hη₀ := Real.one_le_rpow hn hη.le
    rw [add_assoc]
    rw [mul_assoc CT] at hT'
    refine (add_le_add hR' hT').trans ?_
    ·
      change CR*(N:ℝ)^η*((CQ+1)*(base+dec)) + CT*dec ≤ _
      nlinarith only [mul_nonneg (mul_nonneg hCT (by positivity : 0 ≤ (N:ℝ)^η)) hbase,
        mul_nonneg (mul_nonneg hCT hdec) (sub_nonneg.mpr hη₀)]
  · exact fun η hη => ⟨0,le_rfl,Eventually.of_forall fun _ _ _ _ _ => by simp [configL1Norm]⟩

end RieszChaos.ProofsB
