module

public import RieszChaos.ProofsB.Cut.NineRows

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

set_option maxHeartbeats 770000 in
theorem cut_nine_first (D : CutTrial) (U : ℝ → ℕ → ℝ → Phase → Phase → ℝ)
    {P Z : ℝ → (N : ℕ) → ConfigObservable N}
    {W : ℝ → (N : ℕ) → ℝ → Config N → ℝ} (Hraw : cut_nine_coul_rows D U P Z W)
    (hP : UniformShellTimeStarBound cut_coul_midpoint_window D.T
      (fun z N s => configL1Norm (D.F N) s (P z N s))
      (fun z N => Real.sqrt ((expScalesCoulomb z).h N)*(expScalesCoulomb z).r N^(expScalesCoulomb z).d)) :
    UniformShellTimeStarBound cut_coul_midpoint_window D.T
      (fun z N s => configL1Norm (D.F N) s (cut_nine_truncated P Z z N s))
      (fun z N => Real.sqrt ((expScalesCoulomb z).h N)*(expScalesCoulomb z).r N^(expScalesCoulomb z).d +
        (expScalesCoulomb z).L N * (expScalesCoulomb z).H N) := by
    let sc := expScalesCoulomb
    let scData := shellMidScaleDataCoulomb
    let Pstar := cut_nine_truncated P Z
    let z₂ := fun z N s => midRawL2 (D.F N) s (Z z N s)
    have hz (z N s) : 0 ≤ z₂ z N s := Real.sqrt_nonneg _
    have hUbudget := mid_uniform_cutoff_budget scData
    intro η hη
    obtain ⟨CP,hCP,HP⟩ := hP η hη
    obtain ⟨CZ,hCZ,HZ⟩ := Hraw.Zsecond η hη
    obtain ⟨CU,hCU,HU⟩ := hUbudget
    refine ⟨CP+CZ*CU,by positivity,?_⟩
    filter_upwards [Hraw.fixed,HP,HZ,HU,scData.positive_lengths,scData.H_ge_one,eventually_ge_atTop (1:ℕ)] with
      N hF hp hz' hu hpos hH hN z hzK s hs
    haveI := D.prob N hN s (profileTimeInterval_subset hs)
    haveI : IsProbabilityMeasure (productLaw (D.F N) s N) := by rw [productLaw_eq_pi]; infer_instance
    have Hf := (hF z hzK).2.2.1
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hpos z hzK
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hU0 := (hu z hzK).1
    have hHp : 0 ≤ (sc z).H N := by linarith [hH z hzK]
    have hU : midU (sc z) N ≤ CU*(sc z).H N := by
      refine (hu z hzK).2.1.trans ?_
      have H := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [scData.delta_pos] : -scData.delta ≤ 0)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hCU) hHp).trans_eq (by ring)
    have hZ2 := Hf.intZ2 s hs
    have hZabs : Integrable (fun X=>|Z z N s X|^2) (productLaw (D.F N) s N) := by simp only [sq_abs]; exact hZ2
    have H := mid_row_product_bound (μ:=productLaw (D.F N) s N) (fun X=>|Z z N s X|) (fun _=>1)
      (fun _=>abs_nonneg _) (fun _=>zero_le_one) hZabs (by simp) (hz z N s) zero_le_one
      (by simp only [sq_abs,z₂,midRawL2]; exact le_rfl) (by simp)
    have hZfirst : configL1Norm (D.F N) s (Z z N s) ≤ z₂ z N s := by simpa [configL1Norm] using H.2
    have hP0 : 0 ≤ configL1Norm (D.F N) s (P z N s) := integral_nonneg (fun _=>abs_nonneg _)
    have hP' : configL1Norm (D.F N) s (P z N s) ≤ CP*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hP0,abs_of_nonneg (show 0 ≤ Real.sqrt ((expScalesCoulomb z).h N)*(expScalesCoulomb z).r N^(expScalesCoulomb z).d by positivity)] using hp z hzK s hs
    have hzL : z₂ z N s ≤ CZ*(N:ℝ)^η*((sc z).L N*midU (sc z) N) := by
      have HH := hz' z hzK s hs
      change ‖z₂ z N s‖≤_ at HH
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hz z N s),abs_of_nonneg (mul_nonneg hL.le hU0)] using HH
    have hzL' := hzL.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hL.le) (by positivity : 0 ≤ CZ*(N:ℝ)^η))
    have hfirst : configL1Norm (D.F N) s (Pstar z N s) ≤
        configL1Norm (D.F N) s (P z N s) + configL1Norm (D.F N) s (Z z N s) := by
      have hLam : 0 < cut_nine_lambda N := midCutoffLam_pos _ _
      unfold configL1Norm
      rw [← integral_add (Hf.intP s hs).abs (Hf.intZ s hs).abs]
      refine integral_mono ((cut_nine_coul_fixed D U hN z P Z W (hF z hzK).1
        (hF z hzK).2.1 Hf s hs ((hF z hzK).2.2.2 s hs).1 ((hF z hzK).2.2.2 s hs).2).2.1.1).abs
        ((Hf.intP s hs).abs.add (Hf.intZ s hs).abs) ?_
      intro X
      unfold Pstar cut_nine_truncated mthree_cutoff
      split
      · exact (mid_trunc_abs_le_abs hLam _).trans (abs_add_le _ _)
      · exact (abs_add_le _ _).trans (add_le_add (mid_trunc_abs_le_abs hLam _) (mid_trunc_abs_le_abs hLam _))
    have hpstar0 : 0 ≤ configL1Norm (D.F N) s (cut_nine_truncated P Z z N s) := integral_nonneg (fun _=>abs_nonneg _)
    simp only [Real.norm_eq_abs,abs_of_nonneg hpstar0,abs_of_nonneg (show 0 ≤ Real.sqrt ((expScalesCoulomb z).h N)*(expScalesCoulomb z).r N^(expScalesCoulomb z).d+(expScalesCoulomb z).L N*(expScalesCoulomb z).H N by positivity)]
    refine (hfirst.trans (add_le_add hP' (hZfirst.trans hzL'))).trans ?_
    have H1 : 0 ≤ CZ*CU*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by positivity
    have H2 : 0 ≤ CP*(N:ℝ)^η*((sc z).L N*(sc z).H N) := by positivity
    nlinarith only [H1,H2]

end RieszChaos.ProofsB
