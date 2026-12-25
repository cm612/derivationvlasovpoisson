module

public import ChaosF.Section9.Proofs.LngCSlowDefs

/-! # Continuity of the projected slow tests on a slab -/

@[expose] public section

namespace ChaosF.Proofs

open Set

private lemma slow_mark_cont {I : Set ℝ} {γ : ℝ → Phase} (hγ : ContinuousOn γ I)
    (a σ : ℝ) : ContinuousOn (fun u => Sparse.mark a σ u (γ u)) I := by
  unfold Sparse.mark
  fun_prop

private lemma slow_B_cont {I : Set ℝ} {z : ℝ → Phase} (hz : ContinuousOn z I)
    (L w : ℝ) (c : Phase) : ContinuousOn (fun u => lngC_slow_B L w c (z u)) I := by
  have hs := (hz.sub (continuousOn_const (c := c))).const_smul w⁻¹
  have ht := ec_theta_contDiff.continuous.comp_continuousOn hs
  unfold lngC_slow_B lngC_slow_bump
  exact (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (ht.sub continuousOn_const))).sub continuousOn_const

private lemma slow_X_cont {N : ℕ} (D : S3.Block N) {I : Set ℝ}
    (hc : ∀ i, ContinuousOn (fun u => D.γ u i) I)
    (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (e : cp_Lat) (i : Fin N) :
    ContinuousOn (fun u => lngC_slow_X D j d u e i) I :=
  continuousOn_const.inner ((hc i).fst.sub (hc (j e)).fst)

lemma lngC_slow_q_cont {N : ℕ} (D : S3.Block N) {I : Set ℝ}
    (hc : ∀ i, ContinuousOn (fun u => D.γ u i) I) (hε : 0 < D.ε)
    (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (L a U σ : ℝ) (e : cp_Lat) (i : Fin N) :
    ContinuousOn (fun u => lngC_slow_q D j d L a U σ u e i) I := by
  unfold lngC_slow_q lngC_slow_Q
  exact (slow_B_cont (slow_mark_cont (hc i) a σ) L (U/1000) _).div
    (continuousOn_const.add (slow_X_cont D hc j d e i).abs)
    (fun u _ => (hε.trans_le (le_add_of_nonneg_right (abs_nonneg (lngC_slow_X D j d u e i)))).ne')

lemma lngC_slow_f_cont {N : ℕ} (D : S3.Block N) {I : Set ℝ}
    (hc : ∀ i, ContinuousOn (fun u => D.γ u i) I) (hε : 0 < D.ε)
    (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (L a U σ : ℝ) (e : cp_Lat) (i : Fin N)
    {v : ℝ → Pos} (hv : ContinuousOn v I) :
    ContinuousOn (fun u => lngC_slow_f D j d L a U σ u e i (v u)) I := by
  let w : ℝ := U / 1000
  let c : Phase := w • mx_pt e
  let z : ℝ → Phase := fun u => Sparse.mark a σ u (D.γ u i)
  have hz : ContinuousOn z I := slow_mark_cont (hc i) a σ
  have htheta := ec_theta_contDiff.continuous_fderiv (by norm_num)
  have hdir : ContinuousOn (fun u : ℝ => w⁻¹ • ((-((u - σ) / a) • v u, v u) : Phase)) I := by
    have ht : ContinuousOn (fun u : ℝ => -((u - σ) / a)) I :=
      ((continuousOn_id.sub continuousOn_const).div_const a).neg
    exact ((ht.smul hv).prodMk hv).const_smul w⁻¹
  have hg : ContinuousOn (fun u => ec_G a w c (z u) (u - σ) (v u)) I :=
    (htheta.comp_continuousOn ((hz.sub (continuousOn_const (c := c))).const_smul w⁻¹)).clm_apply hdir
  have hlog : Continuous (lngC_slow_log D.ε) :=
    continuous_iff_continuousAt.mpr (fun x => (lngC_slow_log_deriv hε x).continuousAt)
  exact (((slow_B_cont hz L w c).add continuousOn_const).mul continuousOn_const |>.mul hg).mul
    ((hlog.comp_continuousOn (slow_X_cont D hc j d e i)).sub continuousOn_const)

end ChaosF.Proofs
