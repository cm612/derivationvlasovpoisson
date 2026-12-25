module

public import ChaosF.Section9.Proofs.LngCSlowCont
public import ChaosF.Section9.Proofs.LngCSlowProjection
public import ChaosF.Section9.Proofs.LngBForce

/-! # Time integration of the projected slow test on a slab -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

noncomputable def lngC_slow_acc {N : ℕ} (D : S3.Block N) (u : ℝ) (i : Fin N) :=
  ∑ l ∈ Finset.univ.erase i, lngC_slow_v D u i l

lemma lngC_slow_acc_cont {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : S3.Block N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (i : Fin N) :
    ContinuousOn (fun u => lngC_slow_acc D u i) (Icc 0 D.tf) := by
  unfold lngC_slow_acc lngC_slow_v
  exact continuousOn_finsetSum (Finset.univ.erase i) fun l hl =>
    (lngB_force_cont D hD hN i l (Finset.ne_of_mem_erase hl).symm).const_smul (charge N)

lemma lngC_slow_ftc {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : S3.Block N)
    (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (j : cp_Lat → Fin N) (d : cp_Lat → Pos)
    (L a U σ : ℝ) (e : cp_Lat) (i : Fin N) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ D.tf)
    (hε : 0 < D.ε) (hL : 1 ≤ L) (hU : 0 < U)
    (hlog : ∀ u ∈ Icc r s, |lngC_slow_log D.ε (lngC_slow_X D j d u e i)| ≤ L)
    (hproj : ∀ u ∈ Ioo r s, ‖Sparse.mark a σ u (D.γ u i) - (U/1000) • mx_pt e‖ ≤ 10*(U/1000) →
      U/4 ≤ inner ℝ (d e) ((D.γ u i).2 - (D.γ u (j e)).2)) :
    (∫ u in r..s, U/4 * lngC_slow_q D j d L a U σ u e i +
      lngC_slow_f D j d L a U σ u e i (lngC_slow_acc D u i)) ≤
      if ‖Sparse.mark a σ r (D.γ r i) - (U/1000) • mx_pt e‖ ≤ 10*(U/1000) then 2*L else 0 := by
  let w := U / 1000
  let c : Phase := w • mx_pt e
  let z (u : ℝ) := Sparse.mark a σ u (D.γ u i)
  let ξ (u : ℝ) := lngC_slow_X D j d u e i
  let p (u : ℝ) := inner ℝ (d e) ((D.γ u i).2 - (D.γ u (j e)).2)
  let q (u : ℝ) := lngC_slow_q D j d L a U σ u e i
  let F (u : ℝ) := lngC_slow_f D j d L a U σ u e i (lngC_slow_acc D u i)
  let g (u : ℝ) := lngC_slow_test L D.ε w c (z u) (ξ u)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hw : 0 < w := by unfold w; positivity
  have hsub : Icc r s ⊆ Icc 0 D.tf := Icc_subset_Icc hr hs
  have hpos (k : Fin N) (u : ℝ) (hu : u ∈ Icc r s) :=
    (hD.system.position k (Finset.mem_univ _) u (hsub hu)).mono hsub
  have hvel (u : ℝ) (hu : u ∈ Icc r s) :
      HasDerivWithinAt (fun t => (D.γ t i).2) (lngC_slow_acc D u i) (Icc r s) u := by
    simpa only [lngC_slow_acc, lngC_slow_v, Finset.smul_sum, add_zero] using
      (hD.system.velocity i (Finset.mem_univ _) u (hsub hu)).mono hsub
  have hder (u : ℝ) (hu : u ∈ Icc r s) : HasDerivWithinAt g (F u + q u * p u) (Icc r s) u := by
    have hξ : HasDerivWithinAt ξ (p u) (Icc r s) u :=
      lngC_slow_proj_deriv (hpos i u hu) (hpos (j e) u hu)
    exact lngC_slow_test_deriv (hpos i u hu) (hvel u hu) L c hε hξ
  have hc k := (lngA_cont_gamma D hD k).mono hsub
  have hqc : ContinuousOn q (Icc r s) := lngC_slow_q_cont D hc hε j d L a U σ e i
  have hFc : ContinuousOn F (Icc r s) :=
    lngC_slow_f_cont D hc hε j d L a U σ e i ((lngC_slow_acc_cont D hD hN i).mono hsub)
  have hpc : ContinuousOn p (Icc r s) := continuousOn_const.inner ((hc i).snd.sub (hc (j e)).snd)
  have hFTC : (∫ u in r..s, F u + q u * p u) = g s - g r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs
      (fun u hu => (hder u hu).continuousWithinAt)
      (fun u hu => (hder u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
      ((hFc.add (hqc.mul hpc)).intervalIntegrable_of_Icc hrs)
  have hmono : (∫ u in r..s, U/4 * q u + F u) ≤ ∫ u in r..s, F u + q u * p u := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hrs
      ((continuousOn_const.mul hqc |>.add hFc).intervalIntegrable_of_Icc hrs)
      ((hFc.add (hqc.mul hpc)).intervalIntegrable_of_Icc hrs)
    intro u hu
    change U/4 * q u + F u ≤ F u + q u * p u
    have hq₀ : 0 ≤ q u := div_nonneg (lngC_slow_bump_range hL₀ _).1
      (add_nonneg hε.le (abs_nonneg (ξ u)))
    by_cases hu' : ‖z u - c‖ ≤ 10*w
    · have hp : U/4 ≤ p u := hproj u hu hu'
      rw [mul_comm (U/4), add_comm]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hp hq₀) _
    · have hqz : q u = 0 := by
        change lngC_slow_B L w c (z u) / (D.ε + |ξ u|) = 0
        rw [lngC_slow_B_zero hw (lt_of_not_ge hu') L, zero_div]
      simp only [hqz, mul_zero, zero_mul, zero_add, add_zero, le_rfl]
  change (∫ u in r..s, U/4 * q u + F u) ≤ if ‖z r - c‖ ≤ 10*w then 2*L else 0
  rw [hFTC] at hmono
  refine hmono.trans ?_
  have hgs : g s ∈ Icc (-2*L) 0 :=
    lngC_slow_test_range hL₀ c (z s) (ξ s) (hlog s ⟨hrs, le_rfl⟩)
  split_ifs with hr'
  · have hgr : g r ∈ Icc (-2*L) 0 :=
      lngC_slow_test_range hL₀ c (z r) (ξ r) (hlog r ⟨le_rfl, hrs⟩)
    linarith only [hgs.2, hgr.1]
  · have hgr : g r = 0 := by
      change lngC_slow_B L w c (z r) * (lngC_slow_log D.ε (ξ r) - L) = 0
      rw [lngC_slow_B_zero hw (lt_of_not_ge hr') L, zero_mul]
    rw [hgr, sub_zero]
    exact hgs.2

end ChaosF.Proofs
