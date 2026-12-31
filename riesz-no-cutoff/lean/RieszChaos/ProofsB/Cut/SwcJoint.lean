module

public import RieszChaos.ProofsB.Cut.SwcCrude
public import RieszChaos.ProofsB.Cut.TrpMixture
public import RieszChaos.ProofsB.Cut.MovingFactors
public import RieszChaos.ProofsB.Cut.SwitchGradMeas
public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

noncomputable def cut_swc_joint_coeff (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (p : ℝ × Config N) : ℝ :=
  (1 - smoothExtend D.χ (p.1 / (20*signm D.row N))) * cut_raw D n N s i j p.1 p.2

theorem cut_swc_joint_coeff_eq (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (i j : Fin N) {u : ℝ} (hu : 0 ≤ u) (Z : Config N) :
    cut_swc_joint_coeff D n N s i j (u,Z) =
      cutEta D.χ D.row N u * cut_raw D n N s i j u Z := by
  unfold cut_swc_joint_coeff cutEta
  rw [smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu (by positivity [signm_pos D.row hN]))]

private theorem cut_swc_eta_cont {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (b : ℝ) :
    Continuous (fun u : ℝ => 1 - smoothExtend χ (u/b)) :=
  continuous_const.sub ((contDiff_smoothExtend hχ).continuous.comp (continuous_id.div_const b))

set_option maxHeartbeats 750000 in
private theorem cut_swc_raw_offset_meas (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (i j : Fin N) : Measurable (fun p : ℝ × Config N => cut_raw D n N s i j p.1 p.2) := by
  let P (p : ℝ × Config N) : Config N × ℝ := (p.2,p.1)
  have hP : Measurable P := measurable_snd.prodMk measurable_fst
  let f (p : Config N × ℝ) := cut_raw D n N s i j p.2 p.1
  have hf : Measurable f := cut_triple_raw_measurable D n N s hN
    (cut_triple_symbol_continuous D N hN).measurable i j
  change Measurable (f ∘ P)
  exact hf.comp hP

theorem cut_swc_joint_coeff_meas (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (i j : Fin N) : Measurable (cut_swc_joint_coeff D n N s i j) := by
  let g (p : ℝ × Config N) := 1 - smoothExtend D.χ (p.1 / (20*signm D.row N))
  have hg : Measurable g := ((cut_swc_eta_cont D.hχ (20*signm D.row N)).measurable).comp
    measurable_fst
  exact hg.mul (cut_swc_raw_offset_meas D n hN s i j)

noncomputable def cut_swc_joint_X (D : CutTrial) (n : ℕ) {N : ℕ}
    (s : ℝ) (i j : Fin N) (p : ℝ × Config N) : ℝ :=
  |cut_swc_joint_coeff D n N s i j p *
    fderiv ℝ (cutSwitch D.χ D.row i j) p.2 (fun k =>
      ((0 : Pos), S10.newtonAccel D.α N p.2 k - rieszField D.α D.g s (position (p.2 k))))|

noncomputable def cut_swc_joint_edge (D : CutTrial) (n : ℕ) {N : ℕ}
    (s : ℝ) (i j : Fin N) (e : Fin N × Bool) (p : ℝ × Config N) : ℝ :=
  let l := cut_twoVisitMark i j e.2
  let k := e.1
  |cut_swc_joint_coeff D n N s i j p| *
    ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((p.2 l).1,v) (p.2 k)) (p.2 l).2‖ *
    (‖S10.predictionDelta D.α D.g s N p.2 l‖ + ‖S10.predictionDelta D.α D.g s N p.2 k‖)

set_option maxHeartbeats 550000 in
theorem cut_swc_joint_X_meas (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
    (i j : Fin N) : Measurable (cut_swc_joint_X D n s i j) := by
  let Δ (Z : Config N) (k : Fin N) :=
    ((0 : Pos), S10.newtonAccel D.α N Z k - rieszField D.α D.g s (position (Z k)))
  have hΔ : Measurable Δ := by
    apply measurable_pi_iff.mpr
    intro k
    have hfield : Measurable (fun Z : Config N => rieszField D.α D.g s (position (Z k))) :=
      (RieszChaos.Proofs.pr_field_measurable hf.toC2 hs).comp
        (measurable_fst.comp (measurable_pi_apply k))
    exact measurable_const.prodMk ((S10.measurable_newtonAccel N k).sub hfield)
  have hd : Continuous (fderiv ℝ (cutSwitch D.χ D.row i j)) :=
    (cut_moving_switch D hN i j).continuous_fderiv (by norm_num)
  have happly : Continuous (fun p : (Config N →L[ℝ] ℝ) × Config N => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hD : Measurable (fun Z : Config N => fderiv ℝ (cutSwitch D.χ D.row i j) Z (Δ Z)) :=
    happly.measurable.comp (hd.measurable.prodMk hΔ)
  exact ((cut_swc_joint_coeff_meas D n hN s i j).mul (hD.comp measurable_snd)).abs

theorem cut_swc_joint_edge_meas (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T)
    (i j : Fin N) (e : Fin N × Bool) : Measurable (cut_swc_joint_edge D n s i j e) := by
  let l := cut_twoVisitMark i j e.2
  have hpair : Measurable (fun Z : Config N => (Z l,Z e.1)) :=
    (measurable_pi_apply l).prodMk (measurable_pi_apply e.1)
  have hG := ((cut_switch_first_derivative_measurable D.hχ D.row hN).comp hpair).norm
  have hF := (S10.measurable_predictionDelta_norm hf hs N l).add
    (S10.measurable_predictionDelta_norm hf hs N e.1)
  exact ((cut_swc_joint_coeff_meas D n hN s i j).abs.mul (hG.comp measurable_snd)).mul
    (hF.comp measurable_snd)

theorem cut_swc_joint_edge_eq (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (i j : Fin N) (e : Fin N × Bool) {u : ℝ} (hu : 0 ≤ u) (Z : Config N) :
    cut_swc_joint_edge D n s i j e (u,Z) = cut_swc_edge D n s i j e u Z := by
  rw [cut_swc_edge_eq]
  unfold cut_swc_joint_edge cut_swc_edge_weight
  rw [cut_swc_joint_coeff_eq D n hN s i j hu Z]

end RieszChaos.ProofsB
