module
public import RieszChaos.ProofsB.Cut.PathMarks
public import RieszChaos.ProofsB.Cut.TubeMarked
public import RieszChaos.ProofsB.Cut.PathTube

public import RieszChaos.ProofsB.Cut.TubeEstimate
public import RieszChaos.ProofsB.Cut.TubeRate
public import RieszChaos.ProofsB.Cut.ForestMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_path_tube_marked (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) {η : ℝ} (hη : 0 < η)
    {n : ℕ} (hpos : 0 < n) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ A B : ℝ≥0∞, A ≠ ⊤ ∧ B ≠ ⊤ ∧
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ],
      cut_tube_at D n N s δ η A B m ι κ := by
  have hf := cut_path_trial D
  obtain ⟨C,ν,hC,hfin,hν,hμ⟩ := henv
  obtain ⟨δ,hδ,ht,K,hK,hlocal⟩ := hloc hη
  let c := ENNReal.ofReal C
  let A := 5400 * cut_forest_speed_cost D.row 2 c (ν univ) +
      (ENNReal.ofReal K * ENNReal.ofReal (cut_forest_radial_const D.row)) * ν univ
  have hcost := cut_visit_speed_finite D.row c (ν univ) ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have ha : A ≠ ⊤ := by unfold A; finiteness
  obtain ⟨J,hJ,H⟩ := cut_path_tube_estimate D hf m hpos
  obtain ⟨P,hP,hp⟩ := cut_tube_rate D hC hJ hη ν
  let B := ENNReal.ofReal K * ENNReal.ofReal (cut_forest_radial_const D.row) * ENNReal.ofReal P
  refine ⟨δ,hδ,ht,A,B,ha,by unfold B; finiteness,?_⟩
  filter_upwards [H,hp,hlocal,eventually_ge_atTop (1:ℕ)] with N H hp hl hn
  intro s hs ι κ _ _ _ T U hu e i t hi hpar hj hk htime
  dsimp only
  let G := cut_tri_good_marks D s N δ
  let X := (N:ℝ)^η
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hX : 1 ≤ X := Real.one_le_rpow hn' hη.le
  have hx : 0 ≤ X := zero_le_one.trans hX
  have hg : MeasurableSet G := cut_path_marks_measurable D hf s hs N δ
  have hv (Z) (hz : Z ∈ G) (a b : Fin N) : ‖velocity (Z a) - velocity (Z b)‖ ≤ 2*X :=
    ((cut_tri_good_mark_bounds D s N δ Z hz).2 a b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' ht) (by norm_num))
  have hmR : Measurable (cut_tree_radial (signRstar D.row N) D.row.d) :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  refine (H s hs ι κ T U hu e i t hi hpar hj hk htime (2*X) (by positivity) ν c (hμ N hn s hs) hν G
    (fun _ hz => hz.1) hg hv
    (fun y => ENNReal.ofReal (K*X) * cut_tree_radial (signRstar D.row N) D.row.d y)
    (measurable_const.mul hmR) (fun Z hz i j hij => hl s hs n hpos i j Z hij hz)).trans ?_
  refine mul_le_mul' le_rfl (mul_le_mul' (Finset.prod_le_prod fun a _ =>
    cut_forest_cost_le D.row D.hrow hn hK hX c (ν univ) (U a)) ?_)
  rw [Finset.prod_const,Finset.card_univ]
  refine pow_le_pow_left₀ zero_le ?_ _
  refine (mul_le_mul' le_rfl hp).trans_eq ?_
  have hscale : 0 ≤ cut_tri_scale D.row N := by
    have hm := signm_pos D.row hn
    have hb := signB_pos D.row hn
    have hθ := predictionTheta_pos D.row hn hb
    unfold cut_tri_scale
    positivity
  rw [cut_forest_radial_mass D.row D.hrow hn hK]
  change _ * ENNReal.ofReal (P * X^4 * cut_tri_scale D.row N * signM D.row N) = _
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ P * X^4 * cut_tri_scale D.row N),
    ENNReal.ofReal_mul (by positivity : 0 ≤ P * X^4), ENNReal.ofReal_mul hP, ENNReal.ofReal_pow hx]
  unfold B cut_tube_factor
  ring

end RieszChaos.ProofsB
