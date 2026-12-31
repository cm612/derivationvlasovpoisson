module
public import RieszChaos.ProofsB.Cut.PathMarks
public import RieszChaos.ProofsB.Cut.ForestMarked

public import RieszChaos.ProofsB.Cut.ForestRate
public import RieszChaos.ProofsB.Cut.ForestSymbolLocal
public import RieszChaos.ProofsB.Cut.RepOrdinaryRadial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_path_forest_marked (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ m : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ (ι : Type) [Fintype ι],
    cut_forest_at D n N s δ η A m ι := by
  have hf := cut_path_trial D
  obtain ⟨C,ν,hC,hfin,hν,hμ⟩ := henv
  obtain ⟨δ,hδ,ht,K,hK,hlocal⟩ := hloc hη
  let c := ENNReal.ofReal C
  let A := 5400 * cut_forest_speed_cost D.row 2 c (ν univ) +
      (ENNReal.ofReal K * ENNReal.ofReal (cut_forest_radial_const D.row)) * ν univ
  have hcost := cut_visit_speed_finite D.row c (ν univ) ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have ha : A ≠ ⊤ := by unfold A; finiteness
  refine ⟨δ,hδ,ht,A,ha,fun m => ?_⟩
  filter_upwards [cut_path_forest_estimate D hf m,hlocal,eventually_ge_atTop (1:ℕ)] with N H hl hn
  intro s hs n hpos ι _ T U hu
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
  refine (H s hs n hpos ι T U hu (2*X) (by positivity) ν c (hμ N hn s hs) hν G
    (fun _ hz => hz.1) hg hv
    (fun y => ENNReal.ofReal (K*X) * cut_tree_radial (signRstar D.row N) D.row.d y)
    (measurable_const.mul hmR) (fun Z hz i j hij => hl s hs n hpos i j Z hij hz)).trans ?_
  exact mul_le_mul' le_rfl (Finset.prod_le_prod fun a _ =>
    cut_forest_cost_le D.row D.hrow hn hK hX c (ν univ) (U a))

end RieszChaos.ProofsB
