module

public import RieszChaos.ProofsB.Cut.ForestRate
public import RieszChaos.ProofsB.Cut.ForestSymbolLocal
public import RieszChaos.ProofsB.Cut.RepOrdinaryRadial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

def cut_forest_ordinary (D : CutTrial) : Prop :=
  cut_is_score D ∨ ((∀ N, D.F N = D.g) ∧ BaseProfile D.α D.T D.g ∧
    ∃ a, UniformPolynomialSymbolBounds D.T a ∧ ∀ N, D.a N = a)

theorem cut_forest_base {D : CutTrial} (h : cut_forest_ordinary D) :
    BaseProfile D.α D.T D.g ∧ ∀ N, D.F N = D.g := by
  rcases h with h|h
  · exact ⟨h.1.toBaseProfile,h.2.1⟩
  · exact ⟨h.2.1,h.1⟩

theorem cut_forest_ordinary_local (D : CutTrial) (hD : cut_forest_ordinary D)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ n : ℕ, 0 < n → ∀ (i j : Fin N) (Z : Config N), i ≠ j →
    Z ∈ cut_tri_good_marks D s N δ → ∀ u ∈ Icc 0 (signH D.row N),
    ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal (C * (N : ℝ)^η) *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  rcases hD with h|⟨_,hf,a,ha,he⟩
  · obtain ⟨C,hC,H⟩ := cut_repeat_ordinary_radial D h hη
    refine ⟨η,hη,le_rfl,C,hC,?_⟩
    filter_upwards [H] with N hN
    exact fun s hs n hn i j Z hij hz => hN s hs n hn i j Z hij hz.1 (fun k => (hz.2 k).le)
  · exact cut_visit_symbol_radial D hf ha he hη

def cut_forest_at (D : CutTrial) (n N : ℕ) (s δ η : ℝ) (A : ℝ≥0∞) (m : ℕ) (ι : Type)
    [Fintype ι] : Prop :=
  ∀ (T : CutForest (N := N) ι m) (U : ι → Option ℝ),
    (∀ a t, U a = some t → t ∈ Icc 0 (signH D.row N)) →
    (∫⁻ Z in cut_tri_good_marks D s N δ,
      ∏ a, cut_forest_actual D n N s (T.child a) (T.parent (T.child a)) (U a) Z
        ∂productLaw (D.F N) s N) ≤
      ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) *
      ∏ a, (A * ENNReal.ofReal ((N:ℝ)^η) * cut_forest_rate D.row N (U a))

set_option maxHeartbeats 650000 in
theorem cut_forest_marked (D : CutTrial) (hD : cut_forest_ordinary D) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ m : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ (ι : Type) [Fintype ι],
    cut_forest_at D n N s δ η A m ι := by
  obtain ⟨hf,hF⟩ := cut_forest_base hD
  obtain ⟨C,ν,hC,hfin,hν,hμ⟩ := cut_forest_ordinary_envelope D hf hF
  obtain ⟨δ,hδ,ht,K,hK,hlocal⟩ := cut_forest_ordinary_local D hD hη
  let c := ENNReal.ofReal C
  let A := 5400 * cut_forest_speed_cost D.row 2 c (ν univ) +
      (ENNReal.ofReal K * ENNReal.ofReal (cut_forest_radial_const D.row)) * ν univ
  have hcost := cut_visit_speed_finite D.row c (ν univ) ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have ha : A ≠ ⊤ := by unfold A; finiteness
  refine ⟨δ,hδ,ht,A,ha,fun m => ?_⟩
  filter_upwards [cut_forest_estimate D hf m,hlocal,eventually_ge_atTop (1:ℕ)] with N H hl hn
  intro s hs n hpos ι _ T U hu
  let G := cut_tri_good_marks D s N δ
  let X := (N:ℝ)^η
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hX : 1 ≤ X := Real.one_le_rpow hn' hη.le
  have hx : 0 ≤ X := zero_le_one.trans hX
  have hg : MeasurableSet G := cut_tri_good_marks_measurable D hf s hs N δ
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
