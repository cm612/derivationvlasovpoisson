module

public import RieszChaos.ProofsB.Cut.ForestVisitRaw
public import RieszChaos.ProofsB.Cut.ForestVisitBudget
public import RieszChaos.ProofsB.Cut.ForestEnvelope
public import RieszChaos.ProofsB.Cut.TrpMixture
public import RieszChaos.ProofsB.Cut.TriMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_visit_fixed_meas (D : CutTrial) (n N : ℕ) (hn : 1 ≤ N) (s u : ℝ)
    (i j : Fin N) : Measurable (cut_raw D n N s i j u) := by
  let e := fun Z : Config N => (Z,u)
  have he : Measurable e := measurable_id.prodMk measurable_const
  change Measurable ((fun p : Config N × ℝ => cut_raw D n N s i j p.2 p.1) ∘ e)
  exact (cut_triple_raw_measurable D n N s hn
    (cut_triple_symbol_continuous D N hn).measurable i j).comp he

theorem cut_visit_radial_cost {K X R d : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hd : 0 ≤ d) :
    let J := 4 * Real.pi * (2:ℝ)^(1+d) / (1+d)
    let B := cut_visit_chart_cost * (ENNReal.ofReal K * ENNReal.ofReal J)
    cut_visit_chart_cost * (∫⁻ y, ENNReal.ofReal (K*X) * cut_tree_radial R d y) =
      B * ENNReal.ofReal X * ENNReal.ofReal (R^(1+d)) := by
  intro J B
  have hj : 0 ≤ J := by unfold J; positivity
  have hmR : Measurable (cut_tree_radial R d) :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  rw [lintegral_const_mul _ hmR,cut_tree_radial_integral hR hd,ENNReal.ofReal_mul hK]
  change cut_visit_chart_cost * (_ * ENNReal.ofReal (J * R^(1+d))) = _
  rw [ENNReal.ofReal_mul hj]
  unfold B
  ac_rfl

set_option maxHeartbeats 560000 in
theorem cut_visit_good (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {δ τ : ℝ} (hδ : 0 < δ) (ht : δ ≤ τ)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ A ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ k ∈ predictionIndexSet i j, ∀ l ∈ predictionIndexSet i j,
    k ≠ l → ∀ u ∈ Icc 0 (signH D.row N),
    let G := cut_tri_good_marks D s N δ
    (∀ Z ∈ G, ENNReal.ofReal |cut_raw D n N s i j u Z| ≤
      ENNReal.ofReal (K * (N:ℝ)^τ) * cut_tree_radial (signRstar D.row N) D.row.d
        (cut_tree_position D n N s i j u Z)) →
    (∫⁻ Z in G, ENNReal.ofReal (|cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z)
        ∂productLaw (D.F N) s N) ≤ ENNReal.ofReal (A * (N:ℝ)^(3*τ) *
          (signRstar D.row N ^ (1 + (D.row.d:ℝ)) * signM D.row N ^ 2)) := by
  obtain ⟨C,ν,hC,hfin,hν,hμ⟩ := cut_forest_ordinary_envelope D hf hF
  let d := (D.row.d:ℝ)
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  let J := 4 * Real.pi * (2:ℝ)^(1+d) / (1+d)
  let c := ENNReal.ofReal C
  let B := cut_visit_chart_cost * (ENNReal.ofReal K * ENNReal.ofReal J)
  let A := cut_visit_coeff D.row c (ν univ) B
  have hb : B ≠ ⊤ := by unfold B cut_visit_chart_cost; finiteness
  have ha : A ≠ ⊤ := cut_visit_coeff_finite D.row ENNReal.ofReal_ne_top (measure_ne_top _ _) hb
  refine ⟨A.toReal,ENNReal.toReal_nonneg,?_⟩
  filter_upwards [cut_forest_visit_raw D hf,eventually_ge_atTop (1:ℕ)] with N H hn
  intro s hs n hpos i j hij k hk l hl hkl u hu G hdom
  let X := (N:ℝ)^τ
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hX : 1 ≤ X := Real.one_le_rpow hn' (hδ.le.trans ht)
  have hx : 0 ≤ X := zero_le_one.trans hX
  let R := signRstar D.row N
  have hr : 0 < R := signRstar_pos D.row hn
  have hg : MeasurableSet G := cut_tri_good_marks_measurable D hf s hs N δ
  have hv (Z) (hz : Z ∈ G) (a b : Fin N) : ‖velocity (Z a) - velocity (Z b)‖ ≤ 2*X :=
    ((cut_tri_good_mark_bounds D s N δ Z hz).2 a b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' ht) (by norm_num))
  have hm := cut_visit_fixed_meas D n N hn s u i j
  have hmR : Measurable (cut_tree_radial R d) :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  have H' := H s hs n hpos i j hij k hk l hl hkl u hu (2*X) (by positivity) ν c
    (hμ N hn s hs) hν G (fun _ hz => hz.1) hg hv hm
    (fun y => ENNReal.ofReal (K*X) * cut_tree_radial R d y) (measurable_const.mul hmR) hdom
  rw [cut_visit_radial_cost hK hr hd] at H'
  refine H'.trans ((cut_visit_uniform_budget D.row hn c (ν univ) B hX (by positivity :
    0 ≤ R^(1+d))).trans_eq ?_)
  rw [mul_assoc A.toReal,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ha,
      show (N:ℝ)^(3*τ) = X^3 by
        unfold X
        rw [mul_comm (3:ℝ),← Real.rpow_mul_natCast (by positivity : 0 ≤ (N:ℝ))]
        norm_num]

end RieszChaos.ProofsB
