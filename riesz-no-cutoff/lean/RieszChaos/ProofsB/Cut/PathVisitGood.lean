module
public import RieszChaos.ProofsB.Cut.PathVisitRaw
public import RieszChaos.ProofsB.Cut.PathMarks
public import RieszChaos.ProofsB.Cut.ForestVisitGood

public import RieszChaos.ProofsB.Cut.ForestVisitRaw
public import RieszChaos.ProofsB.Cut.ForestVisitBudget
public import RieszChaos.ProofsB.Cut.ForestEnvelope
public import RieszChaos.ProofsB.Cut.TrpMixture
public import RieszChaos.ProofsB.Cut.TriMarked

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace

theorem cut_path_visit_good (D : CutTrial) (henv : cut_path_envelope_at D) {δ τ : ℝ} (hδ : 0 < δ) (ht : δ ≤ τ)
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
  obtain ⟨C,ν,hC,hfin,hν,hμ⟩ := henv
  let d := (D.row.d:ℝ)
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  let J := 4 * Real.pi * (2:ℝ)^(1+d) / (1+d)
  let c := ENNReal.ofReal C
  let B := cut_visit_chart_cost * (ENNReal.ofReal K * ENNReal.ofReal J)
  let A := cut_visit_coeff D.row c (ν univ) B
  have hb : B ≠ ⊤ := by unfold B cut_visit_chart_cost; finiteness
  have ha : A ≠ ⊤ := cut_visit_coeff_finite D.row ENNReal.ofReal_ne_top (measure_ne_top _ _) hb
  refine ⟨A.toReal,ENNReal.toReal_nonneg,?_⟩
  filter_upwards [cut_path_visit_raw D (cut_path_trial D),eventually_ge_atTop (1:ℕ)] with N H hn
  intro s hs n hpos i j hij k hk l hl hkl u hu G hdom
  let X := (N:ℝ)^τ
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hX : 1 ≤ X := Real.one_le_rpow hn' (hδ.le.trans ht)
  have hx : 0 ≤ X := zero_le_one.trans hX
  let R := signRstar D.row N
  have hr : 0 < R := signRstar_pos D.row hn
  have hg : MeasurableSet G := cut_path_marks_measurable D (cut_path_trial D) s hs N δ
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
