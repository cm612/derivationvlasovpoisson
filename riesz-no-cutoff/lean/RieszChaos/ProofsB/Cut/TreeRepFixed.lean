module

public import RieszChaos.ProofsB.Cut.TreeRepShellRadial
public import RieszChaos.ProofsB.Cut.TreeShellMeas
public import RieszChaos.ProofsB.Cut.ForestVisitEstimate

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def cut_tree_rep_switches (D : CutTrial) {N : ℕ} {κ : Type} [Fintype κ]
    {i j : Fin N} (V : CutVisitLabels κ i j) (Z : Config N) : ℝ≥0∞ :=
  ∏ a, ENNReal.ofReal (switchS D.row N (Z (cut_visit_anchor V a)) (Z (V.leaf a)))

theorem cut_tree_rep_switches_meas (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    {κ : Type} [Fintype κ] {i j : Fin N} (V : CutVisitLabels κ i j) :
    Measurable (cut_tree_rep_switches D V) := by
  unfold cut_tree_rep_switches
  refine Finset.measurable_fun_prod _ fun a _ => ?_
  have h : Measurable (fun Z : Config N => (Z (cut_visit_anchor V a), Z (V.leaf a))) :=
    (measurable_pi_apply (cut_visit_anchor V a)).prodMk (measurable_pi_apply (V.leaf a))
  exact ((measurable_switchS D.row hN).comp h).ennreal_ofReal

/-- The joint fixed-offset estimate for one retained seed shell and its
attached visits. -/
theorem cut_tree_rep_fixed (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (κ : Type) [Fintype κ] {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ δ ≤ η, ∀ G ⊆ cut_tri_good_marks D s N δ, MeasurableSet G →
    ∀ i j : Fin N, ∀ V : CutVisitLabels κ i j,
    ∀ u ∈ Icc 0 (signH D.row N), ∀ r > 0, ∀ A : ℝ≥0∞,
    (∀ Z ∈ G, ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ A *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z)) →
    (∫⁻ Z in G, ENNReal.ofReal (cut_tree_shell_raw D n N s i j r u Z) *
      cut_tree_rep_switches D V Z ∂productLaw (D.F N) s N) ≤
      ENNReal.ofReal (r^(1+(D.row.d:ℝ))) *
      (B * A * (ENNReal.ofReal ((N:ℝ)^η) * ENNReal.ofReal (signM D.row N))^Fintype.card κ) := by
  obtain ⟨c,ν,hc,hfin,hν,hμ⟩ := cut_forest_ordinary_envelope D hf hF
  let J := cut_forest_speed_cost D.row 2 (ENNReal.ofReal c) (ν univ)
  let C := ((2 * 4^2 : ℝ≥0∞)^Module.finrank ℝ (Option κ → Pos))
  let d : ℝ := D.row.d
  let K := cut_forest_radial_const D.row * (2:ℝ)^(1+d)
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  have hK : 0 ≤ K := by unfold K cut_forest_radial_const; positivity
  have hJ : J ≠ ⊤ := cut_visit_speed_finite D.row _ _ ENNReal.ofReal_ne_top (measure_ne_top _ _)
  let B := C * ENNReal.ofReal K * (5400 * J)^Fintype.card κ * ν univ
  have hB : B ≠ ⊤ := by unfold B C; finiteness
  refine ⟨B,hB,?_⟩
  filter_upwards [cut_forest_visit_estimate D hf,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn δ hδ G hG hg i j V u hu r hr A hA
  let X := (N:ℝ)^η
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hX : 1 ≤ X := Real.one_le_rpow hN' hη.le
  have hv (Z) (hz : Z ∈ G) (a b : Fin N) : ‖velocity (Z a) - velocity (Z b)‖ ≤ 2*X :=
    ((cut_tri_good_mark_bounds D s N δ Z (hG hz)).2 a b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN' hδ) (by norm_num))
  let S := fun y => A * cut_tree_radial (2*r) d y
  have hm : Measurable (cut_tree_radial (2*r) d) :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  have hshell : Measurable (fun Z => ENNReal.ofReal (cut_tree_shell_raw D n N s i j r u Z)) :=
    ((cut_tree_shell_raw_meas D n N s i j r hN).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  refine (H s hs n hn κ i j V u hu (2*X) (by positivity) ν (ENNReal.ofReal c)
    (hμ N hN s hs) hν G (fun _ hz => (hG hz).1) hg hv
    _ (hshell.mul (cut_tree_rep_switches_meas D hN V))
    S (measurable_const.mul hm) (fun Z hz => mul_le_mul'
      (cut_tree_rep_shell_radial D n N s i j Z r u hr A (hA Z hz)) le_rfl)).trans ?_
  have hS : (∫⁻ y, S y) = A * ENNReal.ofReal K * ENNReal.ofReal (r^(1+d)) := by
    rw [lintegral_const_mul _ hm,cut_tree_radial_integral (show 0 < 2*r by positivity) hd,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, ← mul_assoc]
    change A * ENNReal.ofReal (K * r^(1+d)) = _
    rw [ENNReal.ofReal_mul hK, mul_assoc]
  have hc' : ENNReal.ofReal (5400 * signM D.row N) *
      cut_forest_speed_cost D.row (2*X) (ENNReal.ofReal c) (ν univ) ≤
      (5400*J) * (ENNReal.ofReal X * ENNReal.ofReal (signM D.row N)) := by
    refine (mul_le_mul' le_rfl (cut_visit_speed_scale D.row _ _ hX)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5400)]
    norm_num
    change 5400 * ENNReal.ofReal (signM D.row N) * (J * ENNReal.ofReal X) = _
    simp only [mul_assoc,mul_left_comm,mul_comm]
  rw [hS]
  refine (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' hc' _) le_rfl)).trans_eq ?_
  change C * (A * ENNReal.ofReal K * ENNReal.ofReal (r^(1+d))) *
    (((5400*J) * (ENNReal.ofReal X * ENNReal.ofReal (signM D.row N)))^Fintype.card κ * ν univ) =
    ENNReal.ofReal (r^(1+d)) * (B * A * (ENNReal.ofReal X * ENNReal.ofReal (signM D.row N))^Fintype.card κ)
  dsimp only [B]
  simp only [mul_pow,mul_assoc,mul_left_comm,mul_comm]

end RieszChaos.ProofsB
