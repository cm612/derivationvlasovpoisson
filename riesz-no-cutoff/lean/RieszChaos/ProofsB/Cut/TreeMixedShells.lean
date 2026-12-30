module

public import RieszChaos.ProofsB.Cut.TreeMixedTests
public import RieszChaos.ProofsB.Cut.TreeRepShellRadial
public import RieszChaos.ProofsB.Cut.TreeShellMeas

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

/-- A chart factor keeps a visit, an ordinary prediction, or a specified
shell of a repeated prediction. -/
noncomputable def cut_tree_shell_factor (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (u r : Option ℝ) (Z : Config N) : ℝ≥0∞ :=
  match u,r with
  | some t,some r => ENNReal.ofReal (cut_tree_shell_raw D n N s i j r t Z)
  | _,_ => cut_forest_actual D n N s i j u Z

/-- Simultaneous fixed-offset moment for a selected forest that contains
any number of retained repeated-seed shells. Each shell pays its own
radius and every switch is still integrated in the joint law. -/
theorem cut_tree_mixed_shells (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (U W : ι → Option ℝ),
    (∀ a t, U a = some t → t ∈ Icc 0 (signH D.row N)) →
    (∀ a r, W a = some r → 0 < r) →
    ∀ δ ≤ η, ∀ G ⊆ cut_tri_good_marks D s N δ, MeasurableSet G →
    ∀ K : ℝ≥0∞,
    (∀ Z ∈ G, ∀ i j : Fin N, i ≠ j → ∀ u ∈ Icc 0 (signH D.row N),
      ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ K *
        cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z)) →
    let R := fun a => (W a).elim (signRstar D.row N) (fun r => 2*r)
    (∫⁻ Z in G, ∏ a, cut_tree_shell_factor D n N s (T.child a) (T.parent (T.child a)) (U a) (W a) Z
      ∂productLaw (D.F N) s N) ≤
      ((2 * 4^m : ℝ≥0∞)^Module.finrank ℝ (ι → Pos)) *
        ∏ a, match U a with
        | none => C * ENNReal.ofReal ((N:ℝ)^η) * ENNReal.ofReal (signM D.row N)
        | some _ => C * K * ENNReal.ofReal (R a^(1+(D.row.d:ℝ))) := by
  obtain ⟨c,ν,hc,hfin,hν,hμ⟩ := cut_forest_ordinary_envelope D hf hF
  let J := cut_forest_speed_cost D.row 2 (ENNReal.ofReal c) (ν univ)
  let L := ENNReal.ofReal (cut_forest_radial_const D.row) * ν univ
  let C := 5400*J + L
  have hJ : J ≠ ⊤ := cut_visit_speed_finite D.row _ _ ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine ⟨C,by unfold C L; finiteness,?_⟩
  filter_upwards [cut_tree_chart_tests D hf m,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn ι _ T U W hU hW δ hδ G hG hg K hK R
  let X := (N:ℝ)^η
  let d : ℝ := D.row.d
  have hd := row_d_nonneg_of_isSignScaleRow D.hrow
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hX : 1 ≤ X := Real.one_le_rpow hN' hη.le
  have hvel (Z) (hz : Z ∈ G) (i j : Fin N) : ‖velocity (Z i) - velocity (Z j)‖ ≤ 2*X :=
    ((cut_tri_good_mark_bounds D s N δ Z (hG hz)).2 i j).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN' hδ) (by norm_num))
  let S := fun a y => K * cut_tree_radial (R a) d y
  have hm (a : ι) : Measurable (cut_tree_radial (R a) d) :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  have hfactor (a : ι) : Measurable (cut_tree_shell_factor D n N s
      (T.child a) (T.parent (T.child a)) (U a) (W a)) := by
    cases U a with
    | none =>
      cases W a <;>
        change Measurable (cut_forest_actual D n N s (T.child a) (T.parent (T.child a)) none) <;>
        exact cut_forest_actual_meas D n N hN s _ _ _
    | some u =>
      cases W a with
      | none =>
        change Measurable (cut_forest_actual D n N s (T.child a) (T.parent (T.child a)) (some u))
        exact cut_forest_actual_meas D n N hN s _ _ _
      | some r =>
        change Measurable (fun Z => ENNReal.ofReal (cut_tree_shell_raw D n N s
          (T.child a) (T.parent (T.child a)) r u Z))
        exact ((cut_tree_shell_raw_meas D n N s _ _ r hN).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal
  refine (H s hs n hn ι T U hU (2*X) (by positivity) ν (ENNReal.ofReal c)
    (hμ N hN s hs) hν G (fun _ hz => (hG hz).1) hg _
    (Finset.measurable_fun_prod _ fun a _ => hfactor a) S (fun a => measurable_const.mul (hm a)) ?_).trans ?_
  · intro Z hz
    refine Finset.prod_le_prod fun a _ => ?_
    have hne : T.child a ≠ T.parent (T.child a) :=
      fun h => (T.lower _ (T.active a)).ne (congrArg T.depth h.symm)
    unfold cut_forest_output
    cases hu : U a with
    | none =>
      simp only [cut_tree_shell_factor,cut_forest_actual,cut_forest_test,cut_forest_edge,
        cut_forest_switch_eq D.row N _ _ (hvel Z hz _ _)]
      exact le_of_eq (congrArg ENNReal.ofReal (cut_forest_switch_symm _ _ _ _))
    | some u =>
      have H' := hK Z hz _ _ hne u (hU a u hu)
      cases hw : W a with
      | none =>
        simpa only [cut_tree_shell_factor,cut_forest_actual,cut_forest_test,cut_forest_edge,S,R,hw,d,Option.elim]
          using H'
      | some r =>
        simpa only [cut_tree_shell_factor,cut_forest_test,cut_forest_edge,S,R,hw,d,Option.elim]
          using cut_tree_rep_shell_radial D n N s _ _ Z r u (hW a r hw) K H'
  · apply mul_le_mul' le_rfl
    refine Finset.prod_le_prod fun a _ => ?_
    cases hu : U a with
    | none =>
      unfold cut_forest_cost
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5400)]
      refine (mul_le_mul' le_rfl (cut_visit_speed_scale D.row _ _ hX)).trans ?_
      have he : ENNReal.ofReal (5400:ℝ) = (5400:ℝ≥0∞) := by norm_num
      rw [he]
      refine le_trans ?_ (mul_le_mul' (mul_le_mul' (le_add_of_nonneg_right
        (zero_le : 0 ≤ L)) le_rfl) le_rfl)
      change 5400 * ENNReal.ofReal (signM D.row N) * (J * ENNReal.ofReal X) ≤ _
      apply le_of_eq
      simp only [mul_assoc,mul_comm,mul_left_comm,X]
    | some u =>
      have hR : 0 < R a := by
        dsimp [R]
        cases hw : W a with
        | none => exact signRstar_pos D.row hN
        | some b => exact mul_pos (by norm_num) (hW a b hw)
      have hL : 0 ≤ cut_forest_radial_const D.row := by unfold cut_forest_radial_const; positivity
      rw [cut_forest_cost,lintegral_const_mul _ (hm a),cut_tree_radial_integral hR hd]
      change (K * ENNReal.ofReal (cut_forest_radial_const D.row * (R a)^(1+d))) * ν univ ≤ _
      rw [ENNReal.ofReal_mul hL]
      refine le_trans ?_ (mul_le_mul' (mul_le_mul' (le_add_of_nonneg_left
        (zero_le : 0 ≤ 5400 * J)) le_rfl) le_rfl)
      dsimp only [L]
      apply le_of_eq
      simp only [mul_assoc,mul_comm,mul_left_comm,d]

end RieszChaos.ProofsB
