module

public import RieszChaos.ProofsB.Cut.TreeShellIntegrated
public import RieszChaos.ProofsB.Cut.TreeRowAssemble

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

theorem cut_tree_integrated_factor_meas (D : CutTrial) (n N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (i j : Fin N) (p : Bool) (r : Option ℝ) :
    Measurable (cut_tree_integrated_factor D n N s i j p r) := by
  cases p
  · exact cut_forest_actual_meas D n N hN s i j none
  · cases r with
    | some r => exact (cut_tree_shell_impulse_meas D n N s i j r hN).ennreal_ofReal
    | none =>
      let h := signH D.row N
      have H := (cut_triple_raw_measurable D n N s hN
        (cut_triple_symbol_continuous D N hN).measurable i j).abs
      have he : (fun Z => ∫ u in (0:ℝ)..h, |cut_raw D n N s i j u Z|) =
          fun Z => ∫ u in Ioc 0 h, |cut_raw D n N s i j u Z| :=
        funext fun _ => intervalIntegral.integral_of_le (signH_pos D.row hN).le
      change Measurable (fun Z => ENNReal.ofReal (∫ u in (0:ℝ)..h, |cut_raw D n N s i j u Z|))
      rw [show (fun Z => ENNReal.ofReal (∫ u in (0:ℝ)..h, |cut_raw D n N s i j u Z|)) =
        ENNReal.ofReal ∘ (fun Z => ∫ u in Ioc 0 h, |cut_raw D n N s i j u Z|) from
        congrArg (fun f => ENNReal.ofReal ∘ f) he]
      exact (H.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 h))).measurable.ennreal_ofReal

end RieszChaos.ProofsB
