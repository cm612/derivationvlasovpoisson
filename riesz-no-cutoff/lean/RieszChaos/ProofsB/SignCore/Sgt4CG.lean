module

public import RieszChaos.ProofsB.SignCore.Sgt4CW
public import RieszChaos.ProofsB.Cut.CutPathMeas
public import RieszChaos.ProofsB.Cut.ChartSpatial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The integrand of one edge at offset `x`; the offset is used only by links. -/
noncomputable def sgt4c_G (D : CutTrial) (n N : ℕ) (s : ℝ) (L : Pos → ℝ≥0∞) (i j : Fin N) :
    SgtKind → ℝ → Config N → ℝ≥0∞
  | .visit, _, Z => ENNReal.ofReal (switchS D.row N (Z i) (Z j))
  | .potential t S, _, Z => S (cut_tree_position D n N s i j t Z)
  | .link, x, Z => L (sgtEdge D 0 N s i j Z (.indep (sgt4c_clamp (signH D.row N) x)))

theorem sgt4c_indep_meas (D : CutTrial) (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => D.flow.Φ p.1.1 p.1.2 p.2))
    (s : ℝ) {N : ℕ} (i : Fin N) :
    Measurable (fun p : ℝ × Config N => position (independentPath D.flow.Φ s p.1 (p.2 i))) :=
  measurable_fst.comp (hΦ.comp (((measurable_const.add measurable_fst).prodMk measurable_const).prodMk
    ((measurable_pi_apply i).comp measurable_snd)))

theorem sgt4c_clamp_meas (h : ℝ) : Measurable (sgt4c_clamp h) :=
  measurable_const.max (measurable_const.min measurable_id)

end RieszChaos.ProofsB
