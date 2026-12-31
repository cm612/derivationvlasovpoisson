module

public import RieszChaos.ProofsB.SignCore.Sgt4CG
public import RieszChaos.ProofsB.SignCore.Sgt4A
public import RieszChaos.ProofsB.Cut.TreeJoint

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The constant in front of an edge after integrating its offset. -/
noncomputable def sgt4c_c (h : ℝ) : SgtKind → ℝ≥0∞
  | .link => (ENNReal.ofReal h)⁻¹
  | _ => 1

/-- The offset measure of an edge: the window for links, a point mass otherwise. -/
noncomputable def sgt4c_mu (h : ℝ) : SgtKind → Measure ℝ
  | .link => volume.restrict (Icc 0 h)
  | _ => Measure.dirac 0

instance sgt4c_mu_finite (h : ℝ) (k : SgtKind) : IsFiniteMeasure (sgt4c_mu h k) := by
  cases k with
  | link => exact ⟨by simp [sgt4c_mu]⟩
  | visit => unfold sgt4c_mu; infer_instance
  | potential t S => unfold sgt4c_mu; infer_instance

theorem sgt4c_mu_univ {h : ℝ} (hh : 0 < h) (k : SgtKind) :
    sgt4c_c h k * sgt4c_mu h k univ = 1 := by
  cases k with
  | link =>
    simp only [sgt4c_c, sgt4c_mu]
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hh).ne' ENNReal.ofReal_ne_top
  | visit => simp [sgt4c_c, sgt4c_mu]
  | potential t S => simp [sgt4c_c, sgt4c_mu]

/-- The place of an edge of kind `k` at offset `x`. -/
noncomputable def sgt4c_pl (row : ScalesRow) (N : ℕ) : SgtKind → ℝ → SgtPlace
  | .visit, _ => .start
  | .potential t _, _ => .pred t
  | .link, x => .indep (sgt4c_clamp (signH row N) x)

theorem sgt4c_edge_meas (D : CutTrial) (n N : ℕ) (s : ℝ) (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => D.flow.Φ p.1.1 p.1.2 p.2))
    (i j : Fin N) (p : SgtPlace) : Measurable (fun Z : Config N => sgtEdge D n N s i j Z p) := by
  have hπ (a : Fin N) : Measurable (fun Z : Config N => position (Z a)) :=
    measurable_fst.comp (measurable_pi_apply a)
  cases p with
  | start => exact (hπ i).sub (hπ j)
  | pred t => exact cut_chart_Y_meas D n N s i j t
  | indep t =>
    have hI (k : Fin N) : Measurable (fun Z : Config N =>
        position (independentPath D.flow.Φ s t (Z k))) :=
      measurable_fst.comp (hΦ.comp ((measurable_const.prodMk measurable_const).prodMk
        (measurable_pi_apply k)))
    exact (hI i).sub (hI j)

end RieszChaos.ProofsB
