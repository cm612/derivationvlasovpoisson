module

public import RieszChaos.ProofsB.SignCore.Sgt4CH

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem sgt4c_factor (D : CutTrial) (n N : ℕ) (s : ℝ) (L : Pos → ℝ≥0∞) (V : ℝ)
    (i j : Fin N) (k : SgtKind) (x : ℝ) (Z : Config N)
    (hz : ‖velocity (Z i) - velocity (Z j)‖ ≤ V) :
    sgt4c_G D n N s L i j k x Z =
      sgt4c_w D.row N V L k (velocity (Z j)) (velocity (Z i))
        (sgtEdge D n N s i j Z (sgt4c_pl D.row N k x)) := by
  cases k with
  | visit =>
    simp only [sgt4c_G, sgt4c_w, sgt4c_pl, sgtEdge]
    exact (sgt4c_visit_eq D.row N (Z i) (Z j) hz).symm
  | potential t S => rfl
  | link => rfl

theorem sgt4c_point (D : CutTrial) (n N : ℕ) (s : ℝ) (L : Pos → ℝ≥0∞)
    (i j : Fin N) (k : SgtKind) (Z : Config N)
    (hpt : ∀ i j : Fin N, ENNReal.ofReal (G.linkWeight D.row N D.flow.Φ s Z i j) ≤
      (ENNReal.ofReal (signH D.row N))⁻¹ * ∫⁻ t in Icc 0 (signH D.row N),
        L (sgtEdge D 0 N s i j Z (.indep t))) :
    sgtVal D n N s i j Z k ≤
      sgt4c_c (signH D.row N) k * ∫⁻ x, sgt4c_G D n N s L i j k x Z ∂sgt4c_mu (signH D.row N) k := by
  cases k with
  | visit =>
    simp [sgt4c_c, sgt4c_mu, sgt4c_G, sgtVal]
  | potential t S =>
    simp [sgt4c_c, sgt4c_mu, sgt4c_G, sgtVal]
  | link =>
    have hcongr : (∫⁻ x in Icc 0 (signH D.row N), sgt4c_G D n N s L i j .link x Z) =
        ∫⁻ t in Icc 0 (signH D.row N), L (sgtEdge D 0 N s i j Z (.indep t)) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hc : sgt4c_clamp (signH D.row N) x = x := by
        unfold sgt4c_clamp
        rw [min_eq_right hx.2, max_eq_right hx.1]
      simp only [sgt4c_G, hc]
    simp only [sgt4c_c, sgt4c_mu]
    rw [hcongr]
    exact hpt i j

theorem sgt4c_G_meas_x (D : CutTrial) (n N : ℕ) (s : ℝ)
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => D.flow.Φ p.1.1 p.1.2 p.2))
    (L : Pos → ℝ≥0∞) (hL : Measurable L) (i j : Fin N) (k : SgtKind) (Z : Config N) :
    Measurable (fun x : ℝ => sgt4c_G D n N s L i j k x Z) := by
  cases k with
  | visit => exact measurable_const
  | potential t S => exact measurable_const
  | link =>
    have hpos : Measurable (fun x : ℝ => position (independentPath D.flow.Φ s
        (sgt4c_clamp (signH D.row N) x) (Z i))) :=
      (sgt4c_indep_meas D hΦ s i).comp ((sgt4c_clamp_meas _).prodMk measurable_const)
    have hneg : Measurable (fun x : ℝ => position (independentPath D.flow.Φ s
        (sgt4c_clamp (signH D.row N) x) (Z j))) :=
      (sgt4c_indep_meas D hΦ s j).comp ((sgt4c_clamp_meas _).prodMk measurable_const)
    exact hL.comp (hpos.sub hneg)

theorem sgt4c_G_joint (D : CutTrial) (n N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => D.flow.Φ p.1.1 p.1.2 p.2))
    (L : Pos → ℝ≥0∞) (hL : Measurable L) (i j : Fin N) (k : SgtKind)
    (hk : ∀ t S, k = SgtKind.potential t S → Measurable S) :
    Measurable (fun p : Config N × ℝ => sgt4c_G D n N s L i j k p.2 p.1) := by
  cases k with
  | visit =>
    have hm : Measurable (fun p : Config N × ℝ => (p.1 i, p.1 j)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_fst)
    have hsw := (measurable_switchS D.row hN).comp hm
    exact ENNReal.measurable_ofReal.comp hsw
  | potential t S =>
    exact (hk t S rfl).comp ((cut_chart_Y_meas D n N s i j t).comp measurable_fst)
  | link =>
    have hpos : Measurable (fun p : Config N × ℝ => position (independentPath D.flow.Φ s
        (sgt4c_clamp (signH D.row N) p.2) (p.1 i))) :=
      (sgt4c_indep_meas D hΦ s i).comp (((sgt4c_clamp_meas _).comp measurable_snd).prodMk
        measurable_fst)
    have hneg : Measurable (fun p : Config N × ℝ => position (independentPath D.flow.Φ s
        (sgt4c_clamp (signH D.row N) p.2) (p.1 j))) :=
      (sgt4c_indep_meas D hΦ s j).comp (((sgt4c_clamp_meas _).comp measurable_snd).prodMk
        measurable_fst)
    exact hL.comp (hpos.sub hneg)

end RieszChaos.ProofsB
