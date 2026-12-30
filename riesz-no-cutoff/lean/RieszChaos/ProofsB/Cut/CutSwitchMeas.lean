module

public import RieszChaos.ProofsB.Cut.CutDefs
public import RieszChaos.ProofsB.SwiCut

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped BigOperators

private theorem cut_meas_oneSwitch {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) (l k : Fin N) :
    Measurable (fun Z : Config N => switchC χ row N (Z l) (Z k)) := by
  have h : Measurable (fun p : Phase × Phase => switchC χ row N p.1 p.2) :=
    (swi_C_contDiff hχ row hN).continuous.measurable
  have hp : Measurable (fun Z : Config N => (Z l, Z k)) :=
    (measurable_pi_apply l).prodMk (measurable_pi_apply k)
  have hm := h.comp hp
  exact hm

theorem cut_meas_switch {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Measurable (cutSwitch χ row i j) := by
  let G (k : Fin N) (Z : Config N) :=
    (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k))
  have hG (k : Fin N) : Measurable (G k) :=
    (measurable_const.sub (cut_meas_oneSwitch hχ row hN i k)).mul (measurable_const.sub (cut_meas_oneSwitch hχ row hN j k))
  have hp := Finset.measurable_fun_prod (predictionIndexSet i j) (fun k _ => hG k)
  change Measurable (fun Z => 1 - ∏ k ∈ predictionIndexSet i j, G k Z)
  exact measurable_const.sub hp

theorem cut_meas_L_conditional {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hχm : Measurable χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ} (i j : Fin N)
    (hL : Measurable (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2)) :
    Measurable (fun p : (ℝ × Config N) × ℝ => cutL χ row L p.1.1 i j p.2 p.1.2) := by
  have he : Measurable (cutEta χ row N) :=
    measurable_const.sub (hχm.comp (measurable_id.div_const _))
  have hS : Measurable (fun p : (ℝ × Config N) × ℝ => cutSwitch χ row i j p.1.2) :=
    (cut_meas_switch hχ row hN i j).comp (measurable_snd.comp measurable_fst)
  exact (measurable_const.sub ((he.comp measurable_snd).mul hS)).mul hL

end RieszChaos.ProofsB
