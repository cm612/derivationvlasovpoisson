module

public import RieszChaos.ProofsB.SwiCut
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

namespace RieszChaos.ProofsB

set_option backward.isDefEq.respectTransparency true in
/-- The actual first-velocity switch derivative is jointly measurable in
the two marks. -/
theorem cut_switch_first_derivative_measurable {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun q : Phase × Phase =>
      fderiv ℝ (fun v : Pos => switchC χ row N (q.1.1,v) q.2) q.1.2) := by
  let F (q : Pos × Phase) (v : Pos) := switchC χ row N (q.1,v) q.2
  let m (q : (Pos × Phase) × Pos) : Phase × Phase := ((q.1.1,q.2),q.1.2)
  have hmap : Continuous m := by dsimp [m]; fun_prop
  have hc : Continuous (fun q : Phase × Phase => switchC χ row N q.1 q.2) :=
    (swi_C_contDiff hχ row hN).continuous
  have hf := hc.comp hmap
  change Continuous (Function.uncurry F) at hf
  let e (q : Phase × Phase) : (Pos × Phase) × Pos := ((q.1.1,q.2),q.1.2)
  have he : Measurable e := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hmeas := (measurable_fderiv_with_param ℝ hf).comp he
  exact hmeas

end RieszChaos.ProofsB
