module
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixShiftPart
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.SubMixturePrimitive

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos.N2 Set MeasureTheory

theorem cut_mix_shift_A_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hn : 1 ≤ N)
    {c B ν L s : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hs : s ∈ Icc 0 D.T) :
    Measurable (Function.uncurry (n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ)) := by
  rw [← cut_mix_A_eq D hm hn hc hcB hν hL hL1 hs]
  have h := (cut_sub_mix_A_smooth D (cut_path_flow_all D) hm hn hc hcB hν L).continuousOn
  have hm' : Continuous (fun p : Phase × Phase => (s,p)) := continuous_const.prodMk continuous_id
  exact (h.comp_continuous hm' (fun p => ⟨profileTimeInterval_subset hs,mem_univ _⟩)).measurable

theorem cut_mix_shift_grad_meas {p : Phase → Phase → ℝ} (hp : Continuous (Function.uncurry p)) :
    Measurable (Function.uncurry (midPrimitiveG p)) := by
  let F (z : Pos × Phase) (v : Pos) := p (z.1,v) z.2
  have hm : Continuous (Function.uncurry F) :=
    hp.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd :
      Continuous (fun q : (Pos × Phase) × Pos => ((q.1.1,q.2),q.1.2)))
  let e (q : Phase × Phase) : (Pos × Phase) × Pos := ((q.1.1,q.2),q.1.2)
  have he : Measurable e := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  exact (measurable_fderiv_with_param ℝ hm).comp he

theorem cut_mix_shift_grad_time (p : ℝ → Phase → Phase → ℝ)
    (hp : Continuous (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2)) (s : ℝ) :
    Measurable (Function.uncurry (midPrimitiveG (p s))) :=
  cut_mix_shift_grad_meas (hp.comp (continuous_const.prodMk continuous_id :
    Continuous (fun q : Phase × Phase => (s,q))))

theorem cut_mix_shift_G_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) {N : ℕ} (hn : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) (h s : ℝ) :
    Measurable (Function.uncurry (midPrimitiveG (cut_mix_p D h r N s))) := by
  have hβ := cut_sub_mix_shell_param D hm ha hn hr
  have hp := cut_sub_mix_primitive_smooth D (cut_path_flow_all D) (h:=h) hβ
  exact cut_mix_shift_grad_time (cut_mix_p D h r N) hp.continuous s

end RieszChaos.ProofsB
