module
public import ChaosF.Section6.Proofs.FrozenMeanActualModel
public import ChaosF.Section6.Proofs.XvalMeasBase
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

/-- Extending only the time argument by clamping gives global joint
continuity and a Borel first spatial derivative, without changing
any jet on the integration interval. -/
theorem frozen_left_path_time_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (z : Phase) (x : Pos) :
    let X := frozenLeftPath F (N:=N) s z
    let X₀ := fun u x => X (RepulsiveChaos.tpClamp F.E.T u) x
    Continuous (Function.uncurry X₀) ∧
    Measurable (fun u => fderiv ℝ (X₀ u) x) ∧
    ∀ u∈Icc s F.θ, X₀ u = X u := by
  dsimp only
  let X := frozenLeftPath F (N:=N) s z
  let X₀ := fun u x => X (RepulsiveChaos.tpClamp F.E.T u) x
  have hwin (u : ℝ) (hu : u∈Icc 0 F.E.T) : u∈paddedWindow F.E.T pad :=
    ⟨by linarith [hu.1,h.env.data.pad_pos],by linarith [hu.2,h.env.data.pad_pos]⟩
  have hs := hwin s ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have hz : Continuous (fun p : ℝ×Pos => (z.1-scRf N • p.2,z.2)) := by fun_prop
  have hmap : Continuous (fun p : ℝ×Pos => (RepulsiveChaos.tpClamp F.E.T p.1,s,
      (z.1-scRf N • p.2,z.2))) :=
    ((RepulsiveChaos.tpClamp_continuous _).comp continuous_fst).prodMk
      (continuous_const.prodMk hz)
  have hc : Continuous (Function.uncurry X₀) :=
    (h.env.flow.joint_continuous.comp_continuous hmap
      (fun p => ⟨hwin _ (RepulsiveChaos.tpClamp_mem h.env.data.T_pos.le _),hs,mem_univ _⟩)).fst
  refine ⟨hc,(measurable_fderiv_with_param ℝ hc).comp (measurable_id.prodMk measurable_const),?_⟩
  intro u hu
  change X (RepulsiveChaos.tpClamp F.E.T u) = X u
  rw [RepulsiveChaos.tpClamp_of_mem ⟨h.ok.start.trans (h.mem.1.trans hu.1),hu.2.trans h.ok.stop⟩]

end ChaosF.S6
