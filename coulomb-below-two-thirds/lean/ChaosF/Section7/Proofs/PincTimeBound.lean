module
public import ChaosF.Section7.Proofs.SignedIncrUhat

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs
set_option backward.isDefEq.respectTransparency false

/-- The zeroth and time-derivative budgets of the actual, unscaled
pinc. No assumption that the phase perturbation w is small. -/
theorem pinc_time_bound {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (ho : L.Outer)
    (z w : Phase) (u : ℝ) (hu : u∈Icc L.I.b L.T') :
    ‖pinc F L z u w‖≤(1+Real.exp (max 1 Cf))*scTau N*‖w‖ ∧
    ‖deriv (fun t=>pinc F L z t w) u‖≤Real.exp (max 1 Cf)*‖w‖ := by
  obtain ⟨hpos,hphase⟩ := signed_incr_pinc_propagation L P Bs T pad Cf cf hF hL ho z w u hu
  refine ⟨hpos,?_⟩
  have hpad := hF.env.data.pad_pos
  have hb : L.I.b∈paddedWindow F.E.T pad := ⟨by linarith [hF.ok.start,hL.start,hL.order],
    by linarith [hL.suffix,hL.stop,hF.ok.stop]⟩
  have hu' : u∈paddedWindow F.E.T pad := ⟨by linarith [hF.ok.start,hL.start,hL.order,hu.1],
    by linarith [hu.2,hL.stop,hF.ok.stop]⟩
  let zb := F.E.φ L.I.b L.I.a z
  let z₁ := zb+(L.I.h • w.1,w.2)
  have hd : HasDerivAt (fun t=>pinc F L z t w) ((F.E.φ u L.I.b z₁).2-(F.E.φ u L.I.b zb).2) u := by
    unfold pinc
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hF.env.flow.deriv L.I.b hb u hu' z₁)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hF.env.flow.deriv L.I.b hb u hu' zb))
  rw [hd.deriv]
  exact (norm_snd_le _).trans hphase

end ChaosF.S7
