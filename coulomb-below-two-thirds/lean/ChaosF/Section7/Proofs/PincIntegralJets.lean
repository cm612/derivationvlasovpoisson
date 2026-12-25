module
public import ChaosF.Section7.Proofs.PincVelocityJets

@[expose] public section
namespace ChaosF.S7
open Set S6 MeasureTheory RepulsiveChaos ChaosF.Proofs Filter
open scoped ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The physical suffix velocity is continuous on the physical window. -/
theorem pinc_velocity_continuousOn {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (z w : Phase) (x : Pos) :
    ContinuousOn (fun t=>pincVelocity (F:=F) L z w t x) (Icc L.I.b L.T') := by
  have hp := hF.env.data.pad_pos
  have hb : L.I.b∈paddedWindow F.E.T pad := ⟨by linarith [hF.ok.start,hL.start,hL.order],
    by linarith [hL.suffix,hL.stop,hF.ok.stop]⟩
  have hu (t : ℝ) (ht : t∈Icc L.I.b L.T') : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,hL.order,ht.1],by linarith [ht.2,hL.stop,hF.ok.stop]⟩
  have hPath (y : Phase) : ContinuousOn (fun t=>F.E.φ t L.I.b y) (Icc L.I.b L.T') :=
    fun t ht=>(hF.env.flow.deriv L.I.b hb t (hu t ht) y).continuousAt.continuousWithinAt
  unfold pincVelocity
  exact (hPath _).snd.sub (hPath _).snd

/-- Fundamental theorem of calculus for the two actual suffix paths,
including the initial spatial impulse, which is constant in x. -/
theorem pinc_velocity_integral {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (z w : Phase) (x : Pos) (u : ℝ) (hu : u∈Icc L.I.b L.T') :
    pinc F L (x,z.2) u w =
      (∫ t in Icc L.I.b u,pincVelocity (F:=F) L z w t x)+L.I.h • w.1 := by
  have hp := hF.env.data.pad_pos
  have hb : L.I.b∈paddedWindow F.E.T pad := ⟨by linarith [hF.ok.start,hL.start,hL.order],
    by linarith [hL.suffix,hL.stop,hF.ok.stop]⟩
  have hwin (t : ℝ) (ht : t∈Icc L.I.b u) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,hL.order,ht.1],by linarith [ht.2,hu.2,hL.stop,hF.ok.stop]⟩
  let zb := F.E.φ L.I.b L.I.a (x,z.2)
  let z₁ := zb+(L.I.h • w.1,w.2)
  have hd (t : ℝ) (ht : t∈uIcc L.I.b u) :
      HasDerivAt (fun t=>pinc F L (x,z.2) t w) (pincVelocity (F:=F) L z w t x) t := by
    rw [uIcc_of_le hu.1] at ht
    unfold pinc pincVelocity
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv L.I.b hb t (hwin t ht) z₁)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv L.I.b hb t (hwin t ht) zb))
  have hc := pinc_velocity_continuousOn L P Bs T pad Cf cf Λ hF hL z w x
  have hi : IntervalIntegrable (fun t=>pincVelocity (F:=F) L z w t x) volume L.I.b u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.1]
    exact hc.mono (fun t ht=>⟨ht.1,ht.2.trans hu.2⟩)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hstart : pinc F L (x,z.2) L.I.b w=L.I.h • w.1 := by
    unfold pinc
    dsimp only
    rw [hF.env.flow.self L.I.b hb,hF.env.flow.self L.I.b hb,Prod.fst_add,add_sub_cancel_left]
  rw [hstart] at hFTC
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hu.1,hFTC,sub_add_cancel]

/-- Integration of the velocity jets retains the actual suffix duration
rather than the fixed lag used to bound the flow's derivatives. -/
theorem pinc_integral_jets {F : Pred} {N : ℕ} (L : Restart N) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (ho : L.Outer) (z w : Phase) (u : ℝ) (hu : u∈Icc L.I.b L.T')
    (K : ℝ) (hK : 0≤K)
    (hV : ∀ t∈Icc L.I.b L.T',ContDiff ℝ 2 (pincVelocity (F:=F) L z w t) ∧
       ∀ x,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j (pincVelocity (F:=F) L z w t) x‖≤K*‖w‖) :
    ContDiff ℝ 2 (fun x : Pos=>pinc F L (x,z.2) u w) ∧
      ∀ x,∀ j,1≤j→j≤2→‖iteratedFDeriv ℝ j (fun x : Pos=>pinc F L (x,z.2) u w) x‖≤K*scTau N*‖w‖ := by
  have hlen := hL.suffix_len
  rw [ho.2.2.1] at hlen
  have hτ : u-L.I.b≤scTau N := by linarith [hL.order,hu.2]
  have he : (fun x : Pos=>pinc F L (x,z.2) u w)=fun x=>(∫ t in Icc L.I.b u,pincVelocity (F:=F) L z w t x)+L.I.h • w.1 :=
    funext fun x=>pinc_velocity_integral L P Bs T pad Cf cf Λ hF hL z w x u hu
  rw [he]
  exact pinc_integral_composition_jets (pincVelocity (F:=F) L z w) L.I.b u L.T' (scTau N)
    hu hτ K hK ‖w‖ (norm_nonneg _) (L.I.h • w.1) hV (pinc_velocity_continuousOn L P Bs T pad Cf cf Λ hF hL z w)

end ChaosF.S7
