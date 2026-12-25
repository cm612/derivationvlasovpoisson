module
public import ChaosF.Section7.Proofs.SignedIncrVelocityBound
public import ChaosF.Section7.Proofs.SignedIncrPrimitiveDerivative

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Filter
set_option backward.isDefEq.respectTransparency false

/-- The derivative of the actual suffix shift, including both
endpoints of the physical time interval. Extend the force difference
by a clamp lying strictly inside the padded reference window. -/
theorem q_derivative_time {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (Zh Z : Config N) (i j : Fin N) (t : ℝ) (ht : t∈Icc L.I.b L.T') :
    HasDerivAt (Qhat F L χ Zh Z i j)
      (signedIncrShiftVel (F:=F) L (Uhat F L χ Zh Z) Z i j t-
       signedIncrShiftVel (F:=F) L (Uhat F L χ Zh Z) Z j i t) t := by
  let I := Icc (-pad/2) (F.E.T+pad/2)
  have hpad := hF.env.data.pad_pos
  have hT : 0≤F.E.T := by linarith [hF.ok.start,hF.ok.order,hF.ok.stop]
  have hI : -pad/2≤F.E.T+pad/2 := by linarith
  have hwin : I⊆paddedWindow F.E.T pad := by
    intro u hu; exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have ha : L.I.a∈I := ⟨by linarith [hF.ok.start,hL.start],by linarith [hL.order,hL.suffix,hL.stop,hF.ok.stop]⟩
  have hb : L.I.b∈I := ⟨by linarith [ha.1,hL.order],by linarith [hL.suffix,hL.stop,hF.ok.stop]⟩
  have ht' : t∈Ioo (-pad/2) (F.E.T+pad/2) := ⟨by linarith [hF.ok.start,hL.start,hL.order,ht.1],by linarith [ht.2,hL.stop,hF.ok.stop]⟩
  let clamp := fun u : ℝ=>min (F.E.T+pad/2) (max (-pad/2) u)
  have hclamp : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
  have hcI (u : ℝ) : clamp u∈I := ⟨le_min hI (le_max_left _ _),min_le_left _ _⟩
  have hc (u : ℝ) (hu : u∈I) : clamp u=u := by simp [clamp,max_eq_right hu.1,min_eq_right hu.2]
  have hPath (s : ℝ) (hs : s∈I) (z : Phase) : ContinuousOn (fun u=>F.E.φ u s z) I :=
    fun u hu=>(hF.env.flow.deriv s (hwin hs) u (hwin hu) z).continuousAt.continuousWithinAt
  have hU (l : Fin N) : ContinuousOn (Uhat F L χ Zh Z l) I := by
    unfold Uhat pinc
    exact ((hPath L.I.b hb _).fst).sub ((hPath L.I.b hb _).fst)
  have hrel (a k : Fin N) : ContinuousOn (fun u=>(F.rel L.I.a Z a k u).1) I :=
    ((hPath L.I.a ha (Z a)).sub (hPath L.I.a ha (Z k))).fst
  let g := fun a k u=>F.KR ((F.rel L.I.a Z a k u).1+Uhat F L χ Zh Z a u-Uhat F L χ Zh Z k u)-F.KR ((F.rel L.I.a Z a k u).1)
  have hg (a k : Fin N) : ContinuousOn (g a k) I :=
    (hF.ok.trunc.smooth.continuous.comp_continuousOn (((hrel a k).add (hU a)).sub (hU k))).sub
      (hF.ok.trunc.smooth.continuous.comp_continuousOn (hrel a k))
  have hprim (a k : Fin N) :
      HasDerivAt (fun q=>∫ u in L.I.b..q,(q-u) • g a k u) (∫ u in L.I.b..t,g a k u) t := by
    let g' := g a k ∘ clamp
    have hg' : Continuous g' := continuousOn_univ.mp ((hg a k).comp hclamp.continuousOn (fun u _=>hcI u))
    have H := signed_incr_weighted_primitive_deriv hg' L.I.b t
    have he : (∫ u in L.I.b..t,g' u)=∫ u in L.I.b..t,g a k u := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact congrArg (g a k) (hc u ⟨(le_min hb.1 ht'.1.le).trans hu.1,hu.2.trans (max_le hb.2 ht'.2.le)⟩)
    rw [he] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with q hq
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈I := ⟨(le_min hb.1 hq.1.le).trans hu.1,hu.2.trans (max_le hb.2 hq.2.le)⟩
    change (q-u) • g a k u=(q-u) • g' u
    rw [show g' u=g a k u from congrArg (g a k) (hc u hu')]
  have hd (a b : Fin N) : HasDerivAt (shiftQ F L (Uhat F L χ Zh Z) Z a b)
      (signedIncrShiftVel (F:=F) L (Uhat F L χ Zh Z) Z a b t) t := by
    unfold shiftQ signedIncrShiftVel
    exact (HasDerivAt.fun_sum (fun k _=>hprim a k)).const_smul (charge N)
  exact (hd i j).sub (hd j i)

end ChaosF.S7
