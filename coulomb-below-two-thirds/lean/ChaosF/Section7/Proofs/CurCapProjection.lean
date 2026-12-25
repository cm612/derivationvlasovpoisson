module
public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section7.Proofs.CurCapScale
public import ChaosF.Section7.Proofs.CurProjectionGeometry
public import ChaosF.Section7.Proofs.SignedIncrOccupationCap
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- The frozen translation preserves the monotone projection of the
relative Vlasov path, and the score coefficient is controlled by
the original relative speed on the support of the shifted force. -/
theorem cur_cap_projection {F : Pred} {N : ℕ} (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (L : Restart N) (Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hP : F.P.Ok)
    (Z : Config N) (i j : Fin N) (y : ℝ→Pos) (hy : ContDiff ℝ 1 y)
    (hY : ∀ t∈Icc L.I.a L.I.b,‖y t‖≤scRf N ∧ ‖deriv y t‖≤scBf N/4)
    (hs : 2*Cf*scTau N≤scBf N/2) (hspace : 3*scRf N≤scBf N) (hρR : scRho N≤scRf N) :
    let v := (F.rel L.I.a Z i j F.α).2
    let w := ‖v‖
    let Y := fun t=>(F.rel L.I.a Z i j t).1+y t
    scBf N<w →
    ∃ e : Pos,‖e‖=1 ∧ ∃ g' : ℝ→ℝ,
      (∀ t∈Icc L.I.a L.I.b,HasDerivAt (fun u=>inner ℝ e (Y u)) (g' t) t ∧ w/4≤g' t) ∧
      ContinuousOn g' (Icc L.I.a L.I.b) ∧
      (∀ t∈Icc L.I.a L.I.b,‖Y t‖<scRho N→‖F.coef L.I.a Z i j t‖≤2*Cf*w) := by
  intro v w Y hw
  have hN := hF.two
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hw0 : 0<w := hb.trans hw
  have htwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have ha : L.I.a∈paddedWindow F.E.T pad := htwin _ ⟨le_rfl,hL.order⟩
  have hsub (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈Icc F.α F.θ := ⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
  have hv (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : ‖(F.rel L.I.a Z i j t).2-v‖≤w/2 :=
    (cap_rel_vel_bound L.I.a Z P Bs T pad Cf cf hF i j t (hsub t ht)).trans (by linarith)
  have hder (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : HasDerivAt (fun u=>(F.rel L.I.a Z i j u).1) (F.rel L.I.a Z i j t).2 t := by
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv _ ha t (htwin t ht) (Z i))).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv _ ha t (htwin t ht) (Z j)))
  have hc (k : Fin N) : ContinuousOn (F.path L.I.a Z k) (Icc L.I.a L.I.b) := fun t ht=>
    (hF.env.flow.deriv _ ha t (htwin t ht) _).continuousAt.continuousWithinAt
  have hVc : ContinuousOn (fun t=>(F.rel L.I.a Z i j t).2) (Icc L.I.a L.I.b) := ((hc i).sub (hc j)).snd
  obtain ⟨e,he,g',hg',hgc⟩ := cur_projection_geometry v (fun t=>(F.rel L.I.a Z i j t).1) y
    (fun t=>(F.rel L.I.a Z i j t).2) L.I.a L.I.b hw0 hder hy hVc hv
    (fun t ht=>(hY t ht).2.trans (by linarith))
  refine ⟨e,he,g',hg',hgc,?_⟩
  intro t ht hvisit
  have hrelpos : ‖(F.rel L.I.a Z i j t).1‖≤w := by
    have h := norm_sub_le (Y t) (y t)
    unfold Y at h
    rw [add_sub_cancel_right] at h
    linarith [(hY t ht).1,hvisit,hρR,hspace]
  have hrelvel : ‖(F.rel L.I.a Z i j t).2‖≤2*w := by
    have h := norm_add_le ((F.rel L.I.a Z i j t).2-v) v
    rw [sub_add_cancel] at h
    linarith [hv t ht]
  have hphase : ‖F.rel L.I.a Z i j t‖≤2*w := by rw [Prod.norm_def]; exact max_le (by linarith) hrelvel
  have hω := hP.ω.2.1 (w/scBf N)
  rw [F.coef_eq_vel]
  rw [norm_smul,Real.norm_of_nonneg hω.1]
  calc
    _ ≤ ‖F.E.s t (F.path L.I.a Z i t)-F.E.s t (F.path L.I.a Z j t)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hω.2
    _ ≤ Cf*‖F.rel L.I.a Z i j t‖ := hF.env.vel.lip (htwin t ht) _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hphase hF.env.data.C_pos.le).trans_eq (by ring)

end ChaosF.Proofs
