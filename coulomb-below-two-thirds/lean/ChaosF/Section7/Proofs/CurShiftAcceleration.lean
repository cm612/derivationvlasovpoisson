module
public import ChaosF.Section7.Proofs.CurShiftNearKernel
public import ChaosF.Section7.SignedDefs
public import ChaosF.Section6.Proofs.GuardImpulse

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

/-- The actual near remainder of the coarse truncation, as a
nonnegative pair impulse. -/
noncomputable def curNearImp (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (Z : Config N) (i k : Fin N) : ℝ :=
  charge N*∫ u in Icc L.I.a L.I.b,
    ‖F.KR (F.rel L.I.a Z i k u).1-outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Z i k u).1‖

noncomputable def curFrozenAcc (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (i j : Fin N) (u : ℝ) : Pos :=
  charge N • ∑ k∈(Finset.univ.erase i).erase j,outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Zh i k u).1 -
    ChaosF.E F.E.f u (F.path L.I.a Zh i u).1

set_option maxHeartbeats 600000 in
theorem cur_shift_acc_majorant {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Lip : ℝ≥0) (hLip : LipschitzWith Lip χ)
    (hε : 0<F.E.ε N) (hr : 0<rCur L) (hεr : F.E.ε N≤rCur L/16)
    (hRr : 32*scRf N≤rCur L) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (i j : Fin N) (u : ℝ) (hu : u∈Icc L.I.a L.I.b) :
    let Z := shift Zh ξ
    let S := (Finset.univ.erase i).erase j
    let r := rCur L
    let C := 256*(64+4*(Lip:ℝ))
    ‖F.acc L.I.a Z i j u-curFrozenAcc F L χ Zh i j u‖≤
      2*Cf*scRf N + C*scRf N*charge N*∑ k∈S,((max r ‖(F.rel L.I.a Zh i k u).1‖)^3)⁻¹ +
        charge N*∑ k∈S,‖F.KR (F.rel L.I.a Z i k u).1-outForce χ F.E.ζ (F.E.ε N) r (F.rel L.I.a Z i k u).1‖ := by
  intro Z S r C
  have hq : 0≤charge N := by unfold charge; positivity
  have hCf := hF.env.data.C_pos
  have hu' : u∈Icc F.α F.θ := ⟨hL.start.trans hu.1,hu.2.trans (hL.suffix.trans hL.stop)⟩
  have hw : u∈paddedWindow F.E.T pad := ⟨by linarith [hF.ok.start,hu'.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hu'.2,hF.env.data.pad_pos]⟩
  have hfield := sp_E_lip F.E.T pad Cf cf F.E.f hF.env.data u hw (F.path L.I.a Z i u).1 (F.path L.I.a Zh i u).1
  have hfield' := hfield.trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans
    (guard_single_shift L.I.a P Bs T pad Cf cf hF hexp Zh ξ hξ i u hu')) hCf.le)
  let K := outForce χ F.E.ζ (F.E.ε N) r
  let x := fun k=>(F.rel L.I.a Z i k u).1
  let y := fun k=>(F.rel L.I.a Zh i k u).1
  have hker (k : Fin N) : ‖F.KR (x k)-K (y k)‖≤
      C*scRf N*((max r ‖y k‖)^3)⁻¹+‖F.KR (x k)-K (x k)‖ := by
    have hdx : ‖x k-y k‖≤4*scRf N :=
      (norm_fst_le _).trans (nc_shift_bound L.I.a P Bs T pad Cf cf hF hexp Zh ξ hξ i k u hu')
    have hdxr : ‖x k-y k‖≤r/8 := by linarith
    have h := cur_shift_exterior_difference hχ hF.env.cut (F.E.ε N) r hε hr hεr Lip hLip (x k) (y k) hdxr
    have H := (norm_add_le (K (x k)-K (y k)) (F.KR (x k)-K (x k)))
    rw [show K (x k)-K (y k)+(F.KR (x k)-K (x k))=F.KR (x k)-K (y k) by abel] at H
    refine H.trans (add_le_add ?_ le_rfl)
    refine h.trans ?_
    have Hp := mul_le_mul_of_nonneg_left hdx (show 0≤64*(64+4*(Lip:ℝ)) by positivity)
    exact (div_le_div_of_nonneg_right Hp (by positivity)).trans_eq (by unfold C; ring)
  unfold Pred.acc curFrozenAcc
  change ‖(charge N • ∑ k∈S,F.KR (x k)-ChaosF.E F.E.f u (F.path L.I.a Z i u).1)-
    (charge N • ∑ k∈S,K (y k)-ChaosF.E F.E.f u (F.path L.I.a Zh i u).1)‖≤_
  rw [sub_sub_sub_comm,←smul_sub,←Finset.sum_sub_distrib]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hq]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _=>hker k)) hq) hfield').trans_eq ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  ring

end ChaosF.Proofs
