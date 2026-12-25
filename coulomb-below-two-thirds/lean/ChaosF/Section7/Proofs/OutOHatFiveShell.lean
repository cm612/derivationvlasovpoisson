module
public import ChaosF.Section7.Proofs.OutOHatFiveSetup
public import ChaosF.Section7.Proofs.OutOHatFiveEvent
public import ChaosF.Section7.Proofs.OutOPastMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 750000 in
theorem out_o_hat_five_shell (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ B D Dh : ℝ)
    (m : ℕ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hD : 0<D) (hDh : 0<Dh) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (third : Bool),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→(∃ Λ,OutRestart P F L Λ)→
      OutOHatWeightedSetup F L χ κ pad Cf B m D Dh→
      ∀ z∈Icc (F.E.ε N) (scRho N),∀ n : ℕ,1≤n→
      let U := out_o_hat_five_actual F L third χ κ z (out_o_hat_mask_bound N B m)
      let μ := curJointLaw F N L.I.a
      ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
        (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
        ∑ a,w a*U a Z≤2*Real.exp 1*(C*logScale N^4*(N*scTau N^3*L.I.h*rr L))+2*(n:ℝ)*5*J := by
  obtain ⟨Cn,hCn,hnear⟩ := out_o_past_mean pad Cf cf
  obtain ⟨N₀,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  let A := 16*coarseMassK Cf cf*(8000+400*(1+Cf))
  let T' := 32*coarseMassK Cf cf+1
  let M := 256*coarseMassK Cf cf+8
  let D' := 1024*D*(volume (Metric.ball (0:Pos) 1)).toReal*1001
  let C := 1+D'*κ^2*Dh * |A| * |T'| * |M| * Cn
  have hC : 0<C := by unfold C D'; positivity
  refine ⟨C,hC,N₀+2,?_⟩
  intro F N L third hN hF ⟨Λ,hOut⟩ hs z hz n hn U μ
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hz₀ : 0<z := (Real.rpow_pos_of_pos hp _).trans_le hz.1
  have hR : 0<scRf N := Real.rpow_pos_of_pos hp _
  have hr : 0<rr L := (out_o_mat_radius hp L hOut.2.1) ▸ Real.rpow_pos_of_pos hp _
  have hw := hwin N (by omega) F _ hF
  obtain ⟨hh,hTau⟩ := arr_rep_time hF.two hOut.1
  have htime : L.I.InTime F.E.T := ⟨hF.ok.start.trans hOut.1.start,hOut.1.order,
    hOut.1.suffix.trans (hOut.1.stop.trans hF.ok.stop),hOut.1.len⟩
  have hpad : L.I.h≤pad := hTau.trans (by linarith [hs.pad_bound,hF.env.data.pad_pos])
  have hsmall : Cf*(2*L.I.h)^2≤1/4 := by
    calc
      _ ≤ Cf*(2*scTau N)^2 := by gcongr; exact hF.env.data.C_pos.le
      _ ≤ ((1+Cf)*scTau N)^2 := by linarith only [sq_nonneg ((Cf-1)*scTau N)]
      _ ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg (by linarith [hF.env.data.C_pos]) (Real.rpow_nonneg hp.le _)) hw.small 2
      _ = _ := by norm_num
  let Dn := Cn*charge N*L.I.h*rr L
  have hNear (x : Phase) : (∫⁻ w,ENNReal.ofReal (out_o_mat_near F L false x w)
      ∂RepulsiveChaos.markLaw F.E.f L.I.a)≤ENNReal.ofReal Dn := by
    simpa only [Step.from', Bool.false_eq_true, if_false, Dn, out_o_mat_near,out_o_mat_price_symm F L false x] using
      hnear hF.two F.E L.I hF.env htime hh hpad hsmall false x _ hr
  have hA : 0≤A := by unfold A; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
  have hT' : 0≤T' := by unfold T'; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
  have hM : 0≤M := by unfold M; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
  have hτ : 0≤scTau N := Real.rpow_nonneg hp.le _
  have hl : 0≤logScale N := zero_le_one.trans (prc_logScale_ge_one hF.two)
  have hDn : 0≤Dn := by unfold Dn charge; positivity
  have hD' : 0≤D' := by unfold D'; positivity
  obtain ⟨G,hG,hmass,hRet⟩ := out_o_hat_five_event L third χ P hP Bs T pad Cf cf hχ hF hOut.1
    hOut.2.1 hs.pad_bound κ z (out_o_hat_mask_bound N B m) D' Dn hs.hat hs.off hs.mark Dh
    hDh.le hD' hDn hs.coarse_mean hs.physical_mean hNear (hs.coarse_dom 3 z hz) n hn
    (hs.conditional 3 n hn z hz)
  refine ⟨G,hG,hmass,fun Z hZ w hw J hJ hInc=>(hRet Z hZ w hw J hJ hInc).trans ?_⟩
  have he : (N:ℝ)^5*(D'*(κ*z/scRf N)^2 *
      (charge N/z^2*(Dh*(A*scTau N*scRf N^2*logScale N^2))*
        (T'*charge N*scTau N^2*logScale N)*(M*logScale N*charge N)*Dn)) =
      (D'*κ^2*Dh*A*T'*M*Cn)*logScale N^4*(N*scTau N^3*L.I.h*rr L) := by
    unfold Dn charge
    field_simp [hp.ne',hz₀.ne',hR.ne']
  rw [he]
  have hC' : D'*κ^2*Dh*A*T'*M*Cn≤C := by
    unfold C
    rw [abs_of_nonneg hA,abs_of_nonneg hT',abs_of_nonneg hM]
    linarith
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
    (by positivity : 0≤2*Real.exp 1)) _

end ChaosF.Proofs
