module
public import ChaosF.Section7.Proofs.OutOHatFourEvent
public import ChaosF.Section7.Proofs.OutOHatFiveSetup
public import ChaosF.Section7.Proofs.OutOPastMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem out_o_hat_four_scaled_event (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ : ℝ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (D Dh : ℝ) (hD : 0<D) (hDh : 0<Dh) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N)
      (B : ℝ) (m : ℕ) {Λ : ℝ},N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L Λ →
      OutOHatWeightedSetup F L χ κ pad Cf B m D Dh →
      ∀ z∈Icc (F.E.ε N) (scRho N),∀ n : ℕ,1≤n→
      let U := out_o_hat_four_actual F L χ κ z (out_o_hat_mask_bound N B m)
      let μ := curJointLaw F N L.I.a
      ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin 4→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
          (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
          ∑ a,w a*U a Z≤2*Real.exp 1*(C*logScale N^3*(N*scTau N^3*L.I.h*rr L))+2*(n:ℝ)*4*J := by
  obtain ⟨Cn,hCn,hnear⟩ := out_o_past_mean pad Cf cf
  obtain ⟨Nw,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  let A := 16*coarseMassK Cf cf*(8000+400*(1+Cf))
  let E := 32*coarseMassK Cf cf+1
  let nCf := 1024*D*(volume (Metric.ball (0:Pos) 1)).toReal*1001
  let C := 1 + nCf*κ^2*Dh*27*|A| *|E| *Cn
  have hC : 0<C := by unfold C nCf; positivity
  refine ⟨C,hC,Nw,?_⟩
  intro F N L B m Λ hN hF hout hsetup z hz n hn U μ
  have hL := hout.1
  have hO := hout.2.1
  have hw := hwin N hN F L.I.a hF
  have hpad := hsetup.pad_bound
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn0 _
  have hlog := prc_logScale_ge_one hF.two
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn0 _
  have hz₀ : 0<z := (Real.rpow_pos_of_pos hn0 _).trans_le hz.1
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,
    hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  obtain ⟨hh,htau⟩ := arr_rep_time hF.two hL
  have hdp : 0<rr L := (out_o_mat_radius hn0 L hO) ▸ Real.rpow_pos_of_pos hn0 _
  have hp : L.I.h ≤ pad := htau.trans (by linarith [hF.env.data.pad_pos])
  have hsmall : Cf*(2*L.I.h)^2 ≤ 1/4 := by
    calc
      _ ≤ Cf*(2*scTau N)^2 := by gcongr; exact hF.env.data.C_pos.le
      _ ≤ ((1+Cf)*scTau N)^2 := by linarith only [sq_nonneg ((Cf-1)*scTau N)]
      _ ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (by positivity [hF.env.data.C_pos]) hw.small 2
      _ = _ := by norm_num
  let Dn := Cn*charge N*L.I.h*rr L
  have hcharge : 0≤charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hDn : 0≤Dn := by unfold Dn; positivity
  have hNear (x : Phase) : (∫⁻ w, ENNReal.ofReal (out_o_mat_near F L false x w)
      ∂RepulsiveChaos.markLaw F.E.f L.I.a)≤ENNReal.ofReal Dn := by
    change (∫⁻ w, ENNReal.ofReal (out_o_mat_near F L false x w)
      ∂RepulsiveChaos.markLaw F.E.f (L.I.from' false))≤ENNReal.ofReal Dn
    simpa only [out_o_mat_near, out_o_mat_price_symm F L false x, Dn] using
      hnear hF.two F.E L.I hF.env ht hh hp hsmall false x _ hdp
  obtain ⟨G,hG,hGp,hTest⟩ := out_o_hat_four_event L χ P hP Bs T pad Cf cf hχ hF hL hw hpad
    κ z (out_o_hat_mask_bound N B m) nCf Dn hsetup.hat hsetup.off hsetup.mark Dh hDh.le
    (by unfold nCf; positivity) hDn hsetup.coarse_mean hsetup.physical_mean hNear
    (hsetup.coarse_dom 2 z hz) n hn (hsetup.conditional 2 n hn z hz)
  refine ⟨G,hG,hGp,fun p hp w hw J hJ hrow=> (hTest p hp w hw J hJ hrow).trans ?_⟩
  have hA : 0≤A := by unfold A; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
  have hE : 0≤E := by unfold E; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
  have hscale : (N:ℝ)^4*(nCf*(κ*z/scRf N)^2*
      ((charge N/z^2)*(Dh*(27*A*scTau N*scRf N^2*logScale N^2))*
      (E*charge N*scTau N^2*logScale N)*Dn)) =
      (nCf*κ^2*Dh*27*|A| *|E| *Cn)*logScale N^3*(N*scTau N^3*L.I.h*rr L) := by
    rw [abs_of_nonneg hA,abs_of_nonneg hE]
    unfold Dn charge
    field_simp [hn0.ne',hR.ne',hz₀.ne']
  change 2*Real.exp 1*((N:ℝ)^4*(nCf*(κ*z/scRf N)^2*
      ((charge N/z^2)*(Dh*(27*A*scTau N*scRf N^2*logScale N^2))*
      (E*charge N*scTau N^2*logScale N)*Dn))) + 2*(n:ℝ)*4*J ≤ _
  rw [hscale]
  have hc : nCf*κ^2*Dh*27*|A| *|E| *Cn≤C := by unfold C; linarith
  gcongr

end ChaosF.Proofs
