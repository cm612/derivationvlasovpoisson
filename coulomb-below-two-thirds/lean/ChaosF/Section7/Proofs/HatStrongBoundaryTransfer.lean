module
public import ChaosF.Section7.Proofs.HatStrongBoundaryScales
public import ChaosF.Section7.Proofs.ArrHatDefs
public import ChaosF.Section7.Proofs.QDerivativeTime
public import ChaosF.Section7.Proofs.StgBdyTime

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000 in
/-- A small past partner does not need a new translated probability
estimate: on its short boundary clock the correction is smaller
than epsilon, despite being larger at general suffix times.
For z at least the boundary radius its global positional budget already suffices. Adapted from P’s direct-partner transfer. -/
theorem w2_hat_strong_boundary_transfer {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (ξ : Fin N→Pos)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ z C r : ℝ) (hr : scRdir N ≤ r)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (hκ : 0≤κ) (hz : F.E.ε N≤z) (hC : 0≤C)
    (hCf : 2*Cf*scTau N≤scBf N/32) (hRτ : 2*(scRf N/scTau N)≤scBf N/16)
    (hRh : scRf N*L.I.h/scTau N≤scRdir N)
    (hshort : C*T0 L*((11+3*(κ+1))*r/(scBf N/4))≤F.E.ε N)
    (i j : Fin N) (hpr : L.I.pr F.E false (shift Zh ξ i) (shift Zh ξ j)≤r)
    (hQ : F.mult L.I.a (shift Zh ξ) i j≠0→∀ t∈Icc L.I.b L.T',‖Qhat F L χ Zh (shift Zh ξ) i j t‖≤r)
    (hV : F.mult L.I.a (shift Zh ξ) i j≠0→∀ t∈Icc L.I.b L.T',‖deriv (Qhat F L χ Zh (shift Zh ξ) i j) t‖≤C*T0 L)
    (hf : Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z (Icc L.I.b L.T') i j) :
    Fine F L false (shift Zh ξ) (ypos F L false (shift Zh ξ)) (κ+1) z (Icc L.I.b L.T') i j := by
  let Z := shift Zh ξ
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide) hF.two)
  have hR : 0 < r := (show 0 < scRdir N by unfold scRdir scRf powScale; positivity).trans_le hr
  have hB : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hz₀ : 0≤z := (Real.rpow_nonneg hn.le _).trans hz
  have hT : 0≤T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  obtain ⟨hne,hfast,t,ht,hvis⟩ := hf
  refine ⟨hne,hfast,t,ht,?_⟩
  by_cases hm : F.mult L.I.a Z i j=0
  · have H : ‖ypos F L false Z i j t‖≤κ*z := by simpa [arr_hat_y,Z,hm] using hvis
    nlinarith
  let Q := Qhat F L χ Zh Z i j
  have H : ‖ypos F L false Z i j t+Q t‖≤κ*z := by simpa [arr_hat_y,Z,hm,Q] using hvis
  have H' : ‖ypos F L false Z i j t‖≤κ*z+‖Q t‖ := by
    have hh := norm_sub_le (ypos F L false Z i j t+Q t) (Q t)
    rw [add_sub_cancel_right] at hh
    linarith
  by_cases hzR : r≤z
  · have hbound := hQ hm t ht
    change ‖Q t‖≤_ at hbound
    nlinarith
  have hzR' : z≤r := le_of_lt (lt_of_not_ge hzR)
  have hcoarse : ‖(F.dz L.I.a Z i j t).1‖≤(κ+1)*r := by
    have hbound := hQ hm t ht
    change ‖Q t‖≤_ at hbound
    change ‖(F.dz L.I.a Z i j t).1‖≤_ at H'
    nlinarith [mul_le_mul_of_nonneg_left hzR' hκ]
  let u := spd F L false Z i j
  have hu : scBf N/4≤u := by change scBf N/2≤u at hfast; linarith
  have hu₀ : 0<u := (by positivity : 0<scBf N/4).trans_le hu
  have ha1 : L.I.a∈Icc F.α F.θ := ⟨hL.start,(hL.order.trans hL.suffix).trans hL.stop⟩
  obtain ⟨s,hs,hclock⟩ := stg_bdy_time L false Z P Bs T pad Cf cf (κ+1) r r u hF
    (by positivity) hR.le hR hr ha1 hL.order le_rfl hL.order hL.suffix hL.stop hL.len
    hCf hRτ hRh hu i j (le_refl u) (by change u≤2*u; linarith) hpr t ht hcoarse
  have htclock : t-L.I.b≤((11+3*(κ+1))*r)/(scBf N/4) := by
    have hco := div_le_div_of_nonneg_left (show 0≤(11+3*(κ+1))*r by positivity) (by positivity : 0<scBf N/4) hu
    refine (show t-L.I.b≤t-s by linarith [hs.2]).trans ?_
    exact hclock.trans ((show (11*r+3*(κ+1)*r)/u=((11+3*(κ+1))*r)/u by ring).le.trans hco)
  have hQb : Q L.I.b=0 := by
    simp [Q,Qhat,dzQ,shiftQ]
  have hder (v : ℝ) (hv : v∈Icc L.I.b L.T') :
      HasDerivWithinAt Q (deriv Q v) (Icc L.I.b L.T') v := by
    have D := q_derivative_time L P Bs T pad Cf cf Λ hF hL χ Zh Z i j v hv
    simpa only [Q,D.deriv] using D.hasDerivWithinAt
  have HV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder (hV hm)
    (convex_Icc _ _) (left_mem_Icc.mpr hL.suffix) ht
  rw [hQb,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at HV
  have hqsmall := HV.trans ((mul_le_mul_of_nonneg_left htclock (mul_nonneg hC hT)).trans hshort)
  nlinarith [hqsmall,hz]

end ChaosF.Proofs
