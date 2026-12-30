module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralDiagTime
public import ChaosF.Section5.Proofs.MidDiagLag
public import ChaosF.Section5.Proofs.CentralDiagMeanArith
public import ChaosF.Section5.Proofs.CoefEnvelopeEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5

set_option maxHeartbeats 750000 in
/-- The repeated-source expectation (central:diag), uniformly
conditional on an arbitrary issuing mark and using the absolute
full-core received envelope. -/
theorem mid_diag_mean (Bs : ℕ→ℝ) (T pad Cf cf A CM : ℝ) (hA : 1≤A) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ t∈Icc 0 T,∀ Q : Piece,Q.Ok N Bs→∀ z : Phase,
        (N:ℝ)^2*(Q.U N/Q.ell)*(∫ w,Q.I E N A t z w*coefEnvelope E N Cf CM t z w ∂markLaw E.f t)≤
          C*logScale N^2*scH N := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  obtain ⟨B,u₀,hB,hu₀,hH⟩ := dns_two_time_mass T pad Cf cf
  obtain ⟨Ns,hNs⟩ := visit_tau_small (min (min (pad/2) (u₀/2)) (1/2)) (lt_min (lt_min (by positivity) (by positivity)) (by norm_num))
  obtain ⟨Cw,hCw,Nw,hw⟩ := visit_weight_parameters T pad Cf cf A hA
  let Cb := coarseMassK Cf cf
  have hCb : 0≤Cb := coarseMassK_nonneg Cf cf hCf.le
  let C₀ := 2*(1+48*Cb)+2*Cf+4*A^3*(Cb+1152*B)+4*Cf*Cb*A^3
  have hC₀ : 0<C₀ := by dsimp [C₀]; positivity
  let c := max 1 CM
  have hc : 0<c := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨c*C₀,by positivity,Ns+Nw,?_⟩
  intro E hE hET N hNN hN t ht Q hQ z
  let h := scH N
  let τ := scTau N
  let r := Q.r
  let v₀ := Q.v₀
  let v := Q.v
  let ell := Q.ell
  let L := logScale N
  let q := charge N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hτ1 : τ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hhτ : h≤τ := by unfold h τ scH scTau powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hsmall := hNs N (by omega)
  have hτpad : τ≤pad/2 := (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hhpad : h<pad := by linarith
  have hhu : h+τ≤u₀ := by linarith [(hsmall.trans (min_le_left _ _)).trans (min_le_right _ _)]
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hε1 : E.ε N≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [hE.beta.1])
  have hq : 0<q := by unfold q charge; positivity
  have hL : 1≤L := mid_logScale_one_le N hN
  have hr : 0<r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hv₀,hvv,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<ell := lt_min one_pos (div_pos hr hv)
  let v' := max r v
  let τ' := max τ r
  have hv' : 0<v' := hv.trans_le (le_max_right _ _)
  have hτ' : 0<τ' := hτ.trans_le (le_max_left _ _)
  have hr1 : r≤1 := hQ.high.trans (by linarith [hsmall.trans (min_le_right _ _)])
  have hτ'1 : τ'≤1 := max_le hτ1 hr1
  have hv'τ' : v'≤τ' := max_le (le_max_right _ _) (hvτ.trans (le_max_left _ _))
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
  have hpast : t-h∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
  have hfuture : t+τ∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
  have H2 (s u : ℝ) (w : Phase) (y x : ℝ) (hs : s∈paddedWindow E.T pad) (hu : u∈paddedWindow E.T pad)
      (hsu : 0<u-s) (hsu' : u-s≤u₀) (hy : 0<y) (hx : 0<x) :
      CoulombCutoff.initialMeasure (E.f s) {w' | ‖w.1-w'.1‖≤y ∧ ‖(E.φ u s w).1-(E.φ u s w').1‖≤x}≤
        ENNReal.ofReal (B*min (min (y^3) (x^3)) (y^3*x^3/(u-s)^3)) := by
    exact hH E.f (hET ▸ hE.data) E.φ (hET ▸ hE.flow)
      (fun s hs u hu=>im_map (hET ▸ hE.data) (hET ▸ hE.flow) hu hs)
      s (hET ▸ hs) u (hET ▸ hu) hsu hsu' w y x hy hx
  obtain ⟨K,hK,_,hKL⟩ := ie_K_exists hε hε1
  have hlogε : 1+|Real.log (E.ε N)|≤2*L := by
    unfold Env.ε coreRadius
    rw [Real.log_rpow hn,abs_mul,abs_neg,abs_of_nonneg (by linarith [hE.beta.1]),abs_of_nonneg (Real.log_nonneg hn1)]
    have hlogN : Real.log N≤L := by unfold L logScale RepulsiveChaos.logScale; exact Real.log_le_log hn (by linarith)
    have hβ : E.β≤1 := by linarith [hE.beta.2]
    nlinarith [mul_le_mul_of_nonneg_right hβ (Real.log_nonneg hn1)]
  have hKL' : (K:ℝ)≤12*L := by linarith
  let μ := markLaw E.f t
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let P := fun w : Phase=>∫ s in (0:ℝ)..h,‖E.K N ((E.φ (t-s) t z).1-(E.φ (t-s) t w).1)‖
  let V := fun w : Phase=>∫ u in v₀..v,if im_R E.φ t z w (t+u)≤A*r then (1:ℝ) else 0
  let J := ∫ s in (0:ℝ)..h,∫ u in v₀..v,((r+s+u)^2)⁻¹
  obtain ⟨hP,hV,hPV,hPm,hVm,hPb,hVb,hVi⟩ :=
    central_diag_time hE hε hK hB.le H2 htW hpast hfuture hh hv₀ hvv hvτ hhu hr hA z
  have hJ : 0≤J := intervalIntegral.integral_nonneg hh.le (fun s _=>intervalIntegral.integral_nonneg hvv (fun u _=>by positivity))
  have hJb : J≤6*L*h/v' := mid_diag_lag hN hQ
  have hPi := visit_integrable_bounded μ P hPm _ hPb
  have hVi' := visit_integrable_bounded μ V hVm _ hVb
  have hPV' := visit_integrable_bounded μ (fun w=>P w*V w) (hPm.mul hVm) _
    (fun w=>⟨mul_nonneg (hPb w).1 (hVb w).1,mul_le_mul (hPb w).2 (hVb w).2 (hVb w).1 (by positivity)⟩)
  have heA (w : Phase) : coefEnvelope E N Cf CM t z w=c*q*(P w+2*Cf*h) := by
    have he : (∫ s in (t-h)..t,‖E.K N ((E.φ s t z).1-(E.φ s t w).1)‖)=P w := by
      unfold P
      symm
      rw [intervalIntegral.integral_comp_sub_left (fun s=>‖E.K N ((E.φ s t z).1-(E.φ s t w).1)‖) t]
      simp
    unfold coefEnvelope coefAbsImpulse
    change c*(q*(∫ s in (t-h)..t,‖E.K N ((E.φ s t z).1-(E.φ s t w).1)‖)+2*Cf*q*h)=_
    rw [he]
    ring
  obtain ⟨_,hWdata⟩ := hw E hE hET N (by omega) hN t ht r v₀ v hr hQ.high hv₀ hvv hv hvτ
  have hm : Q.m N/N=τ*r^2 := by unfold Piece.m τ r; field_simp
  have hWn (w : Phase) : 0≤Q.I E N A t z w := by simpa only [Piece.I,Piece.ell,hm] using ((hWdata z).1 w).1
  have hW (w : Phase) : Q.I E N A t z w≤τ*r^2+2/r*V w := by
    unfold Piece.I
    rw [hm]
    have hi : (∫ u in Q.v₀..Q.v,if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t w).1‖≤A*Q.r then
      Q.ell+min 1 (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t w).2‖) else 0)≤2*V w := by
      unfold V
      rw [intervalIntegral.integral_of_le hvv,intervalIntegral.integral_of_le hvv,←integral_const_mul]
      apply integral_mono_of_nonneg
      · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun u _=>by
          change 0≤(if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t w).1‖≤A*Q.r then
            Q.ell+min 1 (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t w).2‖) else 0)
          split; exact add_nonneg hell.le (le_min zero_le_one (by positivity)); exact le_rfl)
      · exact (hVi w).const_mul _
      · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun u _=>by
          change (if im_R E.φ t z w (t+u)≤A*r then Q.ell+min 1 (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t w).2‖) else 0)≤2*(if im_R E.φ t z w (t+u)≤A*r then (1:ℝ) else 0)
          split <;> simp only [mul_one,mul_zero]
          · linarith [show Q.ell≤1 from min_le_left _ _,min_le_left (1:ℝ) (Q.r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t w).2‖)]
          · exact le_rfl)
    exact add_le_add_right (by have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hr.le); convert hh using 1 <;> ring) _
  have hInt : (∫ w,Q.I E N A t z w*coefEnvelope E N Cf CM t z w ∂μ)≤c*q*(τ*r^2*((∫ w,P w ∂μ)+2*Cf*h)+
      2/r*((∫ w,P w*V w ∂μ)+2*Cf*h*(∫ w,V w ∂μ))) := by
    have he (w : Phase) : c*q*((τ*r^2+2/r*V w)*(P w+2*Cf*h))=
      c*q*(τ*r^2*(P w+2*Cf*h)+2/r*(P w*V w+2*Cf*h*V w)) := by ring
    calc
      _ ≤ ∫ w,c*q*(τ*r^2*(P w+2*Cf*h)+2/r*(P w*V w+2*Cf*h*V w)) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun w=>by rw [heA]; exact mul_nonneg (hWn w) (by positivity [(hPb w).1]))
          ((((hPi.add (integrable_const _)).const_mul _).add ((hPV'.add (hVi'.const_mul _)).const_mul _)).const_mul _)
          (ae_of_all _ fun w=>by change _≤c*q*(τ*r^2*(P w+2*Cf*h)+2/r*(P w*V w+2*Cf*h*V w)); rw [heA,←he]; exact (mul_le_mul_of_nonneg_right (hW w) (show 0≤c*q*(P w+2*Cf*h) by positivity [(hPb w).1])).trans_eq (by ring))
      _ = _ := by
        have he₁ : (∫ w,P w+2*Cf*h ∂μ)=(∫ w,P w ∂μ)+∫ _w,2*Cf*h ∂μ :=
          integral_add hPi (integrable_const _)
        have he₂ : (∫ w,P w*V w+2*Cf*h*V w ∂μ)=(∫ w,P w*V w ∂μ)+∫ w,2*Cf*h*V w ∂μ :=
          integral_add hPV' (hVi'.const_mul _)
        have he₃ : (∫ w,τ*r^2*(P w+2*Cf*h)+2/r*(P w*V w+2*Cf*h*V w) ∂μ)=
            (∫ w,τ*r^2*(P w+2*Cf*h) ∂μ)+∫ w,2/r*(P w*V w+2*Cf*h*V w) ∂μ :=
          integral_add ((hPi.add (integrable_const _)).const_mul _) ((hPV'.add (hVi'.const_mul _)).const_mul _)
        rw [integral_const_mul,he₃,integral_const_mul,integral_const_mul,he₁,he₂,integral_const_mul,integral_const]
        rw [show (∫ w,2*Cf*h*V w ∂μ)=2*Cf*h*∫ w,V w ∂μ from integral_const_mul _ _]
        simp
  have hbound := central_diag_mean_arith Cb B Cf A K L h τ' r v' (v-v₀) J
    (∫ w,P w ∂μ) (∫ w,V w ∂μ) (∫ w,P w*V w ∂μ) hCb hB.le hCf.le hA (Nat.cast_nonneg K) hKL' hL
    hh hr hv' hτ'.le hτ'1 hv'τ' (sub_nonneg.mpr hvv) (by have h := le_max_right r v; linarith) hJ hJb hP hV hPV
  have hP0 : 0≤∫ w,P w ∂μ := integral_nonneg fun w=>(hPb w).1
  have hmono : τ*r^2*((∫ w,P w ∂μ)+2*Cf*h)≤τ'*r^2*((∫ w,P w ∂μ)+2*Cf*h) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)) (by positivity)
  have hInt' := hInt.trans (mul_le_mul_of_nonneg_left ((add_le_add hmono le_rfl).trans hbound) (by positivity : 0≤c*q))
  have hU : Q.U N/Q.ell=q*v'/Q.ar N^2 := by
    unfold Piece.U Piece.ell v'
    by_cases hrv : r≤v
    · rw [max_eq_right hrv,min_eq_right ((div_le_one hv).mpr hrv)]
      change q*r/Q.ar N^2/(r/v)=_
      field_simp
    · rw [max_eq_left (le_of_not_ge hrv),min_eq_left ((one_le_div hv).mpr (le_of_not_ge hrv)),div_one]
  rw [hU]
  refine (mul_le_mul_of_nonneg_left hInt' (show 0≤(N:ℝ)^2*(q*v'/Q.ar N^2) by positivity)).trans ?_
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hr2 : r^2/Q.ar N^2≤1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hr.le (le_max_left _ _) 2)
  have he : (N:ℝ)^2*(q*v'/Q.ar N^2)*(c*q*(C₀*L^2*r^2*h/v'))=c*C₀*L^2*h*(r^2/Q.ar N^2) := by
    unfold q charge
    field_simp [hv'.ne']
  rw [he]
  exact mul_le_of_le_one_right (by positivity) hr2

end ChaosF.Proofs
