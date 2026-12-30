module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralDiagMean
public import ChaosF.Section5.Proofs.CentralDiagPairApply
public import ChaosF.Section5.Proofs.VisitGramOmit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

noncomputable def centralDiagWeight (Q : Piece) (E : Env) (N : ℕ) (A Cf CM t : ℝ)
    (x y : Phase) : ℝ :=
  Q.U N*Q.I E N A t x y*min 1 (coefEnvelope E N Cf CM t x y/Q.ell)

set_option maxHeartbeats 750000 in
/-- A bounded diagonal kernel carrying the actual full-core
repeated-source expectation and the visit-row incidence cap. -/
theorem central_diag_weight (Bs : ℕ→ℝ) (T pad Cf cf A CM : ℝ) (hA : 1≤A) :
    ∃ C Cw : ℝ,0<C ∧ 0<Cw ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ t∈Icc 0 T,∀ Q : Piece,Q.Ok N Bs→Q.Central N→
        let W := Q.I E N A t
        let K := centralDiagWeight Q E N A Cf CM t
        Measurable (Function.uncurry W) ∧ (∀ x y,0≤W x y ∧ W x y≤Cw) ∧
        (∀ x y,W x y=W y x) ∧ (∀ x,∫ y,W x y ∂markLaw E.f t≤Cw*Q.m N/N) ∧
        Measurable (Function.uncurry K) ∧ (∀ x y,0≤K x y ∧ K x y≤Q.U N*W x y) ∧
        (∀ x y,K x y=K y x) ∧ (∀ x,∫ y,K x y ∂markLaw E.f t≤C*logScale N^2*scH N/(N:ℝ)^2) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,1,one_pos,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,1,one_pos,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  obtain ⟨C,hC,Nd,hd⟩ := central_diag_mean Bs T pad Cf cf A CM hA
  obtain ⟨Cw,hCw,Nw,hw⟩ := visit_weight_parameters T pad Cf cf A hA
  obtain ⟨_,_,Nc,hc⟩ := coef_abs_moment T pad Cf cf hpad hCf
  refine ⟨C,Cw,hC,hCw,Nd+Nw+Nc,?_⟩
  intro E hE hET N hNN hN t ht Q hQ hcentral W K
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hell,_,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hcentral) hcentral
  obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hQm : Q.m N/N=scTau N*Q.r^2 := by unfold Piece.m; field_simp
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hU : 0<Q.U N := by unfold Piece.U charge; positivity
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
  let μ := markLaw E.f t
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  obtain ⟨hWm,hWdata⟩ := hw E hE hET N (by omega) hN t ht Q.r Q.v₀ Q.v hr hQ.high hv₀ hv₀v hv hvτ
  have hWm' : Measurable (Function.uncurry W) := by
    change Measurable (Function.uncurry (fun x y=>Q.I E N A t x y))
    simpa only [Piece.I,Piece.ell,hQm] using hWm
  have hWb (x y : Phase) : 0≤W x y ∧ W x y≤Cw := by
    simpa only [W,Piece.I,Piece.ell,hQm] using (hWdata x).1 y
  have hWr (x : Phase) : ∫ y,W x y ∂μ≤Cw*Q.m N/N := by
    rw [mul_div_assoc,hQm]
    simpa only [μ,W,Piece.I,Piece.ell,hQm] using (hWdata x).2
  have hWs (x y : Phase) : W x y=W y x := by
    unfold W Piece.I
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [norm_sub_rev ((E.φ (t+u) t x).1),norm_sub_rev ((E.φ (t+u) t x).2)]
  obtain ⟨hpad',hum,hub,_⟩ := hc E hE hET N (by omega) hN t ht
  let U := coefEnvelope E N Cf CM t
  have hUm : Measurable (Function.uncurry U) := measurable_const.mul hum
  have hUn (x y : Phase) : 0≤U x y := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (hub x y).1
  have hUs (x y : Phase) : U x y=U y x := by unfold U coefEnvelope; rw [(hub x y).2]
  have hKm : Measurable (Function.uncurry K) := (measurable_const.mul hWm').mul (measurable_const.min (hUm.div_const _))
  have hKb (x y : Phase) : 0≤K x y ∧ K x y≤Q.U N*W x y :=
    ⟨mul_nonneg (mul_nonneg hU.le (hWb _ _).1) (le_min zero_le_one (div_nonneg (hUn _ _) hell.le)),
      mul_le_of_le_one_right (mul_nonneg hU.le (hWb _ _).1) (min_le_left _ _)⟩
  have hKs (x y : Phase) : K x y=K y x := by
    change Q.U N*W x y*min 1 (U x y/Q.ell)=Q.U N*W y x*min 1 (U y x/Q.ell)
    rw [hWs x y,hUs x y]
  refine ⟨hWm',hWb,hWs,hWr,hKm,hKb,hKs,?_⟩
  intro x
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have haW : t-scH N∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET],by linarith [ht.2,hET]⟩
  let R := max 1 CM*(charge N*(2/(E.ε N)^2*scH N)+2*Cf*charge N*scH N)
  have hUb (y : Phase) : U x y≤R := mul_le_mul_of_nonneg_left (coef_abs_bound hE hε hh htW haW x y).2 (zero_le_one.trans (le_max_left _ _))
  have hWmx : Measurable (W x) := Measurable.comp (f:=fun y : Phase=>(x,y)) hWm' (measurable_const.prodMk measurable_id)
  have hUmx : Measurable (U x) := Measurable.comp (f:=fun y : Phase=>(x,y)) hUm (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun y=>W x y*U x y) μ := visit_integrable_bounded μ _ (hWmx.mul hUmx) (Cw*R)
    (fun y=>⟨mul_nonneg (hWb _ _).1 (hUn _ _),mul_le_mul (hWb _ _).2 (hUb _) (hUn _ _) hCw.le⟩)
  have hmean := hd E hE hET N (by omega) hN t ht Q hQ hcentral x
  have hmean' : Q.U N/Q.ell*(∫ y,W x y*U x y ∂μ)≤C*logScale N^2*scH N/(N:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hmean]
  calc
    _ ≤ ∫ y,(Q.U N/Q.ell)*(W x y*U x y) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun y=>(hKb x y).1) (hi.const_mul _)
        (ae_of_all _ fun y=>by
          change Q.U N*W x y*min 1 (U x y/Q.ell)≤_
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hU.le (hWb _ _).1)).trans_eq (by ring))
    _ = _ := integral_const_mul _ _
    _ ≤ _ := hmean'

set_option maxHeartbeats 750000 in
/-- The diagonal test is on the bounded capped kernel (not the
uncapped absolute impulse). The event can be used for every sublist
of the resulting retained receiver list. -/
theorem central_diag_event (Bs : ℕ→ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0<a) (hA : 1≤A) :
    ∃ C : ℝ,0<C ∧ ∃ m : ℕ,∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ t∈Icc 0 T,
      ∀ Q : Piece,Q.Ok N Bs→Q.Central N→
        ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧
          ∀ w∈G,∃ D : Finset (Fin N),(D.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
            (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,centralDiagWeight Q E N A Cf CM t (w i) (w j))≤
              (N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  obtain ⟨Cd,Cw,hCd,hCw,Nw,hw⟩ := central_diag_weight Bs T pad Cf cf A CM hA
  obtain ⟨Co,hCo,k,No,ho⟩ := visit_gram_omit (α:=Phase) (a+1) Cw (by positivity) hCw
  let d := eta/200
  have hd : 0<d := by norm_num [d,eta]
  let C := 2*Real.exp 1*Cd+16*(a+2)*Co
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨Na,hNa⟩ := Filter.eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C d 1 (k+2) hd one_pos)
  refine ⟨Co,hCo,k,d,hd,Nw+No+Na,?_⟩
  intro E hE hET N hNN hN t ht Q hQ hcentral
  let p := likelihoodScale N
  let L := logScale N
  let h := scH N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤p := Real.one_le_rpow hn1 (by norm_num [eta])
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hL : 1≤L := mid_logScale_one_le N hN
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hm : 0<Q.m N := by unfold Piece.m; positivity
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hU : 0<Q.U N := by unfold Piece.U charge; positivity
  have hq : 0<charge N := by unfold charge; positivity
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET,hE.data.pad_pos],by linarith [ht.2,hET,hE.data.pad_pos]⟩
  let μ := markLaw E.f t
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let W := Q.I E N A t
  let K := centralDiagWeight Q E N A Cf CM t
  obtain ⟨hWm,hWb,hWs,hWr,hKm,hKb,hKs,hKr⟩ := hw E hE hET N (by omega) hN t ht Q hQ hcentral
  obtain ⟨Go,hGom,hGop,hGo⟩ := ho N (by omega) hN μ W (Q.m N) hm hWm hWs hWb hWr
  let n := ⌈(a+1)*p⌉₊
  have hn1' : 1≤n := by
    have hh : (1:ℝ)≤n := (show (1:ℝ)≤(a+1)*p by nlinarith [mul_nonneg ha.le (zero_le_one.trans hp)]).trans (Nat.le_ceil _)
    exact_mod_cast hh
  have hnB : (n:ℝ)≤(a+2)*p := by
    have hh := Nat.ceil_lt_add_one (show 0≤(a+1)*p by positivity)
    nlinarith only [hh,hp]
  have hnA : (a+1)*p≤(n:ℝ) := Nat.le_ceil _
  let M := Cd*L^2*h/(N:ℝ)^2
  obtain ⟨Gt,hGtm,hGtp,hGt⟩ := coef_pair_budget μ K (Q.U N*Cw) M (by positivity) (by positivity)
    hKm (fun x y=>⟨(hKb x y).1,(hKb x y).2.trans (mul_le_mul_of_nonneg_left (hWb x y).2 hU.le)⟩)
    hKr N n hn1'
  have hGtp' : productLaw E.f t N Gtᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*p)) :=
    hGtp.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hnA])))
  refine ⟨Go∩Gt,⟨hGom.inter hGtm,?_⟩,?_⟩
  · rw [compl_inter]
    change (Measure.pi (fun _ : Fin N=>μ)) (Goᶜ∪Gtᶜ)≤_
    simpa only [one_mul] using (measure_union_le Goᶜ Gtᶜ).trans ((add_le_add hGop hGtp').trans (confidence_two le_rfl hp))
  · intro w hw
    obtain ⟨D,hD,hrow,_⟩ := hGo w hw.1
    refine ⟨D,hD,?_⟩
    let J := Q.U N*(Co*L^k*(1+Q.m N))
    have hrow' (i : Fin N) : ∑ j∈Dᶜ.erase i,Q.U N*W (w i) (w j)≤J := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow i) hU.le
    have htest := central_diag_pair_apply w (fun x y=>Q.U N*W x y) K hKb hKs Dᶜ
      (show 0≤J by dsimp [J]; positivity) hrow' ((N:ℝ)^2*M) n (hGt w hw.2)
    have hscale := (central_edge_scales hN hQ hcentral).1
    have hJ : J≤2*Co*L^k*h*(N:ℝ)^(-(eta/100)) := by
      have ht := mul_le_mul_of_nonneg_left hscale (show 0≤Co*L^k by positivity)
      dsimp [J]
      nlinarith only [ht]
    have hM : (N:ℝ)^2*M=Cd*L^2*h := by dsimp [M]; field_simp
    rw [hM] at htest
    have hneg : (N:ℝ)^(-(eta/100))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
    have hpf : 1≤p*(N:ℝ)^(-(eta/100)) := by
      unfold p likelihoodScale
      rw [←Real.rpow_add hn]
      exact Real.one_le_rpow hn1 (by norm_num [eta])
    have hterm₁ : 2*Real.exp 1*(Cd*L^2*h)≤2*Real.exp 1*Cd*L^(k+2)*(p*h)*(N:ℝ)^(-(eta/100)) := by
      calc
        _ ≤ 2*Real.exp 1*Cd*L^(k+2)*h := by
          have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega : 2≤k+2)) (show 0≤2*Real.exp 1*Cd by positivity)) hh.le
          nlinarith only [hh]
        _ ≤ _ := by have hh := le_mul_of_one_le_right (show 0≤2*Real.exp 1*Cd*L^(k+2)*h by positivity) hpf; nlinarith only [hh]
    have hterm₂ : 8*(n:ℝ)*J≤16*(a+2)*Co*L^(k+2)*(p*h)*(N:ℝ)^(-(eta/100)) := by
      calc
        _ ≤ 8*((a+2)*p)*(2*Co*L^k*h*(N:ℝ)^(-(eta/100))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnB (by norm_num)) hJ (by dsimp [J]; positivity) (by positivity)
        _ ≤ _ := by
          have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega : k≤k+2))
            (show 0≤16*(a+2)*Co*(p*h)*(N:ℝ)^(-(eta/100)) by positivity)
          nlinarith only [ht]
    have habs := hNa N (by omega)
    have hpower : (N:ℝ)^(-d)*(N:ℝ)^(-d)=(N:ℝ)^(-(eta/100)) := by
      rw [←Real.rpow_add hn]
      congr 1
      dsimp [d]
      ring
    have hA' : C*L^(k+2)*(N:ℝ)^(-d)≤1 := by exact habs
    refine htest.trans ((add_le_add hterm₁ hterm₂).trans ?_)
    calc
      _ = (C*L^(k+2)*(N:ℝ)^(-d))*((N:ℝ)^(-d)*(p*h)) := by rw [←hpower]; dsimp [C]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hA'

end ChaosF.Proofs
