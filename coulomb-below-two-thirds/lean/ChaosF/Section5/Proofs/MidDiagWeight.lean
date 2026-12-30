module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.MidDiagMean
public import ChaosF.Section5.Proofs.MidLinearCapScale
public import ChaosF.Section5.Proofs.CentralDiagPairApply
public import ChaosF.Section5.Proofs.VisitGramOmit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

noncomputable def midDiagWeight (Q : Piece) (E : Env) (N : ℕ) (A Cf CM t : ℝ)
    (x y : Phase) : ℝ :=
  Q.U N/Q.ell*Q.I E N A t x y*min (min (Real.sqrt (scH N/likelihoodScale N)) (2*(Q.ell+tStar N))) (coefEnvelope E N Cf CM t x y)

set_option maxHeartbeats 750000 in
/-- A bounded diagonal kernel carrying the actual full-core
repeated-source expectation and the visit-row incidence cap. -/
theorem mid_diag_weight (Bs : ℕ→ℝ) (T pad Cf cf A CM : ℝ) (hA : 1≤A) :
    ∃ C Cw : ℝ,0<C ∧ 0<Cw ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ t∈Icc 0 T,∀ Q : Piece,Q.Ok N Bs→
        let W := Q.I E N A t
        let K := midDiagWeight Q E N A Cf CM t
        Measurable (Function.uncurry W) ∧ (∀ x y,0≤W x y ∧ W x y≤Cw) ∧
        (∀ x y,W x y=W y x) ∧ (∀ x,∫ y,W x y ∂markLaw E.f t≤Cw*Q.m N/N) ∧
        Measurable (Function.uncurry K) ∧ (∀ x y,0≤K x y ∧ K x y≤Q.U N/Q.ell*min (Real.sqrt (scH N/likelihoodScale N)) (2*(Q.ell+tStar N))*W x y) ∧
        (∀ x y,K x y=K y x) ∧ (∀ x,∫ y,K x y ∂markLaw E.f t≤C*logScale N^2*scH N/(N:ℝ)^2) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,1,one_pos,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,1,one_pos,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  obtain ⟨C,hC,Nd,hd⟩ := mid_diag_mean Bs T pad Cf cf A CM hA
  obtain ⟨Cw,hCw,Nw,hw⟩ := visit_weight_parameters T pad Cf cf A hA
  obtain ⟨_,_,Nc,hc⟩ := coef_abs_moment T pad Cf cf hpad hCf
  refine ⟨C,Cw,hC,hCw,Nd+Nw+Nc,?_⟩
  intro E hE hET N hNN hN t ht Q hQ W K
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  let b := Real.sqrt (scH N/likelihoodScale N)
  have hb : 0≤b := Real.sqrt_nonneg _
  have hts : 0≤tStar N := (coef_large_scales N hN).1.le
  let B := min b (2*(Q.ell+tStar N))
  have hB : 0≤B := le_min hb (by positivity)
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
  have hKm : Measurable (Function.uncurry K) := (measurable_const.mul hWm').mul (measurable_const.min hUm)
  have hKb (x y : Phase) : 0≤K x y ∧ K x y≤Q.U N/Q.ell*B*W x y := by
    change 0≤Q.U N/Q.ell*W x y*min B (U x y) ∧ _
    refine ⟨mul_nonneg (mul_nonneg (div_nonneg hU.le hell.le) (hWb _ _).1) (le_min hB (hUn _ _)),?_⟩
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (div_nonneg hU.le hell.le) (hWb _ _).1)).trans_eq (by ring)
  have hKs (x y : Phase) : K x y=K y x := by
    change Q.U N/Q.ell*W x y*min B (U x y)=Q.U N/Q.ell*W y x*min B (U y x)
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
  have hmean := hd E hE hET N (by omega) hN t ht Q hQ x
  have hmean' : Q.U N/Q.ell*(∫ y,W x y*U x y ∂μ)≤C*logScale N^2*scH N/(N:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hmean]
  calc
    _ ≤ ∫ y,(Q.U N/Q.ell)*(W x y*U x y) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun y=>(hKb x y).1) (hi.const_mul _)
        (ae_of_all _ fun y=>by
          change Q.U N/Q.ell*W x y*min B (U x y)≤_
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (div_nonneg hU.le hell.le) (hWb _ _).1)).trans_eq (by ring))
    _ = _ := integral_const_mul _ _
    _ ≤ _ := hmean'


end ChaosF.Proofs
