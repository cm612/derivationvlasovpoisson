module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.BallVisitIncidence
public import ChaosF.Section5.Proofs.VisitGramOmit
public import ChaosF.Section5.Proofs.VisitWeightMain
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- First two prescribed-ball conclusions (occupancy and actual weighted
future visits), with a single deletion list uniform over all
families in the frozen spatial grid. -/
theorem ball_visit_first_two (Bs : ℕ→ℝ) (T pad Cf cf a A C' : ℝ) (m' : ℕ)
    (ha : 0<a) (hA : 1≤A) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ Q : Piece,Q.Ok N Bs→∀ t∈Icc 0 T,∀ y : ℝ,0<y→
        ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧
        ∀ w∈G, let Λ := C*logScale N^m
          ∃ D : Finset (Fin N),(D.card:ℝ)≤Λ*likelihoodScale N ∧
            ∀ Cs : Finset Pos,(Cs:Set Pos)⊆posGrid N→(Cs.card:ℝ)≤C'*logScale N^m'*likelihoodScale N→
              ((Finset.univ.filter (fun i=>InBalls y Cs (w i).1)).card:ℝ)≤Λ*(likelihoodScale N+N*(Cs.card*y^3)) ∧
              (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,if InBalls y Cs (w i).1 then Q.I E N A t (w i) (w j) else 0)≤
                Λ*(likelihoodScale N*(1+Q.m N)+N*(Cs.card*y^3)*Q.m N) := by
  let a' := a+2
  have ha' : 0<a' := by dsimp [a']; positivity
  obtain ⟨Cw,hCw,Nw,hw⟩ := visit_weight_parameters T pad Cf cf A hA
  obtain ⟨Co,hCo,k,No,ho⟩ := visit_gram_omit (α:=Phase) a' Cw ha' hCw
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  let Cb := coarseMassK Cf cf
  have hCb : 0≤Cb := coarseMassK_nonneg Cf cf hCf.le
  let Cn := a'+100*(max C' 0+2)+1
  have hCn : 0<Cn := by dsimp [Cn]; have hc : 0≤max C' 0 := le_max_right _ _; positivity
  let C := 1+Co+2*Real.exp 1*Cb+2*Cn+2*Real.exp 1*Cb*Cw+8*Cn*Co
  have hC : 0<C := by dsimp [C]; positivity
  have hCC : Co≤C := by
    dsimp [C]
    linarith only [show 0≤2*Real.exp 1*Cb by positivity,show 0≤2*Cn by positivity,show 0≤2*Real.exp 1*Cb*Cw by positivity,show 0≤8*Cn*Co by positivity]
  refine ⟨C,hC,k+m'+1,max Nw No,?_⟩
  intro E hE hET N hNN hN Q hQ t ht y hy
  let p := likelihoodScale N
  let L := logScale N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hL : 1≤L := by
    unfold L logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  let K := ⌈max C' 0*L^m'*p⌉₊
  let n := ballVisitConfidence N K a'
  have hnB : (n:ℝ)≤Cn*L^(m'+1)*p :=
    ball_visit_confidence_bound N hN ha' (le_max_right _ _) m'
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hm : 0<Q.m N := by unfold Piece.m; positivity
  have hM : Q.m N/N=scTau N*Q.r^2 := by unfold Piece.m; field_simp
  have htW : t∈paddedWindow E.T pad := dns_stop_padded hE.data.toDensData (hET.symm ▸ ht)
  let μ := markLaw E.f t
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let W := Q.I E N A t
  obtain ⟨hWm,hWdata⟩ := hw E hE hET N (by omega) hN t ht Q.r Q.v₀ Q.v hr hQ.high hv₀ hv₀v hv hvτ
  have hWm' : Measurable (Function.uncurry W) := by
    change Measurable (Function.uncurry (fun x y=>Q.I E N A t x y))
    simpa only [Piece.I,Piece.ell,hM] using hWm
  have hWb (x y : Phase) : 0≤W x y ∧ W x y≤Cw := by
    simpa only [W,Piece.I,Piece.ell,hM] using (hWdata x).1 y
  have hWr (x : Phase) : ∫ y,W x y ∂μ≤Cw*Q.m N/N := by
    rw [mul_div_assoc,hM]
    simpa only [μ,W,Piece.I,Piece.ell,hM] using (hWdata x).2
  have hWs (x y : Phase) : W x y=W y x := by
    unfold W Piece.I
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [norm_sub_rev ((E.φ (t+u) t x).1),norm_sub_rev ((E.φ (t+u) t x).2)]
  obtain ⟨Go,hGom,hGop,hGo⟩ := ball_visit_occupancy μ (K:=K) hN ha' (ballVisitSet y) (ball_visit_set_meas y)
  obtain ⟨Gp,hGpm,hGpp,hGp⟩ := ball_visit_pair_test μ (K:=K) hN ha' (ballVisitSet y) (ball_visit_set_meas y)
    W Cw (Cw*Q.m N/N) hCw.le (by positivity) hWm' hWb hWr
  obtain ⟨Gr,hGrm,hGrp,hGr⟩ := ho N (by omega) hN μ W (Q.m N) hm hWm' hWs hWb hWr
  let G := (Go∩Gp)∩Gr
  have hGm : MeasurableSet G := (hGom.inter hGpm).inter hGrm
  have h1 : productLaw E.f t N (Go∩Gp)ᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
    rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hGop hGpp).trans
      (confidence_two (by dsimp [a']; linarith) hp))
  have h2 : productLaw E.f t N Grᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*p)) := hGrp.trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by dsimp [a']; nlinarith [zero_le_one.trans hp])))
  have hprob : productLaw E.f t N Gᶜ≤ENNReal.ofReal (Real.exp (-a*p)) := by
    rw [show Gᶜ=(Go∩Gp)ᶜ∪Grᶜ by simp [G,compl_inter]]
    exact (measure_union_le _ _).trans ((add_le_add h1 h2).trans (confidence_two le_rfl hp))
  refine ⟨G,⟨hGm,by simpa only [one_mul] using hprob⟩,?_⟩
  intro w hGw Λ
  obtain ⟨D,hD,hrow,_⟩ := hGr w hGw.2
  have hLpow : 1≤L^(k+m'+1) := one_le_pow₀ hL
  have hLk : L^k≤L^(k+m'+1) := pow_le_pow_right₀ hL (by omega)
  have hLm : L^(m'+1)≤L^(k+m'+1) := pow_le_pow_right₀ hL (by omega)
  have hΛCo : Co*L^k≤Λ := by
    change _≤C*L^(k+m'+1)
    exact (mul_le_mul_of_nonneg_left hLk hCo.le).trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  refine ⟨D,hD.trans (mul_le_mul_of_nonneg_right hΛCo (zero_le_one.trans hp)),?_⟩
  intro Cs hCs hcard
  have hK : Cs.card≤K := by
    have hh := hcard.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C' 0) (by positivity : 0≤L^m')) (zero_le_one.trans hp))
    exact_mod_cast hh.trans (Nat.le_ceil _)
  have hmem := ball_visit_catalogue_mem N K hN Cs hCs hK
  let V := (Cs.card:ℝ)*y^3
  have hV : 0≤V := by dsimp [V]; positivity
  have hMass : μ.real (ballVisitSet y Cs)≤Cb*V := ball_visit_set_mass hE.data htW hy Cs
  have hmass0 : 0≤μ.real (ballVisitSet y Cs) := measureReal_nonneg
  have hocc := hGo w hGw.1.1 Cs hmem
  have hpair := ball_visit_pair_apply w (ballVisitSet y Cs) W (fun x y=>(hWb x y).1) hWs Dᶜ
    (show 0≤Co*L^k*(1+Q.m N) by positivity) hrow n _ (hGp w hGw.1.2 Cs hmem)
  have hocc' : ((Finset.univ.filter (fun i=>InBalls y Cs (w i).1)).card:ℝ)≤
      2*Real.exp 1*(N:ℝ)*(Cb*V)+2*(Cn*L^(m'+1)*p) :=
    hocc.trans (add_le_add (mul_le_mul_of_nonneg_left hMass (by positivity))
      (mul_le_mul_of_nonneg_left hnB (by norm_num)))
  have hpair' : (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,if InBalls y Cs (w i).1 then W (w i) (w j) else 0)≤
      2*Real.exp 1*Cb*Cw*(N:ℝ)*V*Q.m N+(8*Cn*Co)*L^(k+m'+1)*p*(1+Q.m N) := by
    refine hpair.trans ?_
    have hμ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (show 0≤(N:ℝ)^2 by positivity))
      (show 0≤Cw*Q.m N/N by positivity)
    have hJ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnB (show 0≤Co*L^k*(1+Q.m N) by positivity)) (show (0:ℝ)≤8 by norm_num)
    have heq : (N:ℝ)^2*(Cb*V)*(Cw*Q.m N/N)=Cb*Cw*N*V*Q.m N := by field_simp
    rw [heq] at hμ
    have heq' : 8*(Cn*L^(m'+1)*p*(Co*L^k*(1+Q.m N)))=
        (8*Cn*Co)*L^(k+m'+1)*p*(1+Q.m N) := by
      rw [show k+m'+1=m'+1+k by omega,pow_add]; ring
    rw [heq'] at hJ
    linarith only [mul_le_mul_of_nonneg_left hμ (show 0≤2*Real.exp 1 by positivity),hJ]
  have hb1 : 2*Real.exp 1*Cb≤C := by dsimp [C]; linarith only [hCo.le,show 0≤2*Real.exp 1*Cb by positivity,show 0≤2*Cn by positivity,show 0≤2*Real.exp 1*Cb*Cw by positivity,show 0≤8*Cn*Co by positivity]
  have hb2 : 2*Cn≤C := by dsimp [C]; linarith only [hCo.le,show 0≤2*Real.exp 1*Cb by positivity,show 0≤2*Cn by positivity,show 0≤2*Real.exp 1*Cb*Cw by positivity,show 0≤8*Cn*Co by positivity]
  have hb3 : 2*Real.exp 1*Cb*Cw≤C := by dsimp [C]; linarith only [hCo.le,show 0≤2*Real.exp 1*Cb by positivity,show 0≤2*Cn by positivity,show 0≤2*Real.exp 1*Cb*Cw by positivity,show 0≤8*Cn*Co by positivity]
  have hb4 : 8*Cn*Co≤C := by dsimp [C]; linarith only [hCo.le,show 0≤2*Real.exp 1*Cb by positivity,show 0≤2*Cn by positivity,show 0≤2*Real.exp 1*Cb*Cw by positivity,show 0≤8*Cn*Co by positivity]
  have hΛ1 : 2*Real.exp 1*Cb≤Λ := hb1.trans (le_mul_of_one_le_right hC.le hLpow)
  have hΛ2 : (2*Cn)*L^(m'+1)≤Λ := (mul_le_mul_of_nonneg_left hLm (by positivity)).trans
    (mul_le_mul_of_nonneg_right hb2 (by positivity))
  have hΛ3 : 2*Real.exp 1*Cb*Cw≤Λ := hb3.trans (le_mul_of_one_le_right hC.le hLpow)
  have hΛ4 : (8*Cn*Co)*L^(k+m'+1)≤Λ := mul_le_mul_of_nonneg_right hb4 (by positivity)
  constructor
  · exact hocc'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hΛ1 (show 0≤(N:ℝ)*V by positivity),
      mul_le_mul_of_nonneg_right hΛ2 (zero_le_one.trans hp)])
  · exact hpair'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hΛ3 (show 0≤(N:ℝ)*V*Q.m N by positivity),
      mul_le_mul_of_nonneg_right hΛ4 (show 0≤p*(1+Q.m N) by positivity)])

end ChaosF.Proofs
