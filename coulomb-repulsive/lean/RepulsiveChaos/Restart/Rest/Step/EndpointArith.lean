module
public import RepulsiveChaos.Restart.Rest.Canonical.Arithmetic
public import RepulsiveChaos.Restart.Rest.Step.PairSums
public import RepulsiveChaos.Likelihood.Outer.GradBounds

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- The remainder row scale has a strict power gain over p. -/
theorem restart_remainder_scale (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1/100) (N : ℕ) (hN : 1≤N) :
    coreM δ N*avgTau δ N+(avgTau δ N)^2 ≤ 2*likelihoodScale δ N*(N:ℝ)^(-δ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hq : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge;rw [Real.rpow_neg_one]
  have e₁ : coreM δ N*avgTau δ N=(N:ℝ)^(1/6-11*δ/6:ℝ) := by
    unfold coreM coreRadius avgTau
    rw [hq,pow_two,← Real.rpow_add hn,← Real.rpow_sub hn,← Real.rpow_add hn]
    congr 1;ring
  have e₂ : (avgTau δ N)^2=(N:ℝ)^(-1/3+δ/3:ℝ) := by
    unfold avgTau
    rw [pow_two,← Real.rpow_add hn]
    congr 1;ring
  have e₃ : likelihoodScale δ N*(N:ℝ)^(-δ)=(N:ℝ)^(1/6-9*δ/8:ℝ) := by
    unfold likelihoodScale
    rw [← Real.rpow_add hn]
    congr 1;ring
  have h1 := Real.rpow_le_rpow_of_exponent_le hn1 (show 1/6-11*δ/6≤1/6-9*δ/8 by linarith)
  have h2 := Real.rpow_le_rpow_of_exponent_le hn1 (show -1/3+δ/3≤1/6-9*δ/8 by linarith)
  rw [e₁,e₂,show 2*likelihoodScale δ N*(N:ℝ)^(-δ)=2*(likelihoodScale δ N*(N:ℝ)^(-δ)) by ring,e₃]
  linarith

/-- Uniform absorption of the finite shell count, the two array error
budgets, and the residual ball estimate. -/
theorem restart_endpoint_arith (δ γt γv Ct Cv Cs Cm B' : ℝ) (Kv Ks : ℕ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hγt : 0<γt) (hγv : 0<γv)
    (hCt : 0<Ct) (hCv : 0<Cv) (hCs : 0<Cs) (hCm : 0<Cm) (hB' : 0<B') :
    ∃ γ : ℝ,0<γ ∧ ∃ N₀ : ℕ, ∀ N≥N₀,2≤N →
    2*Ct*likelihoodScale δ N*spacingD N*(N:ℝ)^(-γt)+
      2*Cm*logScale N*((1+2*B')*likelihoodScale δ N*spacingD N*(N:ℝ)^(-γv)+
        2*B'*Cv*logScale N^Kv*(coreM δ N*avgTau δ N+(avgTau δ N)^2)*Cs*logScale N^Ks*spacingD N)≤
        likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) := by
  let g := min γt (min γv δ)
  have hg : 0<g := lt_min hγt (lt_min hγv hδ)
  let A := 2*Ct+2*Cm*(1+2*B')+8*Cm*B'*Cv*Cs+1
  have hA : 0<A := by unfold A;positivity
  obtain ⟨N₀,hN₀⟩ := polylog_le_rpow (g/2) A (by positivity) (Kv+Ks+1) hA.le
  refine ⟨g/2,by positivity,N₀,?_⟩
  intro N hN hN2
  let L := logScale N
  let p := likelihoodScale δ N
  let D := spacingD N
  let r := (N:ℝ)^(-g)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL : 1≤L := outer_logScale_one_le hN2
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hD : 0≤D := by unfold D spacingD;positivity
  have hr : 0≤r := by unfold r;positivity
  have hgt : (N:ℝ)^(-γt)≤r := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
  have hgv : (N:ℝ)^(-γv)≤r := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
  have hgδ : (N:ℝ)^(-δ)≤r := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _)))
  have hcore := (restart_remainder_scale δ hδ hδ' N (by omega)).trans (mul_le_mul_of_nonneg_left hgδ (by positivity))
  have h1 := mul_le_mul_of_nonneg_left hgt (show 0≤2*Ct*p*D by positivity)
  have h2 := mul_le_mul_of_nonneg_left hgv (show 0≤(1+2*B')*p*D by positivity)
  have h3 := mul_le_mul_of_nonneg_left hcore (show 0≤2*B'*Cv*L^Kv*Cs*L^Ks*D by positivity)
  have hpoly1 : 1≤L^(Kv+Ks+1) := one_le_pow₀ hL
  have hpoly2 : L≤L^(Kv+Ks+1) := by simpa using pow_le_pow_right₀ hL (show 1≤Kv+Ks+1 by omega)
  have h4 := mul_le_mul_of_nonneg_right (add_le_add h2 (show
      2*B'*Cv*L^Kv*(coreM δ N*avgTau δ N+(avgTau δ N)^2)*Cs*L^Ks*D≤
      2*B'*Cv*L^Kv*(2*p*r)*Cs*L^Ks*D by nlinarith only [h3])) (show 0≤2*Cm*L by positivity)
  have h5 := mul_le_mul_of_nonneg_left hpoly1 (show 0≤2*Ct*p*D*r by positivity)
  have h6 := mul_le_mul_of_nonneg_left hpoly2 (show 0≤2*Cm*(1+2*B')*p*D*r by positivity)
  have h7 : 2*Ct*p*D*(N:ℝ)^(-γt)+2*Cm*L*((1+2*B')*p*D*(N:ℝ)^(-γv)+
      2*B'*Cv*L^Kv*(coreM δ N*avgTau δ N+(avgTau δ N)^2)*Cs*L^Ks*D)≤A*L^(Kv+Ks+1)*p*D*r := by
    unfold A
    have ht : L^(Kv+Ks+1)=L^Kv*L^Ks*L := by rw [pow_succ,pow_add]
    rw [ht] at h5 h6 ⊢
    nlinarith only [h1,h4,h5,h6,show 0≤L^Kv*L^Ks*L*p*D*r by positivity]
  refine h7.trans ?_
  have hh := hN₀ N hN
  change A*L^(Kv+Ks+1)≤(N:ℝ)^(g/2) at hh
  rw [show A*L^(Kv+Ks+1)*p*D*r=A*L^(Kv+Ks+1)*(p*D*r) by ring]
  refine (mul_le_mul_of_nonneg_right hh (show 0≤p*D*r by positivity)).trans_eq ?_
  unfold r
  rw [show (N:ℝ)^(g/2)*(p*D*(N:ℝ)^(-g))=p*D*((N:ℝ)^(g/2)*(N:ℝ)^(-g)) by ring,← Real.rpow_add hn]
  congr 1;congr 1;ring

end RepulsiveChaos.RestartRest
