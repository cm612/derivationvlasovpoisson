module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureInternalData

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- Uniform first- and second-price weighted tuple tests for one
valid dyadic pair of bins; all radii/speeds here are upper bin caps.
The expected bounds fit a common coefficient times A(hm+r). -/
theorem future_internal_bin_test (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C d₀ : ℝ,0<C ∧ 0<d₀ ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ N : ℕ,2≤N →
      ∀ y u z v r V b : ℝ,0<y → 0<u → 0<z → 0<v → 0<r → 1≤V →
      u≤V → v≤V → y≤scH N*u → z≤scH N*v → r≤scH N →
      2*scH N+2*scTau N≤d₀ →
      (∀ w∈Icc (-(2*scTau N)) (2*scTau N),t₀+w∈paddedWindow T (pad/2)) →
      ∀ n : ℕ,1≤n → ∀ s : ℝ,0<s → ∀ back : Bool,
      let μ := markLaw E.f t₀
      let h := scH N
      let τ := scTau N
      let m := (N:ℝ)*τ*r^2
      let A := S4.aStep N
      let J := futureVisitMask E t₀ (2*τ) r V b V
      let P := futureOneKernel E t₀ (2*h) y u true true
      let Q := futureOneKernel E t₀ (2*h) z v true true
      let D := futureJointSameKernel E t₀ h τ y r u
      let D₂ := futureJointKernel E t₀ (2*h) (2*τ) z r v V
      let F := fun p w=> (256*A*charge N^2/(y^2*u^3))*futureInternalFirst J P D p w
      let W := fun p w=> (256*h*charge N^2/(y^2*u*z*v))*futureInternalWedge J P Q D D₂ back p w
      let M := C*V^10*A*(h*m+r)
      ∃ G : Set (Config N),MeasurableSet G ∧
        (productLaw E.f t₀ N) Gᶜ≤4*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
        ∀ w∈G,FutureTupleBudget futureQuadSupport (fun p=>F p w) M n 4 ∧
          FutureTupleBudget futureQuadSupport (fun p=>if s<F p w then 1 else 0) (M/s) n 4 ∧
          FutureTupleBudget futureQuadSupport (fun p=>W p w) M n 4 ∧
          FutureTupleBudget futureQuadSupport (fun p=>if s<W p w then 1 else 0) (M/s) n 4 := by
  obtain ⟨C,d₀,hC,hd₀,hData⟩ := future_internal_data T pad Cf cf hp hT hcf
  let C' := 256*(C^3+3*C^2+C)
  have hC' : 0<C' := by positivity
  refine ⟨C',d₀,hC',hd₀,?_⟩
  intro E hE hET t₀ ht₀ N hN y u z v r V b hy hu hz hv hr hV huV hvV hyu hzv hrh hsmall hW n hn s hs back
  let μ := markLaw E.f t₀
  let h := scH N
  let τ := scTau N
  let m := (N:ℝ)*τ*r^2
  let A := S4.aStep N
  let J := futureVisitMask E t₀ (2*τ) r V b V
  let P := futureOneKernel E t₀ (2*h) y u true true
  let Q := futureOneKernel E t₀ (2*h) z v true true
  let D := futureJointSameKernel E t₀ h τ y r u
  let D₂ := futureJointKernel E t₀ (2*h) (2*τ) z r v V
  let f := 256*A*charge N^2/(y^2*u^3)
  let g := 256*h*charge N^2/(y^2*u*z*v)
  let M := C'*V^10*A*(h*m+r)
  let F := fun (p : FutureQuad N) (w : Config N)=>f*futureInternalFirst J P D p w
  let W := fun (p : FutureQuad N) (w : Config N)=>g*futureInternalWedge J P Q D D₂ back p w
  obtain ⟨hh,hτ,_,hq,_,hhτ,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hV0 : 0<V := zero_lt_one.trans_le hV
  have hA : 0≤A := zero_le_one.trans (future_aStep_lower N hN).1
  have hAh : (N:ℝ)*h^3≤A := (future_aStep_lower N hN).2
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hm : 0≤m := by unfold m; positivity
  have hf : 0≤f := by unfold f; positivity
  have hg : 0≤g := by unfold g; positivity
  have hM : 0≤M := by unfold M; positivity
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  obtain ⟨hJ,hP,hD,_⟩ := hData E hE hET t₀ ht₀ h τ y r u V b hh hhτ hsmall hW hy hr hu hV hyu
  obtain ⟨_,hQ,_,hD₂⟩ := hData E hE hET t₀ ht₀ h τ z r v V b hh hhτ hsmall hW hz hr hv hV hzv
  let C₁ := C*V
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hJ' : FuturePairTest μ J (C₁*m/N) := by
    convert hJ using 1
    unfold C₁ m
    field_simp
  have hP' : FuturePairTest μ P (C₁*h*y^2*u^4) := ⟨by positivity,hP.meas,hP.bound,fun x=>(hP.mean x).trans (by unfold C₁; gcongr; exact le_mul_of_one_le_right hC.le hV)⟩
  have hQ' : FuturePairTest μ Q (C₁*h*z^2*v^4) := ⟨by positivity,hQ.meas,hQ.bound,fun x=>(hQ.mean x).trans (by unfold C₁; gcongr; exact le_mul_of_one_le_right hC.le hV)⟩
  have hD' : FuturePairTest μ D (C₁*(min y r)^2*max y r*u^3) := ⟨by positivity,hD.meas,hD.bound,fun x=>(hD.mean x).trans (by unfold C₁; gcongr; exact le_mul_of_one_le_right hC.le hV)⟩
  have hD₂' : FutureJointTestData μ D₂ (C₁*(min z r)^2*max z r*v^2*V) := ⟨by positivity,hD₂.meas,hD₂.bound,fun x w=>(hD₂.mean x w).trans (by unfold C₁; gcongr; exact le_mul_of_one_le_right hC.le hV)⟩
  have hfirst := future_internal_first_expect μ J P D _ _ _ hJ' hP' hD' N
  have hwedge := future_internal_wedge_expect μ J P Q D D₂ back _ _ _ _ _ hJ' hP' hQ' hD' hD₂' N
  have h₁ := future_internal_first_scale N (by omega) A h m y u r C₁ V hA hh.le hm hy hu hr hC₁ hV huV
  have h₂ := future_internal_wedge_scale N (by omega) A h m y u z v r C₁ V hA hh hm hy hu hz hv hr hC₁ hV huV hvV
    (hzv.trans (mul_le_mul_of_nonneg_left hvV hh.le)) hrh hAh
  have hVpow (i : ℕ) (hi : i≤10) : V^i≤V^10 := pow_le_pow_right₀ hV hi
  have hM₁ : 256*(C₁^2+C₁)*V*A*(h*m+r)≤M := by
    unfold M C' C₁
    have h₃ := mul_le_mul_of_nonneg_left (hVpow 3 (by norm_num)) (show 0≤C^2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left (hVpow 2 (by norm_num)) hC.le
    have h₅ : 256*((C*V)^2+C*V)*V≤256*(C^3+3*C^2+C)*V^10 := by nlinarith only [h₃,h₄,show 0≤C^3*V^10 by positivity,show 0≤C^2*V^10 by positivity]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ hA) (by positivity)
  have hM₂ : 256*(C₁^3+2*C₁^2)*V^7*A*(h*m+r)≤M := by
    unfold M C' C₁
    have h₃ := mul_le_mul_of_nonneg_left (hVpow 9 (by norm_num)) (show 0≤C^2 by positivity)
    have h₄ : 256*((C*V)^3+2*(C*V)^2)*V^7≤256*(C^3+3*C^2+C)*V^10 := by
      nlinarith only [h₃,show 0≤C*V^10 by positivity,show 0≤C^2*V^10 by positivity]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hA) (by positivity)
  have hFm (p : FutureQuad N) := future_internal_first_facts μ J P D _ _ _ hJ' hP' hD' p
  have hWm (p : FutureQuad N) := future_internal_wedge_facts μ J P Q D D₂ back _ _ _ _ _ hJ' hP' hQ' hD' hD₂' p
  have hmeanF : ∑ p,∫ w,F p w ∂Measure.pi (fun _ : Fin N=>μ)≤M := by
    simp only [F,integral_const_mul,←mul_sum]
    exact (mul_le_mul_of_nonneg_left hfirst hf).trans (h₁.trans hM₁)
  have hmeanW : ∑ p,∫ w,W p w ∂Measure.pi (fun _ : Fin N=>μ)≤M := by
    simp only [W,integral_const_mul,←mul_sum]
    exact (mul_le_mul_of_nonneg_left hwedge hg).trans (h₂.trans hM₂)
  obtain ⟨G,hGm,hGp,hG⟩ := future_weighted_test μ hn (by norm_num : 1≤4) futureQuadSupport future_quad_support_card F f M s hf hM hs
    (fun p=>(hFm p).1.const_mul _) (fun p w=>⟨mul_nonneg hf ((hFm p).2.1 w).1,mul_le_of_le_one_right hf ((hFm p).2.1 w).2⟩)
    (fun p w w' he=>by unfold F; rw [(hFm p).2.2 w w' he]) hmeanF
  obtain ⟨H,hHm,hHp,hH⟩ := future_weighted_test μ hn (by norm_num : 1≤4) futureQuadSupport future_quad_support_card W g M s hg hM hs
    (fun p=>(hWm p).1.const_mul _) (fun p w=>⟨mul_nonneg hg ((hWm p).2.1 w).1,mul_le_of_le_one_right hg ((hWm p).2.1 w).2⟩)
    (fun p w w' he=>by unfold W; rw [(hWm p).2.2 w w' he]) hmeanW
  refine ⟨G∩H,hGm.inter hHm,?_,?_⟩
  · rw [compl_inter]
    simpa only [RepulsiveChaos.productLaw,CoulombCutoff.productLaw,RepulsiveChaos.markLaw,CoulombCutoff.initialMeasure,μ] using
      (measure_union_le Gᶜ Hᶜ).trans ((add_le_add hGp hHp).trans_eq (by rw [← add_mul]; norm_num))
  · intro w hw; exact ⟨(hG w hw.1).1,(hG w hw.1).2,(hH w hw.2).1,(hH w hw.2).2⟩
end ChaosF.Proofs
