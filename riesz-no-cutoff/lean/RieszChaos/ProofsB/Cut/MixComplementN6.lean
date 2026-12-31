module
public import RieszChaos.ProofsB.Mid.MidPhysicalComplement
public import RieszChaos.ProofsB.Cut.MixComplementN6Fixed
public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Cut.MixComplementInnerForce
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows
public import RieszChaos.ProofsB.Mid.MidN6ScaleAlgebra
public import RieszChaos.ProofsB.Mid.MidUniformAllExponent
public import RieszChaos.ProofsB.Mid.MidOuterKernelJoint
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set Finset
open scoped ENNReal Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 785000 in
theorem cut_mix_complement_N6 {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα2 : D.α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-D.α) (sourceJ : Bool) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalComplementInner D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s sourceJ X| ∂(productLaw (D.F N) s N)) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  intro η hη
  let ε := η/7
  have hε : 0<ε := by positivity
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨CA,hCA,L₀,hL₀,hL₀1,HA'⟩ := cut_mix_complement_impulse_rows D hm hα2
  obtain ⟨CF,hCF,HF⟩ := cut_mix_complement_inner_force D hm
  let C₁ := CF*CA
  let C₂ := CF*CA^2
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  obtain ⟨Cg,hCg,HG⟩ := (cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα).2.2 sourceJ ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  obtain ⟨Ce,hCe,HE⟩ := hsc.e_little_one
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL (lt_min hL₀ (by norm_num : (0:ℝ)<1/4))
  have HEsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCe zero_lt_one
  let E := 1+Cg+Cj
  let C := C₁+C₂
  have hE : 1 ≤ E := by unfold E; linarith
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*E^6,by positivity,?_⟩
  filter_upwards [HA,HG,HJ,Hh,HL,HE,Hsmall,HLsmall,HEsmall,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hg hj hh hl he' hsmall hlsmall hesmall hp hbasic hN z hz s hs
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hh1 : a.h N ≤ 1 := (hh z hz).trans (by simpa using hsmall)
  have he1 : a.e N ≤ 1 := (he' z hz).trans (by simpa using hesmall)
  have hL' : a.L N ≤ min L₀ (1/4) := (hl z hz).trans ((mul_le_of_le_one_right (by positivity) hh1).trans (by simpa using hlsmall))
  have hB4 : 4*a.B N ≤ 1 := by have hh' := hBL.trans (hL'.trans (min_le_right _ _)); change a.B N ≤ 1/4 at hh'; linarith
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  let P := Cg*(N:ℝ)^ε*midM1 a N
  let R := Cg*(N:ℝ)^ε*(a.h N/a.r N)*midM1 a N
  let Q := E*(N:ℝ)^ε
  let J := (shellJ (a.B N) (a.c N):ℝ)
  have hP : 0 ≤ P := by unfold P midM1 midD; positivity
  have hR : 0 ≤ R := by unfold R midM1 midD; positivity
  have hqN : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hE hqN
  have hQ' : (N:ℝ)^ε ≤ Q := le_mul_of_one_le_left (by positivity) hE
  have hJQ : J ≤ Q := (hj z hz).trans (mul_le_mul_of_nonneg_right (by unfold E; linarith) (by positivity))
  have hgQ : Cg*(N:ℝ)^ε ≤ Q := mul_le_mul_of_nonneg_right (by unfold E; linarith) (by positivity)
  have hm1 : 0 ≤ midM1 a N := by unfold midM1 midD; positivity
  have hPQ : P ≤ Q*midM1 a N := by unfold P; exact mul_le_mul_of_nonneg_right hgQ hm1
  have hRQ : R ≤ Q*(a.h N/a.r N)*midM1 a N := by unfold R; gcongr
  have hBd : a.B N^d₀ ≤ Q*a.B N^a.d := by
    rw [show d₀=d₀-a.d+a.d by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).2.2.2.1 (hBL.trans hL1)).trans hQ') (by positivity)
  have hed : a.e N^(1+d₀) ≤ Q*a.e N^(1+a.d) := by
    rw [show 1+d₀=d₀-a.d+(1+a.d) by ring,Real.rpow_add he]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).2.2.2.2.2.1 he1).trans hQ') (by positivity)
  obtain ⟨hgm,hgd,hDm,hD2m,⟨K₀,hK₀,hD2b⟩,hProw,hRrow⟩ := hg z hz s hs
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let A := n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let F := midInnerForce D.α (a.e N) μ
  let E' := CF*(a.e N)^(1+d₀)
  let S := CA*Real.sqrt (a.L N)*J*(a.B N)^d₀
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨hAm,hAb,hAc,hAr⟩ := HA' N hN s hs _ hL (hL'.trans (min_le_left _ _))
    _ _ _ d₀ hc hcB hB4 hν hd₀ hd₀half hd₀α
  have hFm : Measurable (Function.uncurry F) :=
    (mid_force_split_measurable D.α (a.e N) μ).1
  have hFr := HF N hN s hs (a.e N) he he1 d₀ hd₀α
  have HH₀ := cut_mix_complement_N6_fixed hN0 sourceJ A F _ hAm hFm hgm hgd hDm hD2m
    (show 0 ≤ 2*a.L N*(a.c N)^(-D.α) by positivity) hS hE' hK₀ hP hR
    hAb hAc (fun i => (hAr i).1) (fun i => (hAr i).2.2.1) hFr hProw hD2b hRrow
  have hpowB : ((a.B N)^d₀)^2 = (a.B N)^(2*d₀) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]
    congr 1
    ring
  have HH : (∫⁻ X : Config N, ENNReal.ofReal
      |midPhysicalComplementInner D.α D.T (D.F N) D.flow.Φ D.χ a s sourceJ X|
      ∂productLaw (D.F N) s N) ≤ ENNReal.ofReal
      (C₁*(a.e N)^(1+d₀)*P*Real.sqrt (N:ℝ)*Real.sqrt (a.L N)*J*(a.B N)^d₀+
        C₂*(a.e N)^(1+d₀)*R*a.L N*J^2*(a.B N)^(2*d₀)) := by
    refine HH₀.trans_eq ?_
    congr 1
    unfold C₁ C₂ E' S
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL.le,hpowB]
    ring
  have hC₁' : C₁ ≤ C := by unfold C; linarith
  have hC₂' : C₂ ≤ C := by unfold C; linarith
  have hbudget := mid_N6_scale_algebra a N hN0 hQ hC (show 0 ≤ J by positivity) hJQ hP hR hPQ hRQ hB hL hr hhpos he hBd hed
  have hQpow : Q^6 ≤ E^6*(N:ℝ)^η := by
    unfold Q
    rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^ε) 6,←Real.rpow_mul hn0.le]
    gcongr
    unfold ε
    norm_num
    linarith
  have hpart : (N:ℝ)*a.e N^(1+a.d)*midM1 a N*(midC2 a N/Real.sqrt (N:ℝ)+midX a N) ≤ midRawResidualScale a N := by
    unfold midRawResidualScale mid2First
    have hsums : 0 ≤ a.h N^(-(1:ℝ)/2)*a.r N^a.d+a.r N^a.d+Real.sqrt (a.h N)*a.r N^a.d+mid1First a N+mid1Second a N+
      midU a N+(a.L N/a.h N)*midG a N*a.B N^(1+a.d)+mid2Second a N+mid3 a N+midD a N*a.B N^a.d+a.r N^a.d*a.L N^2*a.B N^a.d+midC1 a N*midM1 a N := by
      simp only [mid1First,mid1Second,midU,mid2Second,mid3,midM1,midM2,midD,midG,midC1,midC2,midX,midKappa]; positivity
    linarith
  refine HH.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C*a.e N^(1+d₀)*P*Real.sqrt (N:ℝ)*Real.sqrt (a.L N)*J*a.B N^d₀+
      C*a.e N^(1+d₀)*R*a.L N*J^2*a.B N^(2*d₀) := by gcongr
    _ ≤ _ := hbudget
    _ ≤ C*Q^6*|midRawResidualScale a N| := mul_le_mul_of_nonneg_left (hpart.trans (le_abs_self _)) (by positivity)
    _ ≤ C*E^6*(N:ℝ)^η*|midRawResidualScale a N| := by calc
      _ ≤ C*(E^6*(N:ℝ)^η)*|midRawResidualScale a N| := by gcongr
      _ = _ := by ring
end RieszChaos.ProofsB
