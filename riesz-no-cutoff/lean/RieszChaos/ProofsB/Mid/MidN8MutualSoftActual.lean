module
public import RieszChaos.ProofsB.Mid.MidMutualSoftOuterFacts
public import RieszChaos.ProofsB.Mid.MidN8MutualFull
public import RieszChaos.ProofsB.Mid.MidWeightedDifferenceDouble
public import RieszChaos.ProofsB.Mid.MidShiftedDifferenceSingle
public import RieszChaos.ProofsB.Mid.MidImpulseSecondRow
public import RieszChaos.ProofsB.Mid.MidImpulseUniform
public import RieszChaos.ProofsB.Mid.MidN3Final
public import RieszChaos.ProofsB.Mid.MidN8Mutual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
/-- The genuine mutual outer force in N8. The proper projections use
the physical weighted impulse row, including after the common
translation, rather than a pointwise bound for the singular force. -/
theorem mid_N8_mutual_soft_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C K E Cw CR : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0<E ∧ 0≤Cw ∧ 0≤CR ∧
    ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
    (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→C*L/(N:ℝ)≤1/4→
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let U (i k : Phase) := regularisedKernel α χ B (position i-position k)
    ∀ g : Phase→Phase→(Pos→L[ℝ] ℝ),Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    ∀ Q H M P : ℝ,0≤Q→0≤H→0≤M→0≤P→
    (∀ i j,‖g i j‖≤Q)→(∀ i,∫ j,g i j ∂μ=0)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤H)→
    (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M^2)→
    (∀ j : Phase,∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal P)→
    let V (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    let F := M*CR*Real.sqrt L*(shellJ B c:ℝ)*B^d*B^(-2+d)/(N:ℝ)
    let S := Cw*(shellJ B c:ℝ)*B^(2*d)*M/(N:ℝ)
    let D := E*Cw*(shellJ B c:ℝ)*B^(2*d)*P/(N:ℝ)
    (∫ Z : Config N,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ))≤240*((N:ℝ)⁻¹*F^2+S^2+S^2+(N:ℝ)*D^2) := by
  let hbase := hb.toBaseProfile
  obtain ⟨L₁,C,K,E,C₀,C₂,hL₁,hL₁1,hC,hK,hE,hC₀,hC₂,HM⟩ := mid_physical_common_majorant hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨Cw,hCw,L₂,hL₂,hL₂1,HW⟩ := mid_centered_majorant_rows hα hα2 hbase hframe hC₀
  obtain ⟨CR,hCR,L₃,hL₃,hL₃1,HR⟩ := mid_impulse_second_row hα hα2 hbase hframe
  obtain ⟨Cs,hCs,HS⟩ := mid_impulse_uniform hα.1 hbase hframe hχ
  refine ⟨min L₁ (min L₂ L₃),C,K,E,Cw,CR,by positivity,(min_le_left _ _).trans hL₁1,hC,hK,hE,hCw,hCR,?_⟩
  intro s hs L hL hLL c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL A μ U g hgm hgd hDgm Q H M P hQ hH hM hP hgb hgc hDb hDr hD1 V F S D
  have hL₁' : L≤L₁ := hLL.trans (min_le_left _ _)
  have hL₂' : L≤L₂ := hLL.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL₃' : L≤L₃ := hLL.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 := hL₁'.trans hL₁1
  have hB : 0<B := hc.trans_le hcB
  have hB1 : B≤1 := by linarith
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc hB hν
  obtain ⟨hUm,hUb,hUr,hUsym,hUinv⟩ := mid_mutual_soft_outer_facts hχ hα.1 hB hB1 (by linarith : α≤2-d)
  let M0 := midCenteredMajorant α Φ s L B c d C₀
  obtain ⟨hMm,hMsym,hM1,hM2,hMw⟩ := HW s hs L hL hL₂' B c d hc hcB hB4 hd hdhalf (by linarith)
  obtain ⟨_,_,_,Hshift⟩ := HM s hs L hL hL₁' c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  have hAb (i k : Phase) : ‖A i k‖≤2*L*c^(-α) := (HS s hs L hL hL1 c B ν hc hcB hν _ hmtri htri i k).1
  have hAr (i : Phase) : ∫ k,‖A i k‖^2 ∂μ≤(CR*Real.sqrt L*(shellJ B c:ℝ)*B^d)^2 :=
    (HR s hs L hL hL₃' c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ _ hmtri htri i).2.2.1
  have hA0 (i k : Phase) : ‖A i k‖≤M0 i k := by
    have h := (Hshift 0 le_rfl zero_le_one).2.2 (fun u=>1-u/L) htri (i,k)
    change ‖n2A α f χ B c ν L s Φ i k‖ ≤ midCenteredMajorant α Φ s L B c d C₀ i k
    unfold n2A
    simpa only [zero_div,zero_smul,add_zero,Prod.mk.eta] using h
  let W (q : Phase×Phase) := ‖U q.1 q.2‖*M0 q.1 q.2
  let Rw := Cw*(shellJ B c:ℝ)*B^(2*d)
  have hWm : Measurable W := hUm.norm.mul hMm
  have hW0 (q : Phase×Phase) : 0≤W q := mul_nonneg (norm_nonneg _) (hMsym q.1 q.2).2
  have hWsym (i k : Phase) : W (i,k)=W (k,i) := by
    change ‖U i k‖*M0 i k=‖U k i‖*M0 k i
    have hu : ‖U i k‖=‖U k i‖ := hUsym i k
    have hm : M0 i k=M0 k i := (hMsym i k).1
    rw [hu,hm]
  have hWrow (i : Phase) : Integrable (fun k=>W (i,k)) μ ∧ ∫ k,W (i,k) ∂μ≤Rw := by
    have hd' (k : Phase) : W (i,k)≤‖rieszKernel α (position i-position k)‖*M0 i k :=
      mul_le_mul_of_nonneg_right (hUr i k) (hMsym i k).2
    have hm : Measurable (fun k=>W (i,k)) := hWm.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun k=>W (i,k)) μ := ((hMw i (position i)).1).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun k=>by change ‖W (i,k)‖≤_; rw [Real.norm_eq_abs,abs_of_nonneg (hW0 (i,k))]; exact hd' k)
    exact ⟨hi,(integral_mono hi (hMw i (position i)).1 hd').trans (hMw i (position i)).2⟩
  have hR0 : 0≤Rw := by unfold Rw; positivity
  have hrow (i : Phase) : ∫ k,‖A i k‖*‖U i k‖ ∂μ≤Rw := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hWrow i).1 (ae_of_all _ fun k=>?_)).trans (hWrow i).2
    exact (mul_le_mul_of_nonneg_right (hA0 i k) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hcol (k : Phase) : ∫ i,‖A i k‖*‖U i k‖ ∂μ≤Rw := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hWrow k).1 (ae_of_all _ fun i=>?_)).trans (hWrow k).2
    change ‖A i k‖*‖U i k‖≤W (k,i)
    rw [←hWsym i k]
    exact (mul_le_mul_of_nonneg_right (hA0 i k) (norm_nonneg _)).trans_eq (mul_comm _ _)
  let Qb := max Q (max (2*L*c^(-α)) (B^(-2+d)))
  have hQb : 0≤Qb := hQ.trans (le_max_left _ _)
  have hQbA : 2*L*c^(-α)≤Qb := (le_max_left _ _).trans (le_max_right _ _)
  have hQbU : B^(-2+d)≤Qb := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hVm,hVb,hVc,hfull⟩ := mid_N8_mutual_full (μ:=μ) g A U hgd hgm hAm hUm hDgm hN hH hM (by positivity : 0≤2*L*c^(-α))
    (by positivity : 0≤CR*Real.sqrt L*(shellJ B c:ℝ)*B^d) hQ (by positivity : 0≤B^(-2+d)) hDb hDr hgb hgc hAb hUb hAr
  obtain ⟨hi,hk⟩ := mid_shifted_difference_single_of_rows g A U hgd hgm hAm hUm hDgm hN hH hM hQb hR0 hDb hDr
    (fun i k=>(hAb i k).trans hQbA) (fun i k=>(hUb i k).trans hQbU) hcol hrow
  have hWen (i : Phase) : ∫⁻ k,ENNReal.ofReal (W (i,k)) ∂μ≤ENNReal.ofReal Rw := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hWrow i).1 (ae_of_all _ fun k=>hW0 (i,k))]
    exact ENNReal.ofReal_le_ofReal (hWrow i).2
  have hcost (l : ℝ) (hl : l∈Icc (0:ℝ) 1) := (Hshift l hl.1 hl.2).2.1
  have hmajor (l : ℝ) (hl : l∈Icc (0:ℝ) 1) (q : Phase×Phase) :
    ‖A q.1 q.2‖*‖U q.1 q.2‖≤W ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)) := by
    have h := (Hshift l hl.1 hl.2).2.2 (fun u=>1-u/L) htri q
    change ‖A q.1 q.2‖*‖U q.1 q.2‖≤
      ‖U (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2) (q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)‖*
      M0 (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2) (q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)
    have he : U (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2) (q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)=U q.1 q.2 := hUinv q.1 q.2 _ _
    rw [he]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hdouble := mid_shifted_difference_double_of_weighted_majorant g A U hgd hgm hAm hUm hDgm hN hH hQb hE.le hR0 hP
    (fun i j=>(hgb i j).trans (le_max_left _ _)) (fun i k=>(hUb i k).trans hQbU) hDb hD1 W hWm hW0 hWen hcost hmajor
  have hfull' : (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤F^2 :=
    hfull.trans_eq (by unfold F; ring)
  have hdouble' : (∫ j,midProjIK μ V j^2 ∂μ)≤D^2 := hdouble.trans_eq (by unfold D Rw; ring)
  have hh : 1≤N := by omega
  exact (mid_projection_raw_moment hh hVm (by positivity : 0≤2*Q*B^(-2+d)) hVb hVc).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfull' (by positivity)) hi) hk)
      (mul_le_mul_of_nonneg_left hdouble' (by positivity))) (by norm_num))
end RieszChaos.ProofsB
