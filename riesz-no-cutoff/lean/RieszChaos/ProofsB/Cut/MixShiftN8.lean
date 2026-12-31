module
public import RieszChaos.ProofsB.Cut.MixShiftWeighted
public import RieszChaos.ProofsB.Mid.MidN8MutualSoftActual
public import RieszChaos.ProofsB.Cut.MixShiftN5Rows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Filter
open scoped ENNReal Interval

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 780000 in
theorem cut_mix_shift_N8 (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {d ε δ₀ : ℝ} (hαl : 3/2 < D.α) (hα2 : D.α ≤ 2) (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α)
    (hε : 0 < ε) (hδ : 0 < δ₀) :
    ∃ L₀ C K E Cw CR : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0<E ∧ 0≤Cw ∧ 0≤CR ∧
    ∀ᶠ N : ℕ in atTop, ∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν : ℝ,0<c→c≤B→B≤L→4*B≤1→0<ν→ν≤1→
    (1+C*(N:ℝ)^ε+K*(C*(N:ℝ)^ε))*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→C*(N:ℝ)^ε*L/(N:ℝ)≤1/4→
      C*c^(-1+d)/((N:ℝ)*ν)≤(N:ℝ)^(-δ₀)→
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    let μ := vlasovMeasure (D.F N) s
    let U (i k : Phase) := regularisedKernel D.α D.χ B (position i-position k)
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
    let D₀ := E*Cw*(shellJ B c:ℝ)*B^(2*d)*P/(N:ℝ)
    (∫ Z : Config N,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ))≤240*((N:ℝ)⁻¹*F^2+S^2+S^2+(N:ℝ)*D₀^2) := by
  obtain ⟨L₁,C,K,C₀,C₂,hL₁,hL₁1,hC,hK,hC₀,hC₂,HM⟩ := cut_mix_common_shift D hm hα2 hd hdhalf hdα hε hδ
  obtain ⟨Cw,hCw,L₂,hL₂,hL₂1,HW⟩ := cut_mix_shift_weighted D hm hαl hα2 hC₀
  obtain ⟨CI,hCI,L₃,hL₃,hL₃1,HR⟩ := cut_mix_impulse_norm_rows D hm hα2
  let E : ℝ := 32
  have hE : 0<E := by norm_num [E]
  let CR := Real.sqrt CI
  have hCR : 0 ≤ CR := Real.sqrt_nonneg _
  refine ⟨min L₁ (min L₂ L₃),C,K,E,Cw,CR,by positivity,(min_le_left _ _).trans hL₁1,hC,hK,hE,hCw,hCR,?_⟩
  filter_upwards [HM,eventually_ge_atTop (1:ℕ)] with N HN hN
  intro s hs L hL hLL c B ν hc hcB hBL hB4 hν hν1 hsmall hsmallL hsize A μ U g hgm hgd hDgm Q H M P hQ hH hM hP hgb hgc hDb hDr hD1 V F S D₀
  have hL₁' : L≤L₁ := hLL.trans (min_le_left _ _)
  have hL₂' : L≤L₂ := hLL.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL₃' : L≤L₃ := hLL.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 := hL₁'.trans hL₁1
  have hB : 0<B := hc.trans_le hcB
  have hB1 : B≤1 := by linarith
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs'
  have hAm := cut_mix_shift_A_meas D hm hN hc hcB hν hL.le hL1 hs
  obtain ⟨hUm,hUb,hUr,hUsym,hUinv⟩ := mid_mutual_soft_outer_facts D.hχ D.hα.1 hB hB1 (by linarith : D.α≤2-d)
  let M0 := midCenteredMajorant D.α D.flow.Φ s L B c d C₀
  obtain ⟨hMm,hMsym,hMw⟩ := HW N hN s hs L hL hL₂' B c d hc hcB hB4 hBL hd hdhalf (by linarith)
  obtain ⟨_,_,_,_,_,Hshift⟩ := HN s hs L hL hL₁' c B ν hc hcB hB4 hν hν1 hsmall hsmallL hsize
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  have hAb (i k : Phase) : ‖A i k‖≤2*L*c^(-D.α) :=
    cut_mix_shift_impulse_bound D (N:=N) (s:=s) hL hc hcB hν _ htri i k
  have hAr (i : Phase) : ∫ k,‖A i k‖^2 ∂μ≤(CR*Real.sqrt L*(shellJ B c:ℝ)*B^d)^2 := by
    have hu := HR N hN s hs L hL hL₃' c B ν d hc hcB hB4 hν hd hdhalf hdα _ hmtri htri
    refine (hu.2 i).2.2.1.trans_eq ?_
    unfold CR
    simp only [mul_pow,Real.sq_sqrt hCI,Real.sq_sqrt hL.le]
    rw [← Real.rpow_mul_natCast hB.le]
    congr 2 <;> push_cast <;> ring
  have hA0 (i k : Phase) : ‖A i k‖≤M0 i k := by
    have h := (Hshift 0 ⟨le_rfl,zero_le_one⟩).2 (fun u=>1-u/L) htri (i,k)
    change ‖n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ i k‖ ≤ midCenteredMajorant D.α D.flow.Φ s L B c d C₀ i k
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
    have hd' (k : Phase) : W (i,k)≤‖rieszKernel D.α (position i-position k)‖*M0 i k :=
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
  let Qb := max Q (max (2*L*c^(-D.α)) (B^(-2+d)))
  have hQb : 0≤Qb := hQ.trans (le_max_left _ _)
  have hQbA : 2*L*c^(-D.α)≤Qb := (le_max_left _ _).trans (le_max_right _ _)
  have hQbU : B^(-2+d)≤Qb := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hVm,hVb,hVc,hfull⟩ := mid_N8_mutual_full (μ:=μ) g A U hgd hgm hAm hUm hDgm hN hH hM (by positivity : 0≤2*L*c^(-D.α))
    (by positivity : 0≤CR*Real.sqrt L*(shellJ B c:ℝ)*B^d) hQ (by positivity : 0≤B^(-2+d)) hDb hDr hgb hgc hAb hUb hAr
  obtain ⟨hi,hk⟩ := mid_shifted_difference_single_of_rows g A U hgd hgm hAm hUm hDgm hN hH hM hQb hR0 hDb hDr
    (fun i k=>(hAb i k).trans hQbA) (fun i k=>(hUb i k).trans hQbU) hcol hrow
  have hWen (i : Phase) : ∫⁻ k,ENNReal.ofReal (W (i,k)) ∂μ≤ENNReal.ofReal Rw := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hWrow i).1 (ae_of_all _ fun k=>hW0 (i,k))]
    exact ENNReal.ofReal_le_ofReal (hWrow i).2
  have hcost (l : ℝ) (hl : l∈Icc (0:ℝ) 1) := (Hshift l hl).1
  have hmajor (l : ℝ) (hl : l∈Icc (0:ℝ) 1) (q : Phase×Phase) :
    ‖A q.1 q.2‖*‖U q.1 q.2‖≤W ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)) := by
    have h := (Hshift l hl).2 (fun u=>1-u/L) htri q
    change ‖A q.1 q.2‖*‖U q.1 q.2‖≤
      ‖U (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2) (q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)‖*
      M0 (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2) (q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)
    have he : U (q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2) (q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)=U q.1 q.2 := hUinv q.1 q.2 _ _
    rw [he]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hdouble := mid_shifted_difference_double_of_weighted_majorant g A U hgd hgm hAm hUm hDgm hN hH hQb hE.le hR0 hP
    (fun i j=>(hgb i j).trans (le_max_left _ _)) (fun i k=>(hUb i k).trans hQbU) hDb hD1 W hWm hW0 hWen (fun l hl H hH => by simpa [E] using hcost l hl H hH) hmajor
  have hfull' : (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤F^2 :=
    hfull.trans_eq (by unfold F; ring)
  have hdouble' : (∫ j,midProjIK μ V j^2 ∂μ)≤D₀^2 := hdouble.trans_eq (by unfold D₀ Rw; ring)
  have hh : 1≤N := by omega
  exact (mid_projection_raw_moment hh hVm (by positivity : 0≤2*Q*B^(-2+d)) hVb hVc).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfull' (by positivity)) hi) hk)
      (mul_le_mul_of_nonneg_left hdouble' (by positivity))) (by norm_num))
end RieszChaos.ProofsB
