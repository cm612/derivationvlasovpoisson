module

public import RieszChaos.ProofsB.Mid.MidDirectIProjection
public import RieszChaos.ProofsB.Mid.MidImpulseFirstRow
public import RieszChaos.ProofsB.Mid.MidImpulseProductRows
public import RieszChaos.ProofsB.Mid.MidShiftedDifferenceSingle
public import RieszChaos.ProofsB.Mid.MidShiftedDifferenceDouble
public import RieszChaos.ProofsB.Mid.MidN4ProjectionAssembly
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Physical N5 estimate for a centered observable g with the same
M3-type rows, composed with actual A/N shift and true weighted A/LU.
The unshifted i projection is direct G C1 rather than IBP. Use with
g=h∂vF and h∇x p, after their M3 rows are supplied. -/
theorem mid_N5_physical {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (h : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C K CF CI CS CD : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤CF ∧ 0≤CI ∧ 0≤CS ∧ 0≤CD ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→
      ∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
      (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→C*L/(N:ℝ)≤1/4→
      ∀ lam : ℝ,0≤lam→lam≤1→∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→
      ∀ g : Phase→Phase→(Pos→L[ℝ] ℝ),
      let A := n2A α f χ B c ν L s Φ
      let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
      Measurable (Function.uncurry g)→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
      ∀ Q K' G M₂ M₁ : ℝ,0≤Q→0≤K'→0≤G→0≤M₂→0≤M₁→
      (∀ i j,‖g i j‖≤Q)→(∀ i,∫ j,g i j ∂μ=0)→
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤K')→
      (∀ i : Phase,∫ j,‖g i j‖^2 ∂μ≤G^2)→
      (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M₂^2)→
      (∀ j : Phase,∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal M₁)→
      let V (i j k : Phase) := g (i.1,i.2+(lam/(N:ℝ))•A i k) j (U i k)
      let J : ℝ := shellJ B c
      let R := CF*G*Real.sqrt L*J*B^d/Real.sqrt N+CI*G*L*J*B^(1+d)+
        CS*L*J^2*B^(2*d)*M₂/N+Real.sqrt N*(CD*L*J^2*B^(2*d)*M₁/N)
      (∫ Z : Fin N→Phase,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
        ∂(Measure.pi fun _ : Fin N=>μ))≤720*R^2 := by
  let hb := h.toBaseProfile
  obtain ⟨LD,C,K,E,C₀,CD,hLD,hLD1,hC,hK,hE,hC₀,hCD,HD⟩ := mid_physical_common_majorant hα hα2 hd hdhalf hdα h hframe hχ
  obtain ⟨CF,hCF,LF,hLF,hLF1,HF⟩ := mid_impulse_second_row hα hα2 hb hframe
  obtain ⟨CI,hCI,LI,hLI,hLI1,HI⟩ := mid_impulse_first_row hα hα2 hb hframe
  obtain ⟨CS,hCS,LS,hLS,hLS1,HS⟩ := mid_impulse_product_rows hα hα2 hb hframe
  obtain ⟨Csup,hCs,Hsup⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  refine ⟨min LD (min LF (min LI LS)),C,K,CF,CI,CS,E*CD,by positivity,(min_le_left _ _).trans hLD1,hC,hK,hCF,hCI,hCS,by positivity,?_⟩
  intro s hs L hL hLL c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL lam hlam hlam1 w hw hwb g
  have hLLD : L≤LD := hLL.trans (min_le_left _ _)
  have hLLF : L≤LF := hLL.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLLI : L≤LI := hLL.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hLLS : L≤LS := hLL.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hL1 : L≤1 := hLLD.trans hLD1
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  let A := n2A α f χ B c ν L s Φ
  let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have H := (div_le_one hL).mpr hu.2; linarith,by have H := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  obtain ⟨hUm,_⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν w hw hwb
  obtain ⟨hMm,hM0,hM2,Hshift⟩ := HD s hs L hL hLLD c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL
  dsimp only
  intro hgd hgm hDgm Q K' G M₂ M₁ hQ hK' hG hM₂ hM₁ hgb hgc hDb hg hD2 hD1
  let δ (i k : Phase) := (lam/(N:ℝ))•A i k
  let A' (i k : Phase) := lam • A i k
  let V := midTranslatedDerivativeKernel g U δ
  let V₀ (i j k : Phase) := g i j (U i k)
  let Qsup := Q+2*L*c^(-α)
  have hQsup : 0≤Qsup := by unfold Qsup; positivity
  have hgb' (i j : Phase) : ‖g i j‖≤Qsup := (hgb i j).trans (by unfold Qsup; exact le_add_of_nonneg_right (by positivity))
  have hAb (i k : Phase) : ‖A i k‖≤Qsup := (Hsup s hs L hL hL1 c B ν hc hcB hν (fun u=>1-u/L) hmtri htri i k).1.trans (by unfold Qsup; exact le_add_of_nonneg_left hQ)
  have hUb (i k : Phase) : ‖U i k‖≤Qsup := (Hsup s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1.trans (by unfold Qsup; exact le_add_of_nonneg_left hQ)
  have hA'm : Measurable (Function.uncurry A') := (measurable_const (a:=lam)).smul hAm
  have hA'b (i k : Phase) : ‖A' i k‖≤Qsup := by unfold A'; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]; exact (mul_le_of_le_one_left (norm_nonneg _) hlam1).trans (hAb i k)
  have hδ : Measurable (Function.uncurry δ) := (measurable_const (a:= (lam/(N:ℝ)))).smul hAm
  let RF := CF*Real.sqrt L*(shellJ B c:ℝ)*B^d
  let RI := CI*L*(shellJ B c:ℝ)*B^(1+d)
  let RS := CS*L*(shellJ B c:ℝ)^2*B^(2*d)
  let RD := CD*L*(shellJ B c:ℝ)^2*B^(2*d)
  have hRF : 0≤RF := by unfold RF; positivity [hc.trans_le hcB]
  have hRI : 0≤RI := by unfold RI; positivity [hc.trans_le hcB]
  have hRS : 0≤RS := by unfold RS; positivity [hc.trans_le hcB]
  have hRD : 0≤RD := by unfold RD; positivity [hc.trans_le hcB]
  have hRFrow (i : Phase) : (∫ k,‖U i k‖^2 ∂μ)≤RF^2 := (HF s hs L hL hLLF c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ w hw hwb i).2.2.1
  obtain ⟨hmV,hVb,hjc,hF⟩ := mid_translated_derivative_full_moment (μ:=μ) g U δ hgm hUm hδ hG hRF hQsup hQsup hgb' hUb hgc hg hRFrow
  obtain ⟨hm₀,hV₀b,_,_⟩ := mid_translated_derivative_full_moment (μ:=μ) g U (fun _ _=>0) hgm hUm measurable_const hG hRF hQsup hQsup hgb' hUb hgc hg hRFrow
  have he₀ : midTranslatedDerivativeKernel g U (fun _ _=>0)=V₀ := by funext i j k; simp [midTranslatedDerivativeKernel,V₀]
  rw [he₀] at hm₀ hV₀b
  obtain ⟨hI,hK0⟩ := mid_direct_i_projection (μ:=μ) g U hgm hUm hQsup hG hRI hgb' hUb hg
    (fun k=>(HI s hs L hL hLLI c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ w hw hwb k).2.2.2)
    (fun i=>(HI s hs L hL hLLI c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ w hw hwb i).2.2.1)
    (fun i=>mid_impulse_center_exact hα.1 hb hframe hχ hs hL hL1 hc hcB hν w hw hwb i)
  have hrowI (k : Phase) : (∫ i,‖A' i k‖*‖U i k‖ ∂μ)≤RS := by
    have he (i : Phase) : ‖A' i k‖*‖U i k‖=lam*(‖A i k‖*‖U i k‖) := by unfold A'; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]; ring
    simp_rw [he,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (HS s hs L hL hLLS c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) w hmtri hw htri hwb k).2.2.2 hlam).trans (mul_le_of_le_one_left hRS hlam1)
  have hrowK (i : Phase) : (∫ k,‖A' i k‖*‖U i k‖ ∂μ)≤RS := by
    have he (k : Phase) : ‖A' i k‖*‖U i k‖=lam*(‖A i k‖*‖U i k‖) := by unfold A'; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]; ring
    simp_rw [he,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (HS s hs L hL hLLS c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) w hmtri hw htri hwb i).2.2.1 hlam).trans (mul_le_of_le_one_left hRS hlam1)
  obtain ⟨hSi,hSk⟩ := mid_shifted_difference_single_of_rows (μ:=μ) g A' U hgd hgm hA'm hUm hDgm hN hK' hM₂ hQsup hRS hDb hD2 hA'b hUb hrowI hrowK
  let M (q : Phase×Phase) := midCenteredMajorant α Φ s L B c d C₀ q.1 q.2
  obtain ⟨hMm,hM0,hM2,Hshift⟩ := HD s hs L hL hLLD c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL
  have hMrow (i : Phase) : ∫⁻ k,ENNReal.ofReal (M (i,k)^2) ∂μ≤ENNReal.ofReal RD := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hM2 i).1 (ae_of_all _ fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hM2 i).2
  have he (l : ℝ) (i k : Phase) : (l/(N:ℝ))•A' i k=((l*lam)/(N:ℝ))•A i k := by unfold A'; rw [smul_smul]; congr 1; ring
  have hlm (l : ℝ) (hl : l∈Icc (0:ℝ) 1) : l*lam∈Icc (0:ℝ) 1 := ⟨mul_nonneg hl.1 hlam,(mul_le_of_le_one_right hl.1 hlam1).trans hl.2⟩
  have hcost (l : ℝ) (hl : l∈Icc (0:ℝ) 1) (H' : Phase×Phase→ℝ≥0∞) (hH : Measurable H') :
      (∫⁻ q,H' ((q.1.1,q.1.2+(l/(N:ℝ))•A' q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A' q.1 q.2)) ∂(μ.prod μ))≤ENNReal.ofReal E*(∫⁻ q,H' q ∂(μ.prod μ)) := by
    simp_rw [he]; exact (Hshift (l*lam) (hlm l hl).1 (hlm l hl).2).2.1 H' hH
  have hmajor (l : ℝ) (hl : l∈Icc (0:ℝ) 1) (q : Phase×Phase) :
      ‖A' q.1 q.2‖*‖U q.1 q.2‖≤(M ((q.1.1,q.1.2+(l/(N:ℝ))•A' q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A' q.1 q.2)))^2 := by
    simp_rw [he]
    have hA := (Hshift (l*lam) (hlm l hl).1 (hlm l hl).2).2.2 (fun u=>1-u/L) htri q
    have hU := (Hshift (l*lam) (hlm l hl).1 (hlm l hl).2).2.2 w hwb q
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans ((mul_le_mul hA hU (norm_nonneg _) ((norm_nonneg _).trans hA)).trans_eq (by ring))
    unfold A'; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]
    exact mul_le_of_le_one_left (norm_nonneg _) hlam1
  have hJ := mid_shifted_difference_double_of_majorant (μ:=μ) g A' U hgd hgm hA'm hUm hDgm hN hK' hQsup hE.le hRD hM₁ hgb' hUb hDb hD1 M hMm (fun q=>hM0 q.1 q.2) hMrow hcost hmajor
  have he' (i k : Phase) : (N:ℝ)⁻¹•A' i k=δ i k := by unfold A' δ; rw [smul_smul,div_eq_mul_inv,mul_comm]
  simp_rw [he'] at hSi hSk hJ
  have hdiff : (fun i j k=>V i j k-V₀ i j k)=(fun i j k=>(g (i.1,i.2+δ i k) j-g i j) (U i k)) := by
    funext i j k; simp [V,V₀,midTranslatedDerivativeKernel]
  have H := mid_N4_projection_assembly hN V V₀ hmV hm₀ (by positivity : 0≤Qsup*Qsup)
    (mul_nonneg hG hRF) (mul_nonneg hRI hG) (by positivity : 0≤RS*M₂/N) (by positivity : 0≤E*RD*M₁/N)
    hVb hV₀b hjc hK0 hF hI (by rw [hdiff]; exact hSi) (by rw [hdiff]; exact hSk) (by rw [hdiff]; exact hJ)
  exact H.trans_eq (by unfold RF RI RS RD; ring)

end RieszChaos.ProofsB
