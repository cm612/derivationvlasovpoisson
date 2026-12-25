module

public import RieszChaos.ProofsB.Mid.MidN4ProjectionAssembly
public import RieszChaos.ProofsB.Mid.MidShellShiftedDoubleParam
public import RieszChaos.ProofsB.Mid.MidShellShiftedSingleParam
public import RieszChaos.ProofsB.Mid.MidShellTranslatedFull
public import RieszChaos.ProofsB.Mid.MidShellIProjection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Actual N4 triple-sum estimate for g evaluated at A/N and applied
to A or LU. All physical shift, kernel, measure, centering, and N2
row inputs are discharged. The three quantitative M3 rows G, M₂, M₁
remain explicit, as mandated by team ownership. -/
theorem mid_N4_shell_actual_param {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ L₀ C K CF CI CS CD : ℝ,0<h₀ ∧ 0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤CF ∧ 0≤CI ∧ 0≤CS ∧ 0≤CD ∧
      ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ → ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→
      ∀ c B ν : ℝ,0<c→c≤B→B≤L→4*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
      (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→C*L/(N:ℝ)≤1/4→
      ∀ lam : ℝ,0≤lam→lam≤1→∀ tri : Bool,
      let p := shlP T h α χ r f Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let A := n2A α f χ B c ν L s Φ
      let U := if tri then A else n2LU α f χ B c ν L s Φ
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
      ∀ K' G M₂ M₁ : ℝ,0≤K'→0≤G→0≤M₂→0≤M₁→
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤K')→
      (∀ i : Phase,∫ j,‖g i j‖^2 ∂μ≤G^2)→
      (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M₂^2)→
      (∀ j : Phase,∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal M₁)→
      let V (i j k : Phase) := g (i.1,i.2+(lam/(N:ℝ))•A i k) j (U i k)
      let J : ℝ := shellJ B c
      let R := CF*G*Real.sqrt L*J*B^d/Real.sqrt N+CI*(J+1)*L^2*B^d*Real.sqrt h*r^d+
        CS*L*J^2*B^(2*d)*M₂/N+Real.sqrt N*(CD*L*J^2*B^(2*d)*M₁/N)
      (∫ Z : Fin N→Phase,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
        ∂(Measure.pi fun _ : Fin N=>μ))≤720*R^2 := by
  let hb := hbase.toBaseProfile
  obtain ⟨hF0,hhF0,CF,hCF,LF,hLF,hLF1,HF⟩ := mid_shell_translated_full hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨hI0,hhI0,CI,hCI,HI⟩ := mid_shell_i_projection hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨CS,hCS,LS,hLS,hLS1,HS⟩ := mid_shell_shifted_single_param hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨LD,C,K,CD,hLD,hLD1,hC,hK,hCD,HD⟩ := mid_shell_shifted_double_param hα hα2 hd hdhalf hdα hbase hframe hχ
  obtain ⟨hC0,hhC0,HC⟩ := mid_shell_projection_center hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨Ksup,hKsup,Hsup⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  refine ⟨min 1 (min hF0 (min hI0 hC0)),min LD (min LF LS),C,K,CF,CI,CS,CD,by positivity,by positivity,
    (min_le_left _ _).trans hLD1,hC,hK,hCF,hCI,hCS,hCD,?_⟩
  intro r h hr hrh hhh s hs L hL hLL c B ν hc hcB hBL hB4 hν hν1 N hN hsmall hsmallL lam hlam hlam1 tri
  have hh : 0<h := hr.trans_le hrh
  have hh1 : h≤1 := hhh.trans (min_le_left _ _)
  have hhF : h≤hF0 := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhI : h≤hI0 := hhh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhC : h≤hC0 := hhh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hLLD : L≤LD := hLL.trans (min_le_left _ _)
  have hLLF : L≤LF := hLL.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLLS : L≤LS := hLL.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 : L≤1 := hLLD.trans hLD1
  have hB2 : 2*B≤1 := by linarith [hc.trans_le hcB]
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  let A := n2A α f χ B c ν L s Φ
  let w (u : ℝ) := if tri then 1-u/L else 1
  let U' (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
  have hw : Measurable w := by cases tri <;> simp [w]; exact measurable_const.sub (measurable_id.div_const _)
  have hwb (u : ℝ) (hu : u∈Icc 0 L) : |w u|≤1 := by
    cases tri
    · simp [w]
    · change |1-u/L|≤1
      rw [abs_le]
      exact ⟨by have H := (div_le_one hL).mpr hu.2; linarith,by have H := div_nonneg hu.1 hL.le; linarith⟩
  have hUeq : U'=(if tri then A else n2LU α f χ B c ν L s Φ) := by
    cases tri <;> funext i k <;> simp [U',w,A,n2A,n2LU]
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc (hc.trans_le hcB) hν
  let δ (i k : Phase) := (lam/(N:ℝ)) • A i k
  have hδ : Measurable (Function.uncurry δ) := by
    change Measurable (fun q : Phase×Phase=>(lam/(N:ℝ)) • A q.1 q.2)
    exact (measurable_const (a:= (lam/(N:ℝ)))).smul hAm
  obtain ⟨Cp,hCp,HP⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,_,hgb⟩ := HP s hs h hh hh1
  have hk₀ := (HC r h hr hrh hhC s hs L hL hL1 c B ν hc hcB hν w hw hwb).2
  have hi₀ := HI r h hr hrh hhI s hs L hL hL1 c B ν hc hcB hBL hB2 hν hν1
  dsimp only
  generalize he : shlP T h α χ r f Φ s = p at *
  intro hgd hDgm K' G M₂ M₁ hK' hG hM₂ hM₁ hDb hg hD2 hD1
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let V := midTranslatedDerivativeKernel g U' δ
  let V₀ := midTranslatedDerivativeKernel g U' (fun _ _=>0)
  have hfull := HF r h hr hrh hhF s hs L hL hLLF c B ν hc hcB hB4 hν w hw hwb δ hδ G hG
  rw [he] at hfull
  obtain ⟨hVm,hjc,hVfull⟩ := hfull hg
  have hfull₀ := HF r h hr hrh hhF s hs L hL hLLF c B ν hc hcB hB4 hν w hw hwb (fun _ _=>0) measurable_const G hG
  rw [he] at hfull₀
  obtain ⟨hV₀m,_,_⟩ := hfull₀ hg
  have hI : (∫ q : Phase×Phase,midProjI μ V₀ q.1 q.2^2 ∂(μ.prod μ))≤(CI*(shellJ B c+1 : ℕ)*L^2*B^d*Real.sqrt h*r^d)^2 := by
    have he₀ : V₀=(fun i j k=>g i j (U' i k)) := by funext i j k; simp [V₀,midTranslatedDerivativeKernel]
    rw [he₀,hUeq]
    cases tri
    · exact hi₀.2
    · exact hi₀.1
  have hkzero (i j : Phase) : midProjK μ V₀ i j=0 := by
    unfold midProjK V₀ midTranslatedDerivativeKernel
    simp only [add_zero,Prod.mk.eta]
    exact hk₀ i j
  have hS := HS r h hr hh hh1 s hs L hL hLLS c B ν hc hcB hB4 hν w hw hwb N hN lam hlam hlam1
  rw [he] at hS
  have hD := HD r h hr hh hh1 s hs L hL hLLD c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL lam hlam hlam1 w hw hwb
  rw [he] at hD
  obtain ⟨hSi,hSk⟩ := hS hgd hDgm K' M₂ hK' hM₂ hDb hD2
  have hDj := hD hgd hDgm K' M₁ hK' hM₁ hDb hD1
  have hdiff : (fun i j k=>V i j k-V₀ i j k)=(fun i j k=>(g (i.1,i.2+δ i k) j-g i j) (U' i k)) := by
    funext i j k
    simp [V,V₀,midTranslatedDerivativeKernel]
  let Q := Cp*h*(2*L*c^(-α))
  have hQ : 0≤Q := by unfold Q; positivity
  have hv (i j k : Phase) : |V i j k|≤Q := by
    rw [←Real.norm_eq_abs]
    exact ((g (i.1,i.2+δ i k) j).le_opNorm (U' i k)).trans (mul_le_mul (hgb _ j) (Hsup s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1 (norm_nonneg _) (by positivity))
  have hv₀ (i j k : Phase) : |V₀ i j k|≤Q := by
    rw [←Real.norm_eq_abs]
    exact ((g (i.1,i.2+0) j).le_opNorm (U' i k)).trans (mul_le_mul (hgb _ j) (Hsup s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1 (norm_nonneg _) (by positivity))
  have H := mid_N4_projection_assembly hN V V₀ hVm hV₀m hQ
    (by positivity [hc.trans_le hcB] : 0≤CF*G*Real.sqrt L*(shellJ B c:ℝ)*B^d)
    (by positivity [hc.trans_le hcB] : 0≤CI*(shellJ B c+1:ℕ)*L^2*B^d*Real.sqrt h*r^d)
    (by positivity [hc.trans_le hcB] : 0≤CS*L*(shellJ B c:ℝ)^2*B^(2*d)*M₂/N)
    (by positivity [hc.trans_le hcB] : 0≤CD*L*(shellJ B c:ℝ)^2*B^(2*d)*M₁/N)
    hv hv₀ hjc hkzero hVfull hI (by rw [hdiff]; exact hSi) (by rw [hdiff]; exact hSk) (by rw [hdiff]; exact hDj)
  have heJ : (↑(shellJ B c+1:ℕ):ℝ)=(shellJ B c:ℝ)+1 := by norm_num
  rw [heJ] at H
  rw [←hUeq]
  exact H

end RieszChaos.ProofsB
