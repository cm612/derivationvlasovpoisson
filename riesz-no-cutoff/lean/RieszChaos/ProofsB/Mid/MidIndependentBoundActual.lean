module
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Mid.MidIndependentHintActual
public import RieszChaos.ProofsB.Mid.MidIndependentOuterActual
public import RieszChaos.ProofsB.Mid.MidPhysicalSmallMeas
public import RieszChaos.ProofsB.Mid.MidForceTripleMeas
public import RieszChaos.ProofsB.Mid.MidL1Assembly
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 500000
/-- Generic conversion of the exact marked pair extended bound. -/
theorem mid_pair_real_of_extended {X : Type} [MeasurableSpace X] {μ : Measure X}
    (V : X → ℝ) (hV : Measurable V) {CE D W : ℝ} (hCE : 0 ≤ CE) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (H : (∫⁻ X,ENNReal.ofReal |V X| ∂μ) ≤ ENNReal.ofReal W+2*ENNReal.ofReal CE*ENNReal.ofReal D) :
    Integrable V μ ∧ (∫ X,|V X| ∂μ) ≤ W+2*CE*D := by
  have H' : (∫⁻ X,ENNReal.ofReal |V X| ∂μ) ≤ ENNReal.ofReal (W+2*CE*D) := H.trans_eq (by
    rw [ENNReal.ofReal_add hW (by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ 2*CE),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num)
  exact mid_integrable_L1_of_bound V hV.aestronglyMeasurable (by positivity) H'

/-- Real first norm of the physical marked pair after converting the
two extended M3 rows. -/
theorem mid_independent_pair_real {α T h r d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ} (hα : IsRieszExponent α) (hb : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) (hr : 0<r) (hh : 0<h) (hh1 : h  ≤  1)
    (hs : s∈Icc 0 T) (hN : 0<N) {CE D W : ℝ} (hCE : 0  ≤  CE) (hD : 0  ≤  D) (hW : 0  ≤  W)
    (HE : ∀ x : Pos,‖rieszField α f s x‖  ≤  CE)
    (hDr : ∀ i,∫⁻ j,ENNReal.ofReal (shlGrad T h α χ r f Φ s i j) ∂(vlasovMeasure f s)  ≤  ENNReal.ofReal D)
    (hWr : ∀ i,∀ ζ : Pos,∫⁻ j,ENNReal.ofReal (shlGrad T h α χ r f Φ s i j*‖rieszKernel α (position j-ζ)‖) ∂(vlasovMeasure f s)  ≤  ENNReal.ofReal W) :
    let p := shlP T h α χ r f Φ s
    let g := midPrimitiveG p
    let E (i : Phase) := rieszField α f s (position i)
    let K (i k : Phase) := rieszKernel α (position i-position k)
    let Bp := midOrderedPair (N:=N) g (fun i j=>K i j-2•E i)
    Integrable Bp (productLaw f s N) ∧ (∫ X,|Bp X| ∂(productLaw f s N))  ≤  W+2*CE*D := by
  intro p g E K Bp
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  let law := productLaw f s N
  obtain ⟨Cg,hCg,HG⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HG s hs h hh hh1
  have hgm' : Measurable (Function.uncurry g) := hgm
  have hDr' : ∀ i,∫⁻ j,ENNReal.ofReal (shlGrad T h α χ r f Φ s i j) ∂μ   ≤   ENNReal.ofReal ((D/(h^2*r^d))*h^2*r^d) := by
    intro i
    rw [show D/(h^2*r^d)*h^2*r^d=D by field_simp [hh.ne',ne_of_gt (Real.rpow_pos_of_pos hr d)]]
    exact hDr i
  have hWr' : ∀ i,∀ ζ : Pos,∫⁻ j,ENNReal.ofReal (shlGrad T h α χ r f Φ s i j*‖rieszKernel α (position j-ζ)‖) ∂μ   ≤   ENNReal.ofReal ((W/r^d)*r^d) := by
    intro i ζ
    rw [div_mul_cancel₀ W (ne_of_gt (Real.rpow_pos_of_pos hr d))]
    exact hWr i ζ
  have HBp := mid_independent_pair_actual (N:=N) (d:=d) hα hb hframe hχ hr hh hh1 hs (Nat.one_le_iff_ne_zero.mpr hN.ne')
    hCE HE hDr' hWr'
  rw [show D/(h^2*r^d)*h^2*r^d=D by field_simp [hh.ne',ne_of_gt (Real.rpow_pos_of_pos hr d)],div_mul_cancel₀ W (ne_of_gt (Real.rpow_pos_of_pos hr d))] at HBp
  have hKm : Measurable (Function.uncurry K) := (indd_kernel_meas α).comp (measurable_fst.fst.sub measurable_snd.fst)
  have hEm : Measurable E := (ind_field_continuous hb hs').measurable.comp measurable_fst
  let U (i j : Phase) := K i j-2•E i
  have hU : Measurable (Function.uncurry U) := hKm.sub ((measurable_const (a:=(2:ℕ))).smul (hEm.comp measurable_fst))
  have hBpm : Measurable Bp := mid_ordered_pair_measurable (N:=N) g U hgm' hU
  exact mid_pair_real_of_extended Bp hBpm hCE hD hW HBp

/-- Real first norm of the physical centered soft outer term. -/
theorem mid_independent_outer_real {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hα2 : α  ≤  2) (hd : 0  ≤  d) (hdhalf : d<1/2) (hdα : d  ≤  2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ C₂ C₃ : ℝ,0<h₀ ∧ 0  ≤  C₂ ∧ 0  ≤  C₃ ∧ ∀ r h : ℝ,0<r → r  ≤  h → h  ≤  h₀ → ∀ s∈Icc 0 T,∀ B : ℝ,0<B → B  ≤  1 → ∀ N : ℕ,0<N →
    let p := shlP T h α χ r f Φ s
    let g := midPrimitiveG p
    let U₀ (i k : Phase) := regularisedKernel α χ B (i.1-k.1)
    let μ := vlasovMeasure f s
    let ctr (U : Phase → Phase → Pos) (i k : Phase) := U i k-∫ y,U i y ∂μ
    let V₀ := midForceTriple (N:=N) g (ctr U₀)
    ∀ G : ℝ,0  ≤  G → (∀ i,∫ j,‖g i j‖^2 ∂μ  ≤  G^2) →
    Integrable V₀ (productLaw f s N) ∧ (∫ X,|V₀ X| ∂(productLaw f s N))  ≤  Real.sqrt 240*(C₂*Real.sqrt h*r^d+G*C₃*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ)) := by
  obtain ⟨h₂,C₂,C₃,hh₂,hC₂,hC₃,H2⟩ := mid_independent_outer_actual hα hα2 hd hdhalf hdα hb hframe hχ
  refine ⟨min 1 h₂,C₂,C₃,by positivity,hC₂,hC₃,?_⟩
  intro r h hr hrh hh₀ s hs B hB hB1 N hN p g U₀ μ ctr V₀ G hG hGr
  have hh : 0<h := hr.trans_le hrh
  have hh1 : h  ≤  1 := hh₀.trans (min_le_left _ _)
  have hh₂' : h  ≤  h₂ := hh₀.trans (min_le_right _ _)
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let law := productLaw f s N
  haveI : IsProbabilityMeasure law := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  obtain ⟨Cg,hCg,HG⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HG s hs h hh hh1
  have hgm' : Measurable (Function.uncurry g) := hgm
  have hgb' (i j : Phase) : ‖g i j‖  ≤  Cg*h := hgb i j
  obtain ⟨_,_,_,_,HR⟩ := mid_soft_outer_centered_rows hα hd hdhalf hdα hb hframe hχ
  obtain ⟨hU0m,hU0b,_,_,_,_⟩ := HR s hs' B hB hB1
  obtain ⟨hV₀,hV₀2⟩ := mid_force_triple_integrable (μ:=law) g (ctr U₀) hgm' hU0m (by positivity : 0   ≤   Cg*h) (by positivity : 0   ≤   2*B^(-2+d)) hgb' hU0b
  have hV₀m := mid_force_triple_measurable (N:=N) g (ctr U₀) hgm' hU0m
  have HV₀ := H2 r h hr hrh hh₂' s hs B hB hB1 N (Nat.one_le_iff_ne_zero.mpr hN.ne') G hG hGr
  have HV₀' : (∫ X,V₀ X^2 ∂law)   ≤   240*(C₂*Real.sqrt h*r^d+G*C₃*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ))^2 := HV₀
  have HV₀1 : (∫ X,|V₀ X| ∂law)   ≤   Real.sqrt 240*(C₂*Real.sqrt h*r^d+G*C₃*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ)) := by
    refine (mid_real_L1_le_L2 V₀ hV₀m.aestronglyMeasurable hV₀2).2.trans ((Real.sqrt_le_sqrt HV₀').trans_eq ?_)
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]
  exact ⟨hV₀,HV₀1⟩

/-- Real first norms of both physical centered small pieces. -/
theorem mid_independent_small_real {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hα2 : α  ≤  2) (hd : 0  ≤  d) (hdα : d  ≤  2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C₄ C₅ : ℝ,0  ≤  C₄ ∧ 0  ≤  C₅ ∧ ∀ s∈Icc 0 T,∀ c B ν : ℝ,0<c → c  ≤  B → B  ≤  1 → 0<ν → ∀ N : ℕ,0<N →
    let μ := vlasovMeasure f s
    let U₁ (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U₂ (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    let ctr (U : Phase → Phase → Pos) (i k : Phase) := U i k-∫ y,U i y ∂μ
    ∀ g : Phase → Phase → (Pos →L[ℝ]ℝ),Measurable (Function.uncurry g) → ∀ D : ℝ,0  ≤  D →
    (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ  ≤  ENNReal.ofReal D) →
    let V₁ := midForceTriple (N:=N) g (ctr U₁)
    let V₂ := midForceTriple (N:=N) g (ctr U₂)
    Integrable V₁ (productLaw f s N) ∧ Integrable V₂ (productLaw f s N) ∧
    (∫ X,|V₁ X| ∂(productLaw f s N))  ≤  2*(N:ℝ)*D*(C₄*c^(1+d)) ∧
    (∫ X,|V₂ X| ∂(productLaw f s N))  ≤  2*(N:ℝ)*D*(C₅*(shellJ B (c/2):ℝ)*ν^3*B^(1+d)) := by
  obtain ⟨C₄,C₅,hC₄,hC₅,H3⟩ := mid_independent_small_actual hα hα2 hd hdα hb hframe hχ
  refine ⟨C₄,C₅,hC₄,hC₅,?_⟩
  intro s hs c B ν hc hcB hB1 hν N hN μ U₁ U₂ ctr g hgm' D hD hDr V₁ V₂
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let law := productLaw f s N
  have hB : 0<B := hc.trans_le hcB
  obtain ⟨_,_,hU1m,hU2m⟩ := mid_physical_small_measurable hα hα2 hb hframe hχ hc hcB hB1 hν hs'
  obtain ⟨HV₁,HV₂⟩ := H3 s hs' c B ν hc hcB hB1 hν N hN g hgm' (ENNReal.ofReal D) hDr
  have HV₁' : (∫⁻ X,ENNReal.ofReal |V₁ X| ∂law)   ≤   ENNReal.ofReal (2*(N:ℝ)*D*(C₄*c^(1+d))) := HV₁.trans_eq (by
    rw [ENNReal.ofReal_mul (show 0  ≤  (2:ℝ)*(N:ℝ)*D by positivity),ENNReal.ofReal_mul (show 0  ≤  (2:ℝ)*(N:ℝ) by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)  ≤  2),ENNReal.ofReal_natCast]; norm_num)
  have HV₂' : (∫⁻ X,ENNReal.ofReal |V₂ X| ∂law)   ≤   ENNReal.ofReal (2*(N:ℝ)*D*(C₅*(shellJ B (c/2):ℝ)*ν^3*B^(1+d))) := HV₂.trans_eq (by
    rw [ENNReal.ofReal_mul (show 0  ≤  (2:ℝ)*(N:ℝ)*D by positivity),ENNReal.ofReal_mul (show 0  ≤  (2:ℝ)*(N:ℝ) by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ)  ≤  2),ENNReal.ofReal_natCast]; norm_num)
  obtain ⟨hV₁,HV₁1⟩ := mid_integrable_L1_of_bound V₁ (mid_force_triple_measurable (N:=N) g (ctr U₁) hgm' hU1m).aestronglyMeasurable (by positivity) HV₁'
  obtain ⟨hV₂,HV₂1⟩ := mid_integrable_L1_of_bound V₂ (mid_force_triple_measurable (N:=N) g (ctr U₂) hgm' hU2m).aestronglyMeasurable (by positivity) HV₂'
  exact ⟨hV₁,hV₂,HV₁1,HV₂1⟩

/-- Complete fixed-scale independent residual estimate. The only
quantitative inputs are the actual M3 ordinary and weighted first
rows and second row. Exact soft transitions and centering are used. -/
theorem mid_independent_bound_actual {α T d : ℝ} {f : ℝ  →  Phase  →  ℝ} {Φ : ℝ  →  ℝ  →  Phase  →  Phase}
    (hα : IsRieszExponent α) (hα2 : α   ≤   2) (hd : 0   ≤   d) (hdhalf : d<1/2) (hdα : d   ≤   2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ  →  ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ C : ℝ,0<h₀ ∧ 0   ≤   C ∧ ∀ r h : ℝ,0<r  →  r   ≤   h  →  h   ≤   h₀  →  ∀ s∈Icc 0 T,
    ∀ c B ν : ℝ,0<c  →  c   ≤   B  →  B   ≤   1  →  0<ν  →  ∀ N : ℕ,0<N  →
    ∀ S : ℝ   →   Config N   →   Config N,IsRieszParticleFlow α S  →
    let p := shlP T h α χ r f Φ s
    let g := midPrimitiveG p
    let R := centredKernel α f χ B c ν Φ s s
    let μ := vlasovMeasure f s
    ∀ D G W : ℝ,0   ≤   D  →  0   ≤   G  →  0   ≤   W  →
    (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ   ≤   ENNReal.ofReal D)  →
    (∀ i,∫ j,‖g i j‖^2 ∂μ   ≤   G^2)  →
    (∀ i,∀ ζ : Pos,∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel α (position j-ζ)‖) ∂μ   ≤   ENNReal.ofReal W)  →
    configL1Norm f s (fun X=>particleTransportDerivative T S (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ) s X+
      pairKernelAverage (shellSymmetrisedKernel α χ r f s) X-midRetainedTerm p R X)   ≤
      C*(h^(-(1:ℝ)/2)*r^d+W+D+Real.sqrt h*r^d+G*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ)+
        (N:ℝ)*D*(c^(1+d)+(shellJ B (c/2):ℝ)*ν^3*B^(1+d))) := by
  obtain ⟨h₁,C₁,hh₁,hC₁,H1⟩ := mid_independent_hint_actual hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨h₂,C₂,C₃,hh₂,hC₂,hC₃,H2⟩ := mid_independent_outer_real hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨C₄,C₅,hC₄,hC₅,H3⟩ := mid_independent_small_real hα hα2 hd hdα hb hframe hχ
  obtain ⟨CE,hCE,HE⟩ := inddb_field_unif hα hb hframe
  let C := C₁+1+2*CE+Real.sqrt 240*(C₂+C₃)+2*C₄+2*C₅
  have hC : 0   ≤   C := by unfold C; positivity
  refine ⟨min 1 (min h₁ h₂),C,by positivity,hC,?_⟩
  intro r h hr hrh hh₀ s hs c B ν hc hcB hB1 hν N hN S hS p g R μ D G W hD hG hW hDr hGr hWr
  have hh : 0<h := hr.trans_le hrh
  have hh1 : h   ≤   1 := hh₀.trans (min_le_left _ _)
  have hh₂' : h   ≤   h₂ := hh₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh₁' : h   ≤   h₁ := hh₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let law := productLaw f s N
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  haveI : IsProbabilityMeasure law := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  let E (i : Phase) := rieszField α f s (position i)
  let K (i k : Phase) := rieszKernel α (position i-position k)
  let U₀ (i k : Phase) := regularisedKernel α χ B (i.1-k.1)
  let U₁ (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
  let U₂ (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
  let ctr (U : Phase  →  Phase  →  Pos) (i k : Phase) := U i k-∫ y,U i y ∂μ
  let A (X : Config N) := pairKernelAverage (fun i j=>h⁻¹*shlHint T h α χ r f Φ s i j) X
  let Bp := midOrderedPair (N:=N) g (fun i j=>K i j-2•E i)
  let V₀ := midForceTriple (N:=N) g (ctr U₀)
  let V₁ := midForceTriple (N:=N) g (ctr U₁)
  let V₂ := midForceTriple (N:=N) g (ctr U₂)
  let V (X : Config N) := particleTransportDerivative T S (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ) s X+
      pairKernelAverage (shellSymmetrisedKernel α χ r f s) X-midRetainedTerm p R X
  obtain ⟨hA,HA⟩ := H1 r h hr hrh hh₁' s hs N
  obtain ⟨Cg,hCg,HG⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HG s hs h hh hh1
  have hgm' : Measurable (Function.uncurry g) := hgm
  have hgb' (i j : Phase) : ‖g i j‖   ≤   Cg*h := hgb i j
  obtain ⟨hBp,HBp1⟩ := mid_independent_pair_real (N:=N) (d:=d) hα hb hframe hχ hr hh hh1 hs hN hCE hD hW (HE s hs') hDr hWr
  obtain ⟨hV₀,HV₀1⟩ := H2 r h hr hrh hh₂' s hs B (hc.trans_le hcB) hB1 N hN G hG hGr
  obtain ⟨hV₁,hV₂,HV₁1,HV₂1⟩ := H3 s hs c B ν hc hcB hB1 hν N hN g hgm' D hD hDr
  have he : ∀ᵐ X ∂law,V X=A X+Bp X+V₀ X+V₁ X+V₂ X := mid_independent_five_identity hα hα2 hb hframe hχ hr hh hc hcB hB1 hν hS hs
  have H := (mid_L1_five V A Bp V₀ V₁ V₂ hA hBp hV₀ hV₁ hV₂ he).2
  change (∫ X,|V X| ∂law)   ≤   _
  refine H.trans ((add_le_add (add_le_add (add_le_add (add_le_add HA HBp1) HV₀1) HV₁1) HV₂1).trans ?_)
  have hB : 0<B := hc.trans_le hcB
  have h0 : 0  ≤  h^(-(1:ℝ)/2)*r^d := by positivity
  have h1 : 0  ≤  Real.sqrt h*r^d := by positivity
  have h2 : 0  ≤  G*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ) := by positivity
  have h3 : 0  ≤  (N:ℝ)*D*c^(1+d) := by positivity
  have h4 : 0  ≤  (N:ℝ)*D*((shellJ B (c/2):ℝ)*ν^3*B^(1+d)) := by positivity
  have hPC : 0  ≤  Real.sqrt 240*C₂ := by positivity
  have hPD : 0  ≤  Real.sqrt 240*C₃ := by positivity
  have c1 : C₁  ≤  C := by unfold C; nlinarith [hPC,hPD]
  have c2 : 1  ≤  C := by unfold C; nlinarith [hPC,hPD]
  have c3 : 2*CE  ≤  C := by unfold C; nlinarith [hPC,hPD]
  have c4 : Real.sqrt 240*C₂  ≤  C := by unfold C; nlinarith [hPC,hPD]
  have c5 : Real.sqrt 240*C₃  ≤  C := by unfold C; nlinarith [hPC,hPD]
  have c6 : 2*C₄  ≤  C := by unfold C; nlinarith [hPC,hPD]
  have c7 : 2*C₅  ≤  C := by unfold C; nlinarith [hPC,hPD]
  calc
    _ = C₁*(h^(-(1:ℝ)/2)*r^d)+1*W+2*CE*D+(Real.sqrt 240*C₂)*(Real.sqrt h*r^d)+
      (Real.sqrt 240*C₃)*(G*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ))+(2*C₄)*((N:ℝ)*D*c^(1+d))+
      (2*C₅)*((N:ℝ)*D*((shellJ B (c/2):ℝ)*ν^3*B^(1+d))) := by ring
    _  ≤  C*(h^(-(1:ℝ)/2)*r^d)+C*W+C*D+C*(Real.sqrt h*r^d)+C*(G*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ))+
      C*((N:ℝ)*D*c^(1+d))+C*((N:ℝ)*D*((shellJ B (c/2):ℝ)*ν^3*B^(1+d))) :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right c1 h0) (mul_le_mul_of_nonneg_right c2 hW)) (mul_le_mul_of_nonneg_right c3 hD))
        (mul_le_mul_of_nonneg_right c4 h1)) (mul_le_mul_of_nonneg_right c5 h2)) (mul_le_mul_of_nonneg_right c6 h3)) (mul_le_mul_of_nonneg_right c7 h4)
    _ = _ := by ring
end RieszChaos.ProofsB
