module

public import RieszChaos.ProofsB.InfoData.VariantEncounterFlow
public import RieszChaos.ProofsB.InfoData.VariantEncounterGain
public import RieszChaos.ProofsB.InfoGram.OscillatoryScore

/-! # Quantitative oscillatory encounter for the exact pulled-back kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set CoulombCutoff
open scoped InnerProductSpace RealInnerProductSpace

/-- Standard score and field estimates suffice to transfer the normalized
model to the exact Vlasov kernel. The global score estimate is explicit
so the construction of the oscillatory solution is not used here. -/
theorem w1_variant_encounter_kernel_uniform :
    ∃ θ c₁ : ℝ, 0 < θ ∧ θ < 1/100 ∧ 0 < c₁ ∧ c₁ < 1 ∧
    ∀ {α ρ T : ℝ} {χ : ℝ→ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
      (hχ : VariantTailCutoff χ) (hα : 7/4≤α ∧ α≤2) (hρ : 0≤ρ)
      (hnear : 2-α≤1/(24576*4))
      (hΦ : IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ f)) Φ)
      (hsc : Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2))
      (hEc : Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ f p.1 p.2))
      (L CE E δv δx t σ r : ℝ) (hL : 0 < L) (hCE₀ : 0 ≤ CE) (hE : 0 ≤ E)
      (ht : 0 < t) (htT : t ≤ T) (hσ : σ ∈ Icc (t/4) (3*t/4))
      (hr : 0 < r) (hcut : 2*ρ≤r/4) (hrℓ : r ≤ c₁*(t/4)) (hδθ : δx ≤ θ)
      (hgeom : 2*δv+2*CE*t ≤ θ) (hsmall : 2*E+2*L*(CE*t+δv) ≤ θ)
      (herr : 2*(1+E)*CE*t ≤ (1/128)*r^(1-α))
      (hCE : ∀ s ∈ fixedTimeInterval T, ∀ x : Pos, ‖variantRieszField α ρ χ f s x‖ ≤ CE)
      (e₁ e v v' : Pos) (he₁ : ‖e₁‖ = 1) (he : ‖e‖ = 1)
      (hort : (inner ℝ (e) (v-v')) = 0) (hw : 1 ≤ ‖v-v'‖) (hw' : ‖v-v'‖ ≤ 4)
      (haxis : 3/4 ≤ (inner ℝ (e₁) (e)))
      (hv₀ : 3/4 ≤ Real.cos (L*v 0)) (hv'₀ : Real.cos (L*v' 0) ≤ -3/4)
      (hscore : ∀ s ∈ fixedTimeInterval T, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • e₁‖ ≤ E)
      (z z' : Phase)
      (hv : ‖(Φ σ 0 z).2-v‖ ≤ δv) (hv' : ‖(Φ σ 0 z').2-v'‖ ≤ δv)
      (hY : ‖(Φ σ 0 z).1-(Φ σ 0 z').1-r • e‖ ≤ δx*r),
      (L/128)*r^(1-α) ≤ (∫ s in (0:ℝ)..t, bKernel (w1VariantPulledKernel α ρ χ f Φ) s z z') ∧
      (∀ s ∈ Icc 0 t, (r+|s-σ|)/4 ≤ ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
      ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖ ≤ 2*r := by
  obtain ⟨θ,c₁,hθ,hθ₁,hc₁,hc₁₁,H⟩ := w1_variant_encounter_gain 4 (by norm_num)
  refine ⟨θ,c₁,hθ,hθ₁,hc₁,hc₁₁,?_⟩
  intro α ρ T χ f Φ hχ hα hρ hnear hΦ hsc hEc L CE E δv δx t σ r hL hCE₀ hE ht htT hσ hr hcut hrℓ hδθ hgeom hsmall herr hCE
    e₁ e v v' he₁ he hort hw hw' haxis hv₀ hv'₀ hscore z z' hv hv' hY
  let I := Icc (-σ) (t-σ)
  let V (u : ℝ) (q : Phase) := velocityScore f u (Φ u 0 q)
  let Y (u : ℝ) := (Φ (u+σ) 0 z).1-(Φ (u+σ) 0 z').1
  let A (u : ℝ) := L⁻¹ • V (u+σ) z - L⁻¹ • V (u+σ) z'
  let A₀ := (Real.cos (L*v 0)-Real.cos (L*v' 0)) • e₁
  have hσI : σ ∈ Icc 0 t := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hsub : Icc (0:ℝ) t ⊆ fixedTimeInterval T := Icc_subset_Icc_right (by linarith)
  have hmap : MapsTo (fun u : ℝ => u+σ) I (Icc 0 t) :=
    fun u hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hcl (u : ℝ) (hu : u ∈ I) :=
    w1_variant_encounter_flow_two_tolerances hΦ hCE₀ hCE htT hσI hr.le hδθ hgeom z z' v v' e hv hv' hY
      (u+σ) (hmap hu)
  have hYm (u : ℝ) (hu : u ∈ I) : ‖Y u-(r • e+u • (v-v'))‖ ≤ θ*(r+|u|) := by
    simpa only [add_sub_cancel_right] using (hcl u hu).1
  have hosc (u : ℝ) (hu : u ∈ I) :=
    infoGram_oscillatory_score L (CE*t+δv) E (v 0) (v' 0) ((Φ (u+σ) 0 z).2 0)
      ((Φ (u+σ) 0 z').2 0) e₁ e (L⁻¹ • V (u+σ) z) (L⁻¹ • V (u+σ) z')
      hL.le he₁ haxis hv₀ hv'₀ (hcl u hu).2.1 (hcl u hu).2.2
      (hscore _ (hsub (hmap hu)) _) (hscore _ (hsub (hmap hu)) _)
  have h0 : 0 ∈ I := ⟨by linarith [hσI.1],by linarith [hσI.2]⟩
  have hA₀ : 1 ≤ (inner ℝ (A₀) (e)) ∧ ‖A₀‖ ≤ 2 := ⟨(hosc 0 h0).1,(hosc 0 h0).2.1⟩
  have hAm (u : ℝ) (hu : u ∈ I) : ‖A u-A₀‖ ≤ θ := (hosc u hu).2.2.trans hsmall
  have hpath (q : Phase) : Continuous (fun s=>Φ s 0 q) := continuous_iff_continuousAt.mpr (fun s=>(hΦ.deriv 0 q s).continuousAt)
  have hV (q : Phase) : Continuous (fun s=>V s q) :=
    hsc.comp (continuous_id.prodMk (hpath q))
  have hfield (q : Phase) : Continuous (fun s=>variantRieszField α ρ χ f s (Φ s 0 q).1) :=
    hEc.comp (continuous_id.prodMk (hpath q).fst)
  have hYc : ContinuousOn Y I := by
    refine ContinuousOn.comp (g := fun s => (Φ s 0 z).1-(Φ s 0 z').1) ?_
      (by fun_prop : ContinuousOn (fun u : ℝ => u+σ) I) hmap
    exact ((hpath z).fst.sub (hpath z').fst).continuousOn
  have hAc : ContinuousOn A I := by
    refine ContinuousOn.comp (g := fun s => L⁻¹ • V s z-L⁻¹ • V s z') ?_
      (by fun_prop : ContinuousOn (fun u : ℝ => u+σ) I) hmap
    have hc (q : Phase) : ContinuousOn (fun s => L⁻¹ • V s q) (Icc (0:ℝ) t) := by
      change ContinuousOn ((fun _ : ℝ => L⁻¹) • fun s => velocityScore f s (Φ s 0 q)) _
      exact continuousOn_const.smul (hV q).continuousOn
    exact (hc z).sub (hc z')
  obtain ⟨hgain,hYgeom⟩ := H α ρ χ hχ hα hρ hnear A₀ e (v-v') r σ (t-σ) (t/4) A Y he hort hw hw'
    hA₀.1 hA₀.2 hr (by linarith) hrℓ hσ.1 (by linarith [hσ.2]) hcut hAc hYc hAm hYm
  have hKc : ContinuousOn (fun s=>variantKernel α ρ χ (Y s)) I := by
    have hfar (s : ℝ) (hs : s∈I) : variantKernel α ρ χ (Y s)=rieszKernel α (Y s) := by
      by_cases h : ρ=0
      · rw [h,variantKernel_of_zero_cutoff]
      · exact variantKernel_eq_rieszKernel_of_two_mul_le hχ (lt_of_le_of_ne hρ (Ne.symm h))
          (hcut.trans ((by linarith [abs_nonneg s] : r/4≤(r+|s|)/4).trans (hYgeom.1 s hs)))
    have H' : ContinuousOn (fun s=>rieszKernel α (Y s)) I := by
      intro s hs
      have hh : Y s≠0 := norm_pos_iff.mp ((by positivity : 0<(r+|s|)/4).trans_le (hYgeom.1 s hs))
      exact (hasFDerivAt_rieszKernel hh).continuousAt.comp_continuousWithinAt (hYc s hs)
    exact H'.congr (fun s hs=>(hfar s hs))
  have hint : IntervalIntegrable (fun u => inner ℝ (A u) (variantKernel α ρ χ (Y u))) volume (-σ) (t-σ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact hAc.inner hKc
  let err₀ (s : ℝ) := -(inner ℝ (V s z) (variantRieszField α ρ χ f s ((Φ s 0 z).1))) -
    (inner ℝ (V s z') (variantRieszField α ρ χ f s ((Φ s 0 z').1)))
  have hscoreB (s : ℝ) (hs : s ∈ fixedTimeInterval T) (q : Phase) :
      ‖velocityScore f s q‖ ≤ L*(1+E) := by
    have h' := norm_sub_norm_le (L⁻¹ • velocityScore f s q) (Real.cos (L*q.2 0) • e₁)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL), norm_smul, Real.norm_eq_abs,he₁,mul_one] at h'
    have hc := Real.abs_cos_le_one (L*q.2 0)
    have hm : L⁻¹ * ‖velocityScore f s q‖ ≤ 1+E := by linarith [hscore s hs q]
    rw [← div_eq_inv_mul] at hm
    exact ((div_le_iff₀ hL).mp hm).trans_eq (by ring)
  have herrI : IntervalIntegrable err₀ volume 0 t :=
    (((hV z).inner (hfield z)).neg.sub ((hV z').inner (hfield z'))).intervalIntegrable _ _
  have herrShift : IntervalIntegrable (fun u => err₀ (u+σ)) volume (-σ) (t-σ) := by
    simpa only [zero_sub] using herrI.comp_add_right σ
  have herrB : ‖∫ s in (0:ℝ)..t, err₀ s‖ ≤ (2*L*(1+E)*CE)*t := by
    have he : |t-0| = t := by rw [sub_zero,abs_of_pos ht]
    nth_rw 2 [← he]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le ht.le] at hs
    have hs' := hsub (Ioc_subset_Icc_self hs)
    have hh (q : Phase) : ‖(inner ℝ (V s q) (variantRieszField α ρ χ f s ((Φ s 0 q).1)))‖ ≤ L*(1+E)*CE :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hscoreB s hs' _) (hCE s hs' _) (norm_nonneg _) (by positivity))
    have h' := norm_sub_le (-(inner ℝ (V s z) (variantRieszField α ρ χ f s ((Φ s 0 z).1))))
      (inner ℝ (V s z') (variantRieszField α ρ χ f s ((Φ s 0 z').1)))
    rw [norm_neg] at h'
    change ‖err₀ s‖ ≤ _
    linarith [hh z,hh z']
  have herrTr : (∫ u in (-σ)..(t-σ), err₀ (u+σ)) = ∫ s in (0:ℝ)..t, err₀ s := by
    simpa only [neg_add_cancel,sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right err₀ σ (a := -σ) (b := t-σ))
  have herrL : -(L/128*r^(1-α)) ≤ ∫ u in (-σ)..(t-σ),err₀ (u+σ) := by
    rw [herrTr]
    have hlower := (abs_le.mp (show |∫ s in (0:ℝ)..t,err₀ s|≤_ from herrB)).1
    have hcost := mul_le_mul_of_nonneg_left herr hL.le
    linarith
  have hmain := mul_le_mul_of_nonneg_left hgain hL.le
  have hg : (L/128)*r^(1-α)≤∫ u in (-σ)..(t-σ),
      (inner ℝ (L • A u) (variantKernel α ρ χ (Y u))+err₀ (u+σ)) := by
    simp only [real_inner_smul_left]
    rw [intervalIntegral.integral_add (hint.const_mul L) herrShift,intervalIntegral.integral_const_mul]
    norm_num at hmain
    linarith
  have heq (u : ℝ) : (inner ℝ (L • A u) (variantKernel α ρ χ (Y u))) + err₀ (u+σ) =
      bKernel (w1VariantPulledKernel α ρ χ f Φ) (u+σ) z z' := by
    unfold bKernel symmetrisedKernel transposedKernel w1VariantPulledKernel w1VariantLinearisedKernel
    have hneg : position (Φ (u+σ) 0 z')-position (Φ (u+σ) 0 z) = -Y u := by unfold Y position; abel
    rw [hneg,variantKernel_neg]
    have hAeq : L • A u = V (u+σ) z - V (u+σ) z' := by
      dsimp only [A]
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hL.ne',one_smul,one_smul]
    rw [hAeq]
    dsimp only [Y,V,err₀,position]
    simp only [inner_sub_left,inner_sub_right,inner_neg_right]
    ring
  simp_rw [heq] at hg
  have hshift : (∫ s in (-σ)..(t-σ), bKernel (w1VariantPulledKernel α ρ χ f Φ) (s+σ) z z') =
      ∫ s in (0:ℝ)..t, bKernel (w1VariantPulledKernel α ρ χ f Φ) s z z' := by
    simpa only [neg_add_cancel,sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (fun s => bKernel (w1VariantPulledKernel α ρ χ f Φ) s z z') σ
        (a := -σ) (b := t-σ))
  rw [hshift] at hg
  refine ⟨hg, ?_, ?_⟩
  · intro s hs
    simpa only [Y,sub_add_cancel] using hYgeom.1 (s-σ) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  · simpa only [Y,zero_add] using hYgeom.2

end RieszChaos.ProofsB
