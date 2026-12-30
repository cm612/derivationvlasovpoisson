module

public import RieszChaos.ProofsB.InfoGram.EncounterTwoTolerancesOn

public import RieszChaos.ProofsB.InfoGram.EncounterTwoTolerances
public import RieszChaos.ProofsB.InfoGram.EncounterGain
public import RieszChaos.ProofsB.InfoGram.OscillatoryScore

/-! # Quantitative oscillatory encounter for the exact pulled-back kernel -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

/-- Standard score and field estimates suffice to transfer the normalized
model to the exact Vlasov kernel. The global score estimate is explicit
so the construction of the oscillatory solution is not used here. -/
theorem infoGram_encounter_kernel_on :
    ∃ θ c₁ : ℝ, 0 < θ ∧ θ < 1/100 ∧ 0 < c₁ ∧ c₁ < 1 ∧
    ∀ {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
      (L CE E δv δx t σ r : ℝ) (hL : 0 < L) (hCE₀ : 0 ≤ CE) (hE : 0 ≤ E)
      (ht : 0 < t)
      (hDer : ∀ z : Phase, ∀ u∈Icc 0 t,HasDerivWithinAt (fun y=>Φ y 0 z)
        (vlasovField 2 f u (Φ u 0 z)) (Icc 0 t) u)
      (hSc : ∀ z : Phase,ContinuousOn (fun s=>velocityScore f s (Φ s 0 z)) (Icc 0 t))
      (hInt : ∀ z : Phase, IntervalIntegrable (fun s=>⟪velocityScore f s (Φ s 0 z),
        rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ) volume 0 t)
      (hσ : σ ∈ Icc (t/4) (3*t/4))
      (hr : 0 < r) (hrℓ : r ≤ c₁*(t/4)) (hδθ : δx ≤ θ)
      (hgeom : 2*δv+2*CE*t ≤ θ) (hsmall : 2*E+2*L*(CE*t+δv) ≤ θ)
      (herr : 2*(1+E)*CE*t*r ≤ 1/64)
      (hCE : ∀ s ∈ Icc 0 t, ∀ x : Pos, ‖rieszField 2 f s x‖ ≤ CE)
      (e₁ e v v' : Pos) (he₁ : ‖e₁‖ = 1) (he : ‖e‖ = 1)
      (hort : ⟪e,v-v'⟫_ℝ = 0) (hw : 1 ≤ ‖v-v'‖) (hw' : ‖v-v'‖ ≤ 4)
      (haxis : 3/4 ≤ ⟪e₁,e⟫_ℝ)
      (hv₀ : 3/4 ≤ Real.cos (L*v 0)) (hv'₀ : Real.cos (L*v' 0) ≤ -3/4)
      (hscore : ∀ s ∈ Icc 0 t, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • e₁‖ ≤ E)
      (z z' : Phase)
      (hv : ‖(Φ σ 0 z).2-v‖ ≤ δv) (hv' : ‖(Φ σ 0 z').2-v'‖ ≤ δv)
      (hY : ‖(Φ σ 0 z).1-(Φ σ 0 z').1-r • e‖ ≤ δx*r),
      L/(64*r) ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f Φ) s z z' ∧
      (∀ s ∈ Icc 0 t, (r+|s-σ|)/4 ≤ ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
      ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖ ≤ 2*r := by
  obtain ⟨θ,c₁,hθ,hθ₁,hc₁,hc₁₁,H⟩ := infoGram_encounter_gain 4 (by norm_num)
  refine ⟨θ,c₁,hθ,hθ₁,hc₁,hc₁₁,?_⟩
  intro f Φ L CE E δv δx t σ r hL hCE₀ hE ht hDer hSc hInt hσ hr hrℓ hδθ hgeom hsmall herr hCE
    e₁ e v v' he₁ he hort hw hw' haxis hv₀ hv'₀ hscore z z' hv hv' hY
  let I := Icc (-σ) (t-σ)
  let V (u : ℝ) (q : Phase) := velocityScore f u (Φ u 0 q)
  let Y (u : ℝ) := (Φ (u+σ) 0 z).1-(Φ (u+σ) 0 z').1
  let A (u : ℝ) := L⁻¹ • V (u+σ) z - L⁻¹ • V (u+σ) z'
  let A₀ := (Real.cos (L*v 0)-Real.cos (L*v' 0)) • e₁
  have hσI : σ ∈ Icc 0 t := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hmap : MapsTo (fun u : ℝ => u+σ) I (Icc 0 t) :=
    fun u hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hcl (u : ℝ) (hu : u ∈ I) :=
    infoGram_encounter_flow_two_tolerances_on hCE₀ hDer hCE hσI hr.le hδθ hgeom z z' v v' e hv hv' hY
      (u+σ) (hmap hu)
  have hYm (u : ℝ) (hu : u ∈ I) : ‖Y u-(r • e+u • (v-v'))‖ ≤ θ*(r+|u|) := by
    simpa only [add_sub_cancel_right] using (hcl u hu).1
  have hosc (u : ℝ) (hu : u ∈ I) :=
    infoGram_oscillatory_score L (CE*t+δv) E (v 0) (v' 0) ((Φ (u+σ) 0 z).2 0)
      ((Φ (u+σ) 0 z').2 0) e₁ e (L⁻¹ • V (u+σ) z) (L⁻¹ • V (u+σ) z')
      hL.le he₁ haxis hv₀ hv'₀ (hcl u hu).2.1 (hcl u hu).2.2
      (hscore _ (hmap hu) _) (hscore _ (hmap hu) _)
  have h0 : 0 ∈ I := ⟨by linarith [hσI.1],by linarith [hσI.2]⟩
  have hA₀ : 1 ≤ ⟪A₀,e⟫_ℝ ∧ ‖A₀‖ ≤ 2 := ⟨(hosc 0 h0).1,(hosc 0 h0).2.1⟩
  have hAm (u : ℝ) (hu : u ∈ I) : ‖A u-A₀‖ ≤ θ := (hosc u hu).2.2.trans hsmall
  have hYgeom := infoGram_encounter_separation Y e (v-v') (by linarith) hr he hort hw hσI.1
    (sub_nonneg.mpr hσI.2) hYm
  have hYc : ContinuousOn Y I := by
    refine ContinuousOn.comp (g := fun s => (Φ s 0 z).1-(Φ s 0 z').1) ?_
      (by fun_prop : ContinuousOn (fun u : ℝ => u+σ) I) hmap
    have hC (q : Phase) : ContinuousOn (fun s=>Φ s 0 q) (Icc 0 t) :=
      fun s hs=>(hDer q s hs).continuousWithinAt
    exact (hC z).fst.sub (hC z').fst
  have hAc : ContinuousOn A I := by
    refine ContinuousOn.comp (g := fun s => L⁻¹ • V s z-L⁻¹ • V s z') ?_
      (by fun_prop : ContinuousOn (fun u : ℝ => u+σ) I) hmap
    have hc (q : Phase) : ContinuousOn (fun s => L⁻¹ • V s q) (Icc (0:ℝ) t) := by
      change ContinuousOn ((fun _ : ℝ => L⁻¹) • fun s => velocityScore f s (Φ s 0 q)) _
      exact continuousOn_const.smul (hSc q)
    exact (hc z).sub (hc z')
  have hKc : ContinuousOn (fun s => rieszKernel 2 (Y s)) I := by
    intro s hs
    have hh : Y s ≠ 0 := by
      apply norm_pos_iff.mp
      exact lt_of_lt_of_le (by positivity) (hYgeom.1 s hs)
    exact (tb_K_continuousAt hh).comp_continuousWithinAt (hYc s hs)
  have hint : IntervalIntegrable (fun u => ⟪A u,rieszKernel 2 (Y u)⟫_ℝ) volume (-σ) (t-σ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact hAc.inner hKc
  let err₀ (s : ℝ) := -⟪V s z,rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ -
    ⟪V s z',rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ
  have hscoreB (s : ℝ) (hs : s ∈ Icc 0 t) (q : Phase) :
      ‖velocityScore f s q‖ ≤ L*(1+E) := by
    have h' := norm_sub_norm_le (L⁻¹ • velocityScore f s q) (Real.cos (L*q.2 0) • e₁)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL), norm_smul, Real.norm_eq_abs,he₁,mul_one] at h'
    have hc := Real.abs_cos_le_one (L*q.2 0)
    have hm : L⁻¹ * ‖velocityScore f s q‖ ≤ 1+E := by linarith [hscore s hs q]
    rw [← div_eq_inv_mul] at hm
    exact ((div_le_iff₀ hL).mp hm).trans_eq (by ring)
  have herrI : IntervalIntegrable err₀ volume 0 t :=
    (hInt z).neg.sub (hInt z')
  have herrShift : IntervalIntegrable (fun u => err₀ (u+σ)) volume (-σ) (t-σ) := by
    simpa only [zero_sub] using herrI.comp_add_right σ
  have herrB : ‖∫ s in (0:ℝ)..t, err₀ s‖ ≤ (2*L*(1+E)*CE)*t := by
    have he : |t-0| = t := by rw [sub_zero,abs_of_pos ht]
    nth_rw 2 [← he]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le ht.le] at hs
    have hs' := Ioc_subset_Icc_self hs
    have hh (q : Phase) : ‖⟪V s q,rieszField 2 f s ((Φ s 0 q).1)⟫_ℝ‖ ≤ L*(1+E)*CE :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hscoreB s hs' _) (hCE s hs' _) (norm_nonneg _) (by positivity))
    have h' := norm_sub_le (-⟪V s z,rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ)
      ⟪V s z',rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ
    rw [norm_neg] at h'
    change ‖err₀ s‖ ≤ _
    linarith [hh z,hh z']
  have herrTr : (∫ u in (-σ)..(t-σ), err₀ (u+σ)) = ∫ s in (0:ℝ)..t, err₀ s := by
    simpa only [neg_add_cancel,sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right err₀ σ (a := -σ) (b := t-σ))
  have herrL : -(L/(16*4*r)) ≤ ∫ u in (-σ)..(t-σ), err₀ (u+σ) := by
    rw [herrTr]
    have hlower := (abs_le.mp (show |∫ s in (0:ℝ)..t, err₀ s| ≤ _ from herrB)).1
    have hcost : (2*L*(1+E)*CE)*t ≤ L/(16*4*r) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left herr (show 0 ≤ 64*L by positivity)]
    linarith
  have hgain := H L A₀ e (v-v') r σ (t-σ) (t/4) A Y (fun u => err₀ (u+σ))
    hL he hort hw hw' hA₀.1 hA₀.2 hr (by linarith) hrℓ hσ.1 (by linarith [hσ.2])
    hAc hYc hAm hYm hint herrShift herrL
  have heq (u : ℝ) : ⟪L • A u,rieszKernel 2 (Y u)⟫_ℝ + err₀ (u+σ) =
      bKernel (pulledBackKernel 2 f Φ) (u+σ) z z' := by
    rw [tb_bKernel_eq]
    have hAeq : L • A u = V (u+σ) z - V (u+σ) z' := by
      dsimp only [A]
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hL.ne',one_smul,one_smul]
    rw [hAeq]
    dsimp only [Y,V,err₀]
    ring
  simp_rw [heq] at hgain
  have hshift : (∫ s in (-σ)..(t-σ), bKernel (pulledBackKernel 2 f Φ) (s+σ) z z') =
      ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f Φ) s z z' := by
    simpa only [neg_add_cancel,sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (fun s => bKernel (pulledBackKernel 2 f Φ) s z z') σ
        (a := -σ) (b := t-σ))
  rw [hshift] at hgain
  refine ⟨by norm_num at hgain ⊢; exact hgain, ?_, ?_⟩
  · intro s hs
    simpa only [Y,sub_add_cancel] using hYgeom.1 (s-σ) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  · simpa only [Y,zero_add] using hYgeom.2

end RieszChaos
