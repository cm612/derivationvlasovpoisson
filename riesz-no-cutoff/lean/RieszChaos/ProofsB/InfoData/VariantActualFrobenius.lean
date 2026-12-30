module
public import RieszChaos.ProofsB.InfoData.VariantOscillatoryScaleUniform
public import RieszChaos.ProofsB.InfoData.VariantOscillatoryGeometryUniform
public import RieszChaos.ProofsB.InfoData.VariantRetainedFrobenius
public import RieszChaos.ProofsB.InfoData.VariantJMeasurable

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Metric CoulombCutoff
open scoped ENNReal

/-- Genuine logarithmic crossing gain for the population-dependent
physical kernel. Constants controlling the gain are selected before
frequency and short observation time. Only the threshold N may depend
on the frequency, strip, and fixed geometric margins. -/
theorem w1_variant_actual_frobenius (b B c₀ : ℝ) (hb : 0<b) (hB : 0<B) (hc₀ : 0<c₀) :
    ∃ θ d : ℝ,0<θ ∧ θ<1/100 ∧ 0<d ∧
    ∀ (δ ε F f₀ : ℝ),0<δ → δ ≤ θ → 0<ε → ε ≤ 1/32 → 0<F → 0<f₀ → ∃ c : ℝ,0<c ∧
    ∀ (L CE E Mlip t₀ T : ℝ),0<L → 0 ≤ CE → 0 ≤ E → 0 ≤ Mlip → 0<t₀ → t₀ ≤ T → T ≤ 1 → 8*Real.pi ≤ L*(2*ε) → 2*CE*T<θ → 2*E+2*L*CE*T<θ → 2*(1+E)*CE*T ≤ 1/128 → ∀ (α ρ : ℕ → ℝ) (m : ℕ → ℕ),
      (∀ N ≥ 2,1<α N ∧ α N ≤ 2) → (∀ N ≥ 2,0 ≤ ρ N ∧ ρ N ≤ (N:ℝ)^(-b)) → (∀ N ≥ 2,2-α N ≤ B/Real.log (N:ℝ)) → (∀ᶠ N : ℕ in atTop,2 ≤ m N ∧ c₀*Real.log (N:ℝ) ≤ Real.log (m N:ℝ)) → ∀ᶠ N : ℕ in atTop,∀ {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
        [IsFiniteMeasure (vlasovMeasure f 0)],
        VariantTailCutoff χ → IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ f)) Φ → Continuous (fun p : ℝ×Phase=>Φ p.1 0 p.2) → Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2) → Continuous (fun p : ℝ×Pos=>variantRieszField (α N) (ρ N) χ f p.1 p.2) → (∀ s ∈ fixedTimeInterval T,∀ z z',dist (Φ s 0 z) (Φ s 0 z') ≤ Mlip*dist z z') → (∀ s ∈ fixedTimeInterval T,MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s)) → (∀ s ∈ fixedTimeInterval T,Measurable (f s)) → (∀ s ∈ fixedTimeInterval T,∀ x,‖variantRieszField (α N) (ρ N) χ f s x‖ ≤ CE) → (∀ s ∈ fixedTimeInterval T,∀ q,‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • infoGram_axis‖ ≤ E) → (∀ q ∈ closedBall (0:Phase) (2*(5+CE)+5),f 0 q ≤ F) → (∀ s ∈ fixedTimeInterval T,∀ q ∈ closedBall (0:Phase) (2*(5+CE)+5),f₀ ≤ f s q) → ∀ t ∈ Icc t₀ T,
        c*L^2*t*Real.log (N:ℝ) ≤ ∑ a ∈ tbCentres (5+CE) (m N),∑ b ∈ tbCentres (5+CE) (m N),
          (w1_variantEntry f (J_kernel (w1VariantPulledKernel (α N) (ρ N) χ f Φ) t) (m N) a b)^2 := by
  obtain ⟨θ₁,k₁,hθ₁,hθ₁',hk₁,hk₁',Hscale⟩ := w1_variant_oscillatory_scale_uniform
  obtain ⟨θ₂,k₂,hθ₂,hθ₂',hk₂,hk₂',Hgeom⟩ := w1_variant_oscillatory_geometry_uniform
  obtain ⟨d,hd,Hret⟩ := w1_variant_retained_frobenius b B c₀ hb hB hc₀
  let θ := min θ₁ θ₂
  let k := min k₁ k₂
  have hθ : 0<θ := lt_min hθ₁ hθ₂
  have hk : 0<k := lt_min hk₁ hk₂
  refine ⟨θ,d,hθ,(min_le_left _ _).trans_lt hθ₁',hd,?_⟩
  intro δ ε F f₀ hδ hδθ hε hε' hF hf₀
  let v := f₀^2*(tbW^2*((2*ε)^3/48)^2*(δ/2)^3)/32
  let c := v*(f₀*tbW^2/4^6)^4/(128^2*(F^2*tbW^4))
  have hc : 0<c := by unfold c v; have := tbW_pos; positivity
  refine ⟨c*d,mul_pos hc hd,?_⟩
  intro L CE E Mlip t₀ T hL hCE hE hMlip ht₀ ht₀T hT hlen hslack₁ hslack₂ herr
  intro α ρ m hα hρ hexp hm
  let c₂ := δ/(8*(1+Mlip))
  have hc₂ : 0<c₂ := by unfold c₂; positivity
  let Rmax := min (t₀/64) (min (k*t₀/4)
    (min ((θ-2*CE*T)/(2*δ)) ((θ-(2*E+2*L*CE*T))/(2*L*δ))))
  have hRmax : 0<Rmax := by unfold Rmax; exact lt_min (by positivity) (lt_min (by positivity)
    (lt_min (div_pos (sub_pos.mpr hslack₁) (by positivity)) (div_pos (sub_pos.mpr hslack₂) (by positivity))))
  have hA := Hret (2/c₂) 8 Rmax (by positivity) (by norm_num) hRmax α ρ m hα hρ hexp (hm.mono fun N hN=>hN.2)
  have hnear : ∀ᶠ N : ℕ in atTop, N ≥ 2 ∧ 2-α N ≤ 1/(24576*4) := by
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
    filter_upwards [eventually_ge_atTop (2:ℕ),hlog.eventually_ge_atTop (B*(24576*4))] with N hN hlogN
    refine ⟨hN,(hexp N hN).trans ?_⟩
    have hNp : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
    apply (div_le_iff₀ (Real.log_pos hNp)).2
    norm_num at hlogN ⊢
    linarith
  filter_upwards [hA,hnear,hm] with N H hN hmN
  obtain ⟨hN,hnearN⟩ := hN
  have hα' : 7/4 ≤ α N ∧ α N ≤ 2 := ⟨by linarith,(hα N hN).2⟩
  intro χ f Φ hfin hχ hΦ hΦc hsc hEc hLip hpush hfm hfield hscore hupper hlow t ht
  have ht0 : 0<t := ht₀.trans_le ht.1
  have ht1 := ht.2.trans hT
  have hKm := w1_variant_pulled_joint hχ (hα N hN).1 (hρ N hN).1 hΦc hsc hEc
  have hJm : AEStronglyMeasurable (fun p : Phase×Phase=>J_kernel (w1VariantPulledKernel (α N) (ρ N) χ f Φ) t p.1 p.2) ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (w1_variant_J_kernel_measurable _ hKm ht0.le).aestronglyMeasurable
  have hScale := Hscale hχ hα' (hρ N hN).1 hnearN hΦ hsc hEc Mlip hMlip hLip hpush hfm
    L CE E δ ε F f₀ hL hCE hE hδ hε hε' (hδθ.trans (min_le_left _ _)) hF hf₀ hlen hfield hscore hupper hlow
  have hGeom := Hgeom hχ hα' (hρ N hN).1 hnearN hΦ hsc hEc Mlip hMlip hLip
    L CE E δ ε hL hCE hE hδ hε hε' (hδθ.trans (min_le_right _ _)) hfield hscore
  have hconds (r : ℝ) (hr : 0<r) (hrR : r ≤ Rmax) :
      r ≤ t/64 ∧ r ≤ k*(t/4) ∧ 2*(δ*r)+2*CE*t ≤ θ ∧ 2*E+2*L*(CE*t+δ*r) ≤ θ ∧
      2*(1+E)*CE*t ≤ (1/128)*r^(1-α N) := by
    have hr64 : r ≤ t₀/64 := hrR.trans (min_le_left _ _)
    have hry : r ≤ k*t₀/4 := hrR.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr1 : r ≤ (θ-2*CE*T)/(2*δ) := hrR.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hr2 : r ≤ (θ-(2*E+2*L*CE*T))/(2*L*δ) := hrR.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨hr64.trans (div_le_div_of_nonneg_right ht.1 (by norm_num)),
      hry.trans (by nlinarith [mul_le_mul_of_nonneg_left ht.1 hk.le]),?_,?_,?_⟩
    · have h := (le_div_iff₀ (by positivity : 0<2*δ)).mp hr1
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hCE]
    · have h := (le_div_iff₀ (by positivity : 0<2*L*δ)).mp hr2
      nlinarith [mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*L*CE by positivity)]
    · have hpow : 1 ≤ r^(1-α N) := by
        have hr1' : r ≤ 1 := by linarith
        -- negative exponent on a radius at most one
        calc
          (1:ℝ)=(1:ℝ)^(1-α N) := (Real.one_rpow _).symm
          _≤_ := Real.rpow_le_rpow_of_nonpos hr hr1' (show (1:ℝ)-α N≤0 by linarith [hα'.1])
      exact (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2*(1+E)*CE)).trans
        (herr.trans (by nlinarith))
  have hmesh (r : ℝ) (hr : 2/c₂*Real.exp (-Real.log (m N:ℝ)) ≤ r) : 2/(m N:ℝ) ≤ c₂*r := by
    have hmpos : (0:ℝ) < m N := by exact_mod_cast (show 0 < m N by omega)
    rw [Real.exp_neg,Real.exp_log hmpos] at hr
    have hh := mul_le_mul_of_nonneg_left hr hc₂.le
    convert hh using 1 <;> field_simp <;> ring
  apply H f Φ (J_kernel (w1VariantPulledKernel (α N) (ρ N) χ f Φ) t) (tbCentres (5+CE) (m N))
    (w1_variant_oscillatoryScaleSet Φ L ε δ t) c L t hc.le ht0.le
  · intro r hr hrR hmr hcut
    obtain ⟨h64,hk',hgeo,hs,he⟩ := hconds r hr hrR
    simpa only [c,v,mul_assoc] using hScale t r ht0 ht.2 ht1 hr (by linarith) h64
      (hk'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
      (hgeo.trans (min_le_left _ _)) (hs.trans (min_le_left _ _)) he hJm (m N) (by omega) (hmesh r hmr)
  · intro r hr hrR hmr hcut
    obtain ⟨h64,hk',hgeo,hs,he⟩ := hconds r hr hrR
    exact hGeom t r ht0 ht.2 ht1 hr (by linarith) h64
      (hk'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
      (hgeo.trans (min_le_right _ _)) (hs.trans (min_le_right _ _)) he (m N) (by omega) (hmesh r hmr)

end RieszChaos.ProofsB
