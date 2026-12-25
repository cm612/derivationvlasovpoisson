module

public import RieszChaos.ProofsB.InfoData.VariantEncounterSupport
public import RieszChaos.ProofsB.InfoData.VariantEncounterPullback
public import RieszChaos.ProofsB.InfoData.VariantBufferedKernelBound
public import RieszChaos.ProofsB.InfoGram.EncounterUnion
public import RieszChaos.ProofsB.InfoData.VariantEncounterCount

/-! # One-scale information gain for the exact oscillatory profile -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric CoulombCutoff
open scoped ENNReal

noncomputable def w1_variant_oscillatoryScaleSet
    (Φ : ℝ → ℝ → Phase → Phase) (L ε δ t r : ℝ) : Set (Phase × Phase) :=
  ⋃ k ∈ Finset.range ⌊t/(16*r)⌋₊, w1_variant_oscillatoryInitial Φ L ε δ (t/4+8*r*k) r

/-- Local data give the exact (L^2 t) contribution at one scale. Density,
velocity-slice width and the relative spatial width (but not the velocity
tolerance) control the coefficient uniformly in frequency. -/
theorem w1_variant_oscillatory_scale :
    ∃ θ c₁ : ℝ, 0 < θ ∧ θ < 1/100 ∧ 0 < c₁ ∧ c₁ < 1 ∧
    ∀ {α ρ T : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
      [IsFiniteMeasure (vlasovMeasure f 0)]
      (hχ : VariantTailCutoff χ) (hα : 7/4≤α ∧ α≤2) (hρ : 0≤ρ)
      (hnear : 2-α≤1/(24576*4))
      (hΦ : IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ f)) Φ)
      (hsc : Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2))
      (hEc : Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ f p.1 p.2))
      (Mlip : ℝ) (hMlip : 0≤Mlip)
      (hLip : ∀ s∈fixedTimeInterval T,∀ z z' : Phase,dist (Φ s 0 z) (Φ s 0 z')≤Mlip*dist z z')
      (hpush : ∀ s∈fixedTimeInterval T,MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s))
      (hfm : ∀ s∈fixedTimeInterval T,Measurable (f s))
      (L CE E δ ε F f₀ : ℝ) (hL : 0 < L) (hCE₀ : 0 ≤ CE) (hE : 0 ≤ E)
      (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1/32) (hδθ : δ ≤ θ)
      (hF : 0 < F) (hf₀ : 0 < f₀) (hlen : 8*Real.pi ≤ L*(2*ε))
      (hCE : ∀ s ∈ fixedTimeInterval T, ∀ x : Pos, ‖variantRieszField α ρ χ f s x‖ ≤ CE)
      (hscore : ∀ s ∈ fixedTimeInterval T, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • infoGram_axis‖ ≤ E)
      (hupper : ∀ q ∈ closedBall (0 : Phase) (2*(5+CE)+5), f 0 q ≤ F)
      (hlow : ∀ s ∈ fixedTimeInterval T, ∀ q ∈ closedBall (0 : Phase) (2*(5+CE)+5),
        f₀ ≤ f s q),
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ t r : ℝ, 0 < t → t ≤ T → t ≤ 1 →
      0 < r → 2*ρ≤r/4 → r ≤ t/64 → r ≤ c₁*(t/4) → 2*(δ*r)+2*CE*t ≤ θ →
      2*E+2*L*(CE*t+δ*r) ≤ θ → 2*(1+E)*CE*t ≤ (1/128)*r^(1-α) →
      (AEStronglyMeasurable (fun p : Phase × Phase =>
        J_kernel (w1VariantPulledKernel α ρ χ f Φ) t p.1 p.2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) →
      ∀ m : ℕ, 1 ≤ m → 2/(m:ℝ) ≤ c₂*r →
      let v := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3) / 32
      (v*(f₀*tbW^2/4^6)^4/(128^2*(F^2*tbW^4)))*L^2*t*r^(4-2*α) ≤
        ∑ ab ∈ tbCountSet (tbCentres (5+CE) m) (w1_variant_oscillatoryScaleSet Φ L ε δ t r) m,
          (w1_variantEntry f (J_kernel (w1VariantPulledKernel α ρ χ f Φ) t) m ab.1 ab.2)^2 := by
  obtain ⟨θ,c₁,hθ,hθ',hc₁,hc₁',H⟩ := w1_variant_oscillatory_stable
  refine ⟨θ,c₁,hθ,hθ',hc₁,hc₁',?_⟩
  intro α ρ T χ f Φ hfin hχ hα hρ hnear hΦ hsc hEc Mlip hMlip hLip hpush hfm L CE E δ ε F f₀ hL hCE₀ hE hδ hε hε' hδθ hF hf₀ hlen hCE hscore hupper hlow
  obtain ⟨c₂,hc₂,HS⟩ := H hχ hα hρ hnear hΦ hsc hEc Mlip hMlip hLip L CE E δ ε hL hCE₀ hE hδ hε hε' hδθ hCE hscore
  refine ⟨c₂,hc₂,?_⟩
  intro t r ht htT ht₁ hr hcut hr64 hrt hgeom hsmall herr hJm m hm hm2
  let V := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3)
  let μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let B := infoGram_oscillatoryBox L ε (δ/2) r
  let X (σ : ℝ) := w1_variant_oscillatoryInitial Φ L ε δ σ r
  let sep (s : ℝ) (p : Phase × Phase) := ‖(Φ s 0 p.1).1-(Φ s 0 p.2).1‖
  have hr₁ : r ≤ 1 := by linarith
  have hd₁ : δ/2 ≤ 1 := by linarith
  have hσI {σ : ℝ} (hσ : σ ∈ Icc (t/4) (3*t/4)) : σ ∈ Icc 0 t :=
    ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hσP {σ : ℝ} (hσ : σ ∈ Icc (t/4) (3*t/4)) : σ ∈ fixedTimeInterval T :=
    ⟨(hσI hσ).1,by linarith [(hσI hσ).2]⟩
  obtain ⟨hB,hV⟩ := infoGram_oscillatory_box_volume hL hε (show 0 < δ/2 by positivity) hr.le hlen
  have hvol (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) : MeasurableSet (X σ) ∧
      ENNReal.ofReal (V*r^3) ≤ μ (X σ) := by
    have hh := w1_variant_encounter_pullback Φ (hpush σ (hσP hσ)) (hfm σ (hσP hσ)) hB hf₀.le hV (by
      intro p hp
      obtain ⟨h₁,h₂,_,_⟩ := w1_variant_oscillatory_box_support hε hε' hd₁ hr.le hr₁ hp
      exact ⟨hlow σ (hσP hσ) p.1 (mem_closedBall_zero_iff.mpr (by linarith)),
        hlow σ (hσP hσ) p.2 (mem_closedBall_zero_iff.mpr (by linarith))⟩)
    refine ⟨hh.1,?_⟩
    convert hh.2 using 2
    dsimp only [V]
    ring
    rfl
  have hgood (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) {p : Phase × Phase} (hp : p ∈ X σ) :=
    HS t σ r ht htT hσ hr hcut hr₁ hrt hgeom hsmall herr hp
  have h₀ : 0 ≤ c₂*r := by positivity
  have hLo (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) (p) (hp : p ∈ X σ)
      (s : ℝ) (hs : s ∈ Icc 0 t) : (r+|s-σ|)/4 ≤ sep s p :=
    (hgood σ hσ hp p.1 p.2 (by simpa using h₀) (by simpa using h₀)).2.1 s hs
  have hHi (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) (p) (hp : p ∈ X σ) : sep σ p ≤ 2*r :=
    (hgood σ hσ hp p.1 p.2 (by simpa using h₀) (by simpa using h₀)).2.2
  have hpos : 0 < V := by dsimp [V]; have := tbW_pos; positivity
  have hlarge := infoGram_encounter_union μ X sep ht hr hr64 hpos.le
    (fun σ hs => (hvol σ hs).1) (fun σ hs => (hvol σ hs).2) hLo hHi
  have hU : MeasurableSet (w1_variant_oscillatoryScaleSet Φ L ε δ t r) :=
    Finset.measurableSet_biUnion _ fun k hk => (hvol _ (tb_sigma_mem ht hr (Finset.mem_range.mp hk))).1
  have hscoreB (s : ℝ) (hs : s∈Icc 0 t) (z : Phase) : ‖velocityScore f s z‖≤L*(1+E) := by
    have H := norm_sub_norm_le (L⁻¹ • velocityScore f s z) (Real.cos (L*z.2 0) • infoGram_axis)
    have haxis : ‖infoGram_axis‖=1 := by simp [infoGram_axis]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),norm_smul,Real.norm_eq_abs,haxis,mul_one] at H
    have H' : L⁻¹*‖velocityScore f s z‖≤1+E := by linarith [hscore s ((Icc_subset_Icc_right htT) hs) z,Real.abs_cos_le_one (L*z.2 0)]
    rw [←div_eq_inv_mul] at H'
    exact ((div_le_iff₀ hL).mp H').trans_eq (by ring)
  let Bnd := t*(2*(L*(1+E))*(1+CE)*(16/r^2+1))
  have hBnd : 0≤Bnd := by unfold Bnd; positivity
  refine w1_variant_encounter_count (J_kernel (w1VariantPulledKernel α ρ χ f Φ) t) α Bnd hBnd hm
    (by linarith : 0≤5+CE) hF hf₀ (show 0<V/32 by positivity) hL ht hr hupper
    (hlow 0 ⟨le_rfl,by linarith⟩) hJm hU ?_ hlarge ?_
  · intro p hp
    obtain ⟨k,hk,hp⟩ := Set.mem_iUnion₂.mp hp
    have hσ := hσI (tb_sigma_mem ht hr (Finset.mem_range.mp hk))
    exact w1_variant_oscillatory_initial_support hΦ hCE₀ hCE ht htT ht₁ hσ hε hε' hd₁ hr.le hr₁ hp
  · intro p hp
    obtain ⟨k,hk,hp⟩ := Set.mem_iUnion₂.mp hp
    have hσ := tb_sigma_mem ht hr (Finset.mem_range.mp hk)
    intro z z' hz hz'
    have H := hgood _ hσ hp z z' (hz.trans hm2) (hz'.trans hm2)
    refine ⟨H.1,?_⟩
    exact w1_variant_buffered_kernel_bound hχ (⟨by linarith [hα.1],hα.2⟩) hρ f Φ ht.le
      (by positivity) hCE₀ hr hscoreB (fun s hs x=>hCE s ((Icc_subset_Icc_right htT) hs) x) z z'
      (fun s hs=> (by linarith [abs_nonneg (s-(t/4+8*r*k))] : r/4≤(r+|s-(t/4+8*r*k)|)/4).trans (H.2.1 s hs))

end RieszChaos.ProofsB
