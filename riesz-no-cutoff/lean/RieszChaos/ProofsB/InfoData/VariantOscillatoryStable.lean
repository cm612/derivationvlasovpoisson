module

public import RieszChaos.ProofsB.InfoGram.OscillatoryBox
public import RieszChaos.ProofsB.InfoData.VariantEncounterKernelUniform

/-! # The oscillatory lower bound is stable on whole initial cells -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric CoulombCutoff

noncomputable def w1_variant_oscillatoryInitial
    (Φ : ℝ → ℝ → Phase → Phase) (L ε δ σ r : ℝ) : Set (Phase × Phase) :=
  (Prod.map (Φ σ 0) (Φ σ 0)) ⁻¹' infoGram_oscillatoryBox L ε (δ/2) r

/-- Perturbing both initial points by a small multiple of (r) preserves
the lower bound and geometric separation on the actual characteristics.
Only the perturbation radius uses the Lipschitz constant of this profile. -/
theorem w1_variant_oscillatory_stable :
    ∃ θ c₁ : ℝ, 0 < θ ∧ θ < 1/100 ∧ 0 < c₁ ∧ c₁ < 1 ∧
    ∀ {α ρ T : ℝ} {χ : ℝ→ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
      (hχ : VariantTailCutoff χ) (hα : 7/4≤α ∧ α≤2) (hρ : 0≤ρ)
      (hnear : 2-α≤1/(24576*4))
      (hΦ : IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ f)) Φ)
      (hsc : Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2))
      (hEc : Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ f p.1 p.2))
      (Mlip : ℝ) (hMlip : 0≤Mlip)
      (hLip : ∀ s∈fixedTimeInterval T,∀ z z' : Phase,dist (Φ s 0 z) (Φ s 0 z')≤Mlip*dist z z')
      (L CE E δ ε : ℝ) (hL : 0 < L) (hCE₀ : 0 ≤ CE) (hE : 0 ≤ E)
      (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1/32) (hδθ : δ ≤ θ)
      (hCE : ∀ s ∈ fixedTimeInterval T, ∀ x : Pos, ‖variantRieszField α ρ χ f s x‖ ≤ CE)
      (hscore : ∀ s ∈ fixedTimeInterval T, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • infoGram_axis‖ ≤ E),
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ t σ r : ℝ, 0 < t → t ≤ T → σ ∈ Icc (t/4) (3*t/4) →
      0 < r → 2*ρ≤r/4 → r ≤ 1 → r ≤ c₁*(t/4) → 2*(δ*r)+2*CE*t ≤ θ →
      2*E+2*L*(CE*t+δ*r) ≤ θ → 2*(1+E)*CE*t ≤ (1/128)*r^(1-α) →
      ∀ {p : Phase × Phase}, p ∈ w1_variant_oscillatoryInitial Φ L ε δ σ r →
      ∀ z z' : Phase, dist z p.1 ≤ c₂*r → dist z' p.2 ≤ c₂*r →
      (L/128)*r^(1-α) ≤ J_kernel (w1VariantPulledKernel α ρ χ f Φ) t z z' ∧
        (∀ s ∈ Icc 0 t, (r+|s-σ|)/4 ≤ ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
        ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖ ≤ 2*r := by
  obtain ⟨θ,c₁,hθ,hθ',hc₁,hc₁',H⟩ := w1_variant_encounter_kernel_uniform
  refine ⟨θ,c₁,hθ,hθ',hc₁,hc₁',?_⟩
  intro α ρ T χ f Φ hχ hα hρ hnear hΦ hsc hEc Mlip hMlip hLip L CE E δ ε hL hCE₀ hE hδ hε hε' hδθ hCE hscore
  let c₂ := δ/(8*(1+Mlip))
  refine ⟨c₂,by dsimp [c₂]; positivity,?_⟩
  intro t σ r ht htT hσ hr hcut hr₁ hrt hgeom hsmall herr p hp z z' hz hz'
  have hσP : σ ∈ fixedTimeInterval T := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  let u := Φ σ 0 p.1
  let u' := Φ σ 0 p.2
  let v := u.2
  let v' := u'.2
  let e := infoGram_transverse infoGram_axis (v-v')
  have hbox : u.1 ∈ closedBall (0:Pos) 1 ∧ v ∈ infoGram_velocitySlice false L ε ∧
      v' ∈ infoGram_velocitySlice true L ε ∧ u'.1 ∈ closedBall (u.1-r • e) (δ/2*r) := hp
  obtain ⟨hw,hw',he,hort,haxis,hv,hv'⟩ := infoGram_velocity_geometry L ε hε hε' hbox.2.1 hbox.2.2.1
  have haxis₀ : ‖infoGram_axis‖ = 1 := by simp [infoGram_axis]
  have hclose (q q' : Phase) (hq : dist q q' ≤ c₂*r) :
      ‖Φ σ 0 q-Φ σ 0 q'‖ ≤ δ*r/8 := by
    rw [← dist_eq_norm]
    apply (hLip σ hσP q q').trans
    have hm : Mlip*c₂ ≤ δ/8 := by
      dsimp only [c₂]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hq hMlip).trans (by
      rw [← mul_assoc,show δ*r/8 = δ/8*r by ring]
      exact mul_le_mul_of_nonneg_right hm hr.le)
  have hu := hclose z p.1 hz
  have hu' := hclose z' p.2 hz'
  have hδr : δ*r/8 ≤ δ*r := by nlinarith
  have hx : ‖(Φ σ 0 z).1-u.1‖ ≤ δ*r/8 := (norm_fst_le (Φ σ 0 z-u)).trans hu
  have hx' : ‖(Φ σ 0 z').1-u'.1‖ ≤ δ*r/8 := (norm_fst_le (Φ σ 0 z'-u')).trans hu'
  have hY₀ : ‖u.1-u'.1-r • e‖ ≤ δ/2*r := by
    have h := hbox.2.2.2
    rw [mem_closedBall,dist_comm,dist_eq_norm,sub_right_comm] at h
    exact h
  have hY : ‖(Φ σ 0 z).1-(Φ σ 0 z').1-r • e‖ ≤ δ*r := by
    rw [show (Φ σ 0 z).1-(Φ σ 0 z').1-r • e =
      (Φ σ 0 z).1-u.1 + (u.1-u'.1-r • e) - ((Φ σ 0 z').1-u'.1) by abel]
    exact (norm_sub_le _ _).trans (by
      have hh := norm_add_le ((Φ σ 0 z).1-u.1) (u.1-u'.1-r • e)
      nlinarith)
  exact H hχ hα hρ hnear hΦ hsc hEc L CE E (δ*r) δ t σ r hL hCE₀ hE ht htT hσ hr hcut hrt hδθ hgeom hsmall herr hCE
    infoGram_axis e v v' haxis₀ he hort hw hw' haxis hv hv' hscore z z'
    (((norm_snd_le (Φ σ 0 z-u)).trans hu).trans hδr)
    (((norm_snd_le (Φ σ 0 z'-u')).trans hu').trans hδr) hY

end RieszChaos.ProofsB
