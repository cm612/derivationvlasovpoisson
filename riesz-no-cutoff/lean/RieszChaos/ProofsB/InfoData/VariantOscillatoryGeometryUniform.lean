module
public import RieszChaos.ProofsB.InfoData.VariantOscillatoryScale
public import RieszChaos.ProofsB.InfoData.VariantOscillatoryStableUniform

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric CoulombCutoff

theorem w1_variant_oscillatory_geometry_uniform :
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
    let c₂ := δ/(8*(1+Mlip))
      ∀ t r : ℝ,0<t → t≤T → t≤1 → 0<r → 2*ρ≤r/4 → r≤t/64 →
      r≤c₁*(t/4) → 2*(δ*r)+2*CE*t≤θ →
      2*E+2*L*(CE*t+δ*r)≤θ → 2*(1+E)*CE*t≤(1/128)*r^(1-α) →
      ∀ m : ℕ,1≤m → 2/(m:ℝ)≤c₂*r →
      ∀ p∈w1_variant_oscillatoryScaleSet Φ L ε δ t r,
        ∃ σ∈Icc 0 t,∀ q : Phase×Phase,
          dist p.1 q.1≤1/(m:ℝ) → dist p.2 q.2≤1/(m:ℝ) →
          (∀ s∈Icc 0 t,(r+|s-σ|)/4≤‖(Φ s 0 q.1).1-(Φ s 0 q.2).1‖) ∧
          ‖(Φ σ 0 q.1).1-(Φ σ 0 q.2).1‖≤2*r := by
  obtain ⟨θ,c₁,hθ,hθ',hc₁,hc₁',H⟩ := w1_variant_oscillatory_stable_uniform
  refine ⟨θ,c₁,hθ,hθ',hc₁,hc₁',?_⟩
  intro α ρ T χ f Φ hχ hα hρ hnear hΦ hsc hEc Mlip hMlip hLip L CE E δ ε hL hCE₀ hE hδ hε hε' hδθ hCE hscore
  have H := H hχ hα hρ hnear hΦ hsc hEc Mlip hMlip hLip L CE E δ ε hL hCE₀ hE hδ hε hε' hδθ hCE hscore
  dsimp only
  let c₂ := δ/(8*(1+Mlip))
  intro t r ht htT ht1 hr hcut hr64 hrt hgeom hsmall herr m hm hm2 p hp
  obtain ⟨k,hk,hp⟩ := Set.mem_iUnion₂.mp hp
  have hs := tb_sigma_mem ht hr (Finset.mem_range.mp hk)
  refine ⟨t/4+8*r*k,⟨by linarith [hs.1],by linarith [hs.2]⟩,?_⟩
  intro q hq1 hq2
  have hr1 : r≤1 := by linarith
  have h1 : dist q.1 p.1≤c₂*r := by
    rw [dist_comm]
    exact hq1.trans ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) (by positivity : (0:ℝ)≤m)).trans hm2)
  have h2 : dist q.2 p.2≤c₂*r := by
    rw [dist_comm]
    exact hq2.trans ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) (by positivity : (0:ℝ)≤m)).trans hm2)
  exact (H t _ r ht htT hs hr hcut hr1 hrt hgeom hsmall herr hp _ _ h1 h2).2

end RieszChaos.ProofsB
