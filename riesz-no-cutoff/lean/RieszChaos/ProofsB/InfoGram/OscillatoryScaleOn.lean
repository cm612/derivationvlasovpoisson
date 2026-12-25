module

public import RieszChaos.ProofsB.InfoGram.OscillatoryScale
public import RieszChaos.ProofsB.InfoGram.EncounterCountOn
public import RieszChaos.ProofsB.InfoGram.EncounterPullbackOn
public import RieszChaos.ProofsB.InfoGram.EncounterSupportOn

public import RieszChaos.ProofsB.InfoGram.EncounterSupport
public import RieszChaos.ProofsB.InfoGram.EncounterUnion
public import RieszChaos.ProofsB.InfoGram.EncounterCount

/-! # One-scale information gain for the exact oscillatory profile -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped ENNReal

/-- Local data give the exact (L^2 t) contribution at one scale. Density,
velocity-slice width and the relative spatial width (but not the velocity
tolerance) control the coefficient uniformly in frequency. -/
theorem infoGram_oscillatory_scale_on :
    ∃ θ c₁ : ℝ, 0 < θ ∧ θ < 1/100 ∧ 0 < c₁ ∧ c₁ < 1 ∧
    ∀ {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f) (M : ℝ) (hM : 0≤M) (hf : OscillatoryFrameOn D M)
      (L CE E δ ε F f₀ : ℝ) (hL : 0 < L) (hCE₀ : 0 ≤ CE) (hE : 0 ≤ E)
      (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1/32) (hδθ : δ ≤ θ)
      (hF : 0 < F) (hf₀ : 0 < f₀) (hlen : 8*Real.pi ≤ L*(2*ε))
      (hCE : ∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖ ≤ CE)
      (hscore : ∀ s ∈ profileTimeInterval T, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • infoGram_axis‖ ≤ E)
      (hupper : ∀ q ∈ closedBall (0 : Phase) (2*(5+CE)+5), f 0 q ≤ F)
      (hlow : ∀ s ∈ profileTimeInterval T, ∀ q ∈ closedBall (0 : Phase) (2*(5+CE)+5),
        f₀ ≤ f s q),
    let c₂ := δ/(8*(1+M))
    0 < c₂ ∧
      ∀ t r : ℝ, 0 < t → t∈profileTimeInterval T → t ≤ 1 →
      0 < r → r ≤ t/64 → r ≤ c₁*(t/4) → 2*(δ*r)+2*CE*t ≤ θ →
      2*E+2*L*(CE*t+δ*r) ≤ θ → 2*(1+E)*CE*t*r ≤ 1/64 →
      (AEStronglyMeasurable (fun p : Phase × Phase =>
        J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) →
      ∀ m : ℕ, 1 ≤ m → 2/(m:ℝ) ≤ c₂*r →
      let v := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3) / 32
      (v*(f₀*tbW^2/4^6)^4/(64^2*(F^2*tbW^4)))*L^2*t ≤
        ∑ ab ∈ tbCountSet (tbCentres (5+CE) m) (infoGram_oscillatoryScaleSet D L ε δ t r) m,
          (tbEntry D m t ab.1 ab.2)^2 := by
  obtain ⟨θ,c₁,hθ,hθ',hc₁,hc₁',H⟩ := infoGram_oscillatory_stable_on
  refine ⟨θ,c₁,hθ,hθ',hc₁,hc₁',?_⟩
  intro T f D M hM hf L CE E δ ε F f₀ hL hCE₀ hE hδ hε hε' hδθ hF hf₀ hlen hCE hscore hupper hlow
  obtain ⟨hc₂,HS⟩ := H D M hM hf L CE E δ ε hL hCE₀ hE hδ hε hε' hδθ hCE hscore
  intro c₂
  refine ⟨hc₂,?_⟩
  intro t r ht htT ht₁ hr hr64 hrt hgeom hsmall herr hJm m hm hm2
  let V := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3)
  let μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let B := infoGram_oscillatoryBox L ε (δ/2) r
  let X (σ : ℝ) := infoGram_oscillatoryInitial D L ε δ σ r
  let sep (s : ℝ) (p : Phase × Phase) := ‖(D.Φ s 0 p.1).1-(D.Φ s 0 p.2).1‖
  have hr₁ : r ≤ 1 := by linarith
  have hd₁ : δ/2 ≤ 1 := by linarith
  have hσI {σ : ℝ} (hσ : σ ∈ Icc (t/4) (3*t/4)) : σ ∈ Icc 0 t :=
    ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hσP {σ : ℝ} (hσ : σ ∈ Icc (t/4) (3*t/4)) : σ ∈ profileTimeInterval T :=
    ⟨(hσI hσ).1,(hσI hσ).2.trans htT.2⟩
  obtain ⟨hB,hV⟩ := infoGram_oscillatory_box_volume hL hε (show 0 < δ/2 by positivity) hr.le hlen
  have hvol (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) : MeasurableSet (X σ) ∧
      ENNReal.ofReal (V*r^3) ≤ μ (X σ) := by
    have hh := infoGram_encounter_pullback_on D (hσP hσ) (hf.density_measurable σ (hσP hσ)) hB hf₀.le hV (by
      intro p hp
      obtain ⟨h₁,h₂,_,_⟩ := infoGram_oscillatory_box_support hε hε' hd₁ hr.le hr₁ hp
      exact ⟨hlow σ (hσP hσ) p.1 (mem_closedBall_zero_iff.mpr (by linarith)),
        hlow σ (hσP hσ) p.2 (mem_closedBall_zero_iff.mpr (by linarith))⟩)
    refine ⟨hh.1,?_⟩
    convert hh.2 using 2
    dsimp only [V]
    ring
    rfl
  have hgood (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) {p : Phase × Phase} (hp : p ∈ X σ) :=
    HS t σ r ht htT hσ hr hr₁ hrt hgeom hsmall herr hp
  have h₀ : 0 ≤ c₂*r := by positivity
  have hLo (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) (p) (hp : p ∈ X σ)
      (s : ℝ) (hs : s ∈ Icc 0 t) : (r+|s-σ|)/4 ≤ sep s p :=
    (hgood σ hσ hp p.1 p.2 (by simpa using h₀) (by simpa using h₀)).2.1 s hs
  have hHi (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) (p) (hp : p ∈ X σ) : sep σ p ≤ 2*r :=
    (hgood σ hσ hp p.1 p.2 (by simpa using h₀) (by simpa using h₀)).2.2
  have hpos : 0 < V := by dsimp [V]; have := tbW_pos; positivity
  have hlarge := infoGram_encounter_union μ X sep ht hr hr64 hpos.le
    (fun σ hs => (hvol σ hs).1) (fun σ hs => (hvol σ hs).2) hLo hHi
  have hU : MeasurableSet (infoGram_oscillatoryScaleSet D L ε δ t r) :=
    Finset.measurableSet_biUnion _ fun k hk => (hvol _ (tb_sigma_mem ht hr (Finset.mem_range.mp hk))).1
  have hScore (u : ℝ) (hu : u∈profileTimeInterval T) (q : Phase) :
      ‖velocityScore f u q‖ ≤ L*(1+E) := by
    have hh := norm_sub_norm_le (L⁻¹ • velocityScore f u q) (Real.cos (L*q.2 0) • infoGram_axis)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),norm_smul,Real.norm_eq_abs,
      show ‖infoGram_axis‖=1 by simp [infoGram_axis],mul_one] at hh
    have hh' : L⁻¹ * ‖velocityScore f u q‖ ≤ 1+E := by
      linarith [hscore u hu q,Real.abs_cos_le_one (L*q.2 0)]
    rw [←div_eq_inv_mul] at hh'
    exact (div_le_iff₀ hL).mp hh' |>.trans_eq (mul_comm _ _)
  refine infoGram_encounter_count_on D hm (by linarith : 0 ≤ 5+CE) hF hf₀
    (show 0 < V/32 by positivity) hL ht htT hr (by positivity) hCE₀ hScore hCE hupper (hlow 0 ⟨le_rfl,ht.le.trans htT.2⟩)
    hJm hU ?_ hlarge ?_
  · intro p hp
    obtain ⟨k,hk,hp⟩ := Set.mem_iUnion₂.mp hp
    have hσ := hσI (tb_sigma_mem ht hr (Finset.mem_range.mp hk))
    exact infoGram_oscillatory_initial_support_on D hf hCE₀ hCE ht htT ht₁ hσ hε hε' hd₁ hr.le hr₁ hp
  · intro p hp
    obtain ⟨k,hk,hp⟩ := Set.mem_iUnion₂.mp hp
    have hσ := tb_sigma_mem ht hr (Finset.mem_range.mp hk)
    exact ⟨_,fun z z' hz hz' =>
      let H := hgood _ hσ hp z z' (hz.trans hm2) (hz'.trans hm2)
      ⟨H.1,H.2.1⟩⟩

end RieszChaos
