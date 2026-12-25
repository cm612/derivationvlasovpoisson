module

public import RieszChaos.ProofsB.InfoGram.OscillatoryScaleOn

public import RieszChaos.ProofsB.InfoGram.OscillatoryScale
public import RieszChaos.ProofsB.InfoGram.EncounterAggregate

/-! # Frequency-uniform Frobenius lower bound for the uncentred entries -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric

/-- Exact initial-grid entry bound for the true time-integrated kernel.
The coefficient of (L^2t\log m) is independent of the frequency and
the profile Lipschitz constant under the stated common density bounds. -/
theorem infoGram_oscillatory_frobenius_on :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/100 ∧
    ∀ (M δ : ℝ) (hM : 0≤M) (hδ : 0 < δ) (hδθ : δ ≤ θ), ∃ m₀ : ℕ,
    ∀ {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f) (hf : OscillatoryFrameOn D M)
      (L CE E ε F f₀ : ℝ) (hL : 0 < L) (hCE₀ : 0 ≤ CE) (hE : 0 ≤ E)
      (hε : 0 < ε) (hε' : ε ≤ 1/32)
      (hF : 0 < F) (hf₀ : 0 < f₀) (hlen : 8*Real.pi ≤ L*(2*ε))
      (hCE : ∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖ ≤ CE)
      (hscore : ∀ s ∈ profileTimeInterval T, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • infoGram_axis‖ ≤ E)
      (hupper : ∀ q ∈ closedBall (0 : Phase) (2*(5+CE)+5), f 0 q ≤ F)
      (hlow : ∀ s ∈ profileTimeInterval T, ∀ q ∈ closedBall (0 : Phase) (2*(5+CE)+5), f₀ ≤ f s q),
    ∀ m ≥ m₀, ∀ t : ℝ, ((Real.log m)^2)⁻¹ ≤ t → t ∈ profileTimeInterval T → t ≤ 1 →
      2*(δ+CE)*t ≤ θ → 2*E+2*L*(CE+δ)*t ≤ θ → 2*(1+E)*CE*t^2 ≤ 1/64 →
      (AEStronglyMeasurable (fun p : Phase × Phase =>
        J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) →
      let v := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3) / 32
      let c := v*(f₀*tbW^2/4^6)^4/(64^2*(F^2*tbW^4))/(4*Real.log 16)
      c*L^2*t*Real.log m ≤
        ∑ a ∈ tbCentres (5+CE) m, ∑ b ∈ tbCentres (5+CE) m, (tbEntry D m t a b)^2 := by
  obtain ⟨θ₁,c₁,hθ₁,hθ₁',hc₁,hc₁',H₁⟩ := infoGram_oscillatory_stable_on
  obtain ⟨θ₂,c₃,hθ₂,hθ₂',hc₃,hc₃',H₂⟩ := infoGram_oscillatory_scale_on
  let θ := min θ₁ θ₂
  refine ⟨θ,lt_min hθ₁ hθ₂,(min_le_left _ _).trans_lt hθ₁',?_⟩
  intro M δ hM hδ hδθ
  let c₂ := δ/(8*(1+M))
  let c₄ := c₂
  let cmin := min c₂ c₄
  have hc₂ : 0<c₂ := by dsimp [c₂]; positivity
  have hcm : 0<cmin := lt_min hc₂ hc₂
  let K := 2/cmin
  have hK : 0 < K := by dsimp [K]; positivity
  let u := min (1/64) (min c₁ c₃/4)
  have hu : 0 < u := lt_min (by norm_num) (div_pos (lt_min hc₁ hc₃) (by norm_num))
  obtain ⟨m₀,hRad⟩ := infoGram_encounter_radii K u hK hu
  refine ⟨m₀+64^4,?_⟩
  intro T f D hf L CE E ε F f₀ hL hCE₀ hE hε hε' hF hf₀ hlen hCE hscore hupper hlow
  obtain ⟨_,HG⟩ := H₁ D M hM hf L CE E δ ε hL hCE₀ hE hδ hε hε'
    (hδθ.trans (min_le_left _ _)) hCE hscore
  obtain ⟨_,HS⟩ := H₂ D M hM hf L CE E δ ε F f₀ hL hCE₀ hE hδ hε hε'
    (hδθ.trans (min_le_right _ _)) hF hf₀ hlen hCE hscore hupper hlow
  intro m hm t ht htT ht1 hgeom hsmall herr hJm
  have hm1 : 1 ≤ m := by omega
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm64 : (64:ℝ)^4 ≤ m := by exact_mod_cast (show (64:ℕ)^4 ≤ m by omega)
  have ht' := (infoGram_log_time_cutoff hm64).trans ht
  have ht0 := (Real.rpow_pos_of_pos hmR _).trans_le ht'
  obtain ⟨J,hJ,hR⟩ := hRad m (by omega) t ht'
  let v := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3)/32
  let c := v*(f₀*tbW^2/4^6)^4/(64^2*(F^2*tbW^4))
  have hc : 0 ≤ c := by dsimp [c,v]; have := tbW_pos; positivity
  have hAdm (r : ℝ) (hr : r ∈ Icc (K/(m:ℝ)) (u*t)) :
      0 < r ∧ r ≤ t/64 ∧ r ≤ c₁*(t/4) ∧ r ≤ c₃*(t/4) ∧
      2*(δ*r)+2*CE*t ≤ θ ∧ 2*E+2*L*(CE*t+δ*r) ≤ θ ∧
      2*(1+E)*CE*t*r ≤ 1/64 ∧ 2/(m:ℝ) ≤ cmin*r := by
    have h64 : r ≤ t/64 := hr.2.trans (by
      have hu64 : u ≤ (1/64:ℝ) := min_le_left _ _
      linarith [mul_le_mul_of_nonneg_right hu64 ht0.le])
    have hrt : r ≤ t := by linarith
    have h₁ : u ≤ c₁/4 := (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (min_le_left _ _) (by norm_num))
    have h₃ : u ≤ c₃/4 := (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (min_le_right _ _) (by norm_num))
    have hh : 2/(m:ℝ) = cmin*(K/m) := by dsimp [K]; field_simp
    refine ⟨(div_pos hK hmR).trans_le hr.1,h64,?_,?_,?_,?_,?_,hh.trans_le
      (mul_le_mul_of_nonneg_left hr.1 hcm.le)⟩
    · have H := mul_le_mul_of_nonneg_right h₁ ht0.le
      nlinarith [hr.2]
    · have H := mul_le_mul_of_nonneg_right h₃ ht0.le
      nlinarith [hr.2]
    · nlinarith [mul_le_mul_of_nonneg_left hrt hδ.le]
    · have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt hδ.le)
        (show 0 ≤ 2*L by positivity)
      nlinarith
    · have H := mul_le_mul_of_nonneg_left hrt (show 0 ≤ 2*(1+E)*CE*t by positivity)
      nlinarith
  refine infoGram_encounter_aggregate D (tbCentres (5+CE) m) ht0 hc hK hJ hR
    (infoGram_oscillatoryScaleSet D L ε δ t) ?_ ?_ hm1
  · intro r hr
    obtain ⟨hr0,hr64,_,hr₃,hg,hs,he,hc⟩ := hAdm r hr
    exact HS t r ht0 htT ht1 hr0 hr64 hr₃ (hg.trans (min_le_right _ _))
      (hs.trans (min_le_right _ _)) he hJm m hm1
      (hc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr0.le))
  · intro r hr p hp
    obtain ⟨hr0,hr64,hr₁,_,hg,hs,he,hc⟩ := hAdm r hr
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hp
    have hσ := tb_sigma_mem ht0 hr0 (Finset.mem_range.mp hi)
    have hσI : (t/4+8*r*i) ∈ Icc (0:ℝ) t := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
    have hc' : 1/(m:ℝ) ≤ c₂*r := by
      have h : 1/(m:ℝ) ≤ 2/(m:ℝ) := by gcongr; norm_num
      exact h.trans (hc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr0.le))
    refine ⟨_,hσI,fun q ha hb => ?_⟩
    exact (HG t _ r ht0 htT hσ hr0 (by linarith) hr₁ (hg.trans (min_le_left _ _))
      (hs.trans (min_le_left _ _)) he hp q.1 q.2
      ((dist_comm _ _).le.trans (ha.trans hc')) ((dist_comm _ _).le.trans (hb.trans hc'))).2

end RieszChaos
