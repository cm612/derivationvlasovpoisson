module

public import RieszChaos.ProofsB.InfoGram.OscillatoryInformation
public import RieszChaos.ProofsB.InfoGram.GridSpectral

/-! # Both actual Gram matrix bounds in one common parameter frame -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable def infoGram_scoreGram (μ : Measure Phase) [IsFiniteMeasure μ] (R : ℝ) (m : ℕ)
    (U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    Matrix (Fin (Fintype.card {x // x ∈ tbCentres R m}))
      (Fin (Fintype.card {x // x ∈ tbCentres R m})) ℝ :=
  fun i j => ⟪U (infoGram_bumpLp μ m (tbCen R m i)), U (infoGram_bumpLp μ m (tbCen R m j))⟫_ℝ

theorem infoGram_grid_gram_difference {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (R : ℝ) (m : ℕ) (t : ℝ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    infoGram_scoreGram (vlasovMeasure f 0) R m (U_t D.Ufam t) -
        infoGram_scoreGram (vlasovMeasure f 0) R m 1 =
      infoGram_bumpMatrix (vlasovMeasure f 0) R m
        (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.adjoint t) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  ext i j
  let u := U_t D.Ufam t
  let x := infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)
  let y := infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m j)
  change ⟪u x,u y⟫_ℝ - ⟪x,y⟫_ℝ = ⟪x,(ContinuousLinearMap.adjoint u) (u y)-y⟫_ℝ
  rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right]

/-- The two common spectral bounds and the oscillatory information
gain are simultaneous. The coefficient cI is determined before L or the
profile are chosen; only the mesh threshold depends on those choices. -/
theorem infoGram_actual_grid_certificate
    (F f₀ δ ε : ℝ) (hF : 0<F) (hf₀ : 0<f₀) (hδ : 0<δ) (hε : 0<ε) (hε' : ε≤1/32) :
    ∃ θ c C cI : ℝ, 0<θ ∧ 0<c ∧ 0<C ∧ 0<cI ∧
    ∀ {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f) (hf : PathLossProfile T f)
      (L CE E : ℝ) (hL : 0<L) (hCE₀ : 0≤CE) (hE : 0≤E)
      (hδθ : δ≤θ) (hlen : 8*Real.pi≤L*(2*ε))
      (hCE : ∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖≤CE)
      (hscore : ∀ s ∈ profileTimeInterval T, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • infoGram_axis‖≤E)
      (hupper : ∀ q ∈ closedBall (0:Phase) (2*(5+CE)+5), f 0 q≤F)
      (hlow : ∀ s ∈ profileTimeInterval T, ∀ q ∈ closedBall (0:Phase) (2*(5+CE)+7), f₀≤f s q),
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t : ℝ, ((Real.log m)^2)⁻¹≤t → t≤T → t≤1 →
      2*(δ+CE)*t≤θ → 2*E+2*L*(CE+δ)*t≤θ → 2*(1+E)*CE*t^2≤1/64 →
      ‖U_t D.Ufam t-1‖≤1/2 →
      (AEStronglyMeasurable (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) →
      let H₀ := infoGram_scoreGram (vlasovMeasure f 0) (5+CE) m 1
      let H₁ := infoGram_scoreGram (vlasovMeasure f 0) (5+CE) m (U_t D.Ufam t)
      matrixSpectralBounds c C H₀ ∧ matrixSpectralBounds c C H₁ ∧
      cI*L^2*t*Real.log m ≤ matrixHSSq (H₁-H₀) := by
  obtain ⟨θ,hθ,_,hInfo⟩ := infoGram_oscillatory_information
  let c := f₀*((1/2:ℝ)^3*tbW)^2*(f₀*tbW^2/4096)/4
  let C := 9*(F*tbW^2/64)/4
  let v := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3) / 32
  let cI := (v*(f₀*tbW^2/4^6)^4/(64^2*(F^2*tbW^4))/(4*Real.log 16))/4
  have hw := tbW_pos
  have h16 := Real.log_pos (show (1:ℝ)<16 by norm_num)
  refine ⟨θ,c,C,cI,hθ,by dsimp [c]; positivity,by dsimp [C]; positivity,
    by dsimp [cI,v]; positivity,?_⟩
  intro T f D hf L CE E hL hCE₀ hE hδθ hlen hCE hscore hupper hlow
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨m₀,h⟩ := hInfo D hf L CE E δ ε F f₀ hL hCE₀ hE hδ hε hε' hδθ hF hf₀ hlen hCE
    hscore hupper (fun s hs q hq => hlow s hs q (closedBall_subset_closedBall (by linarith) hq))
  refine ⟨m₀+1,?_⟩
  intro m hm t ht htT ht1 hGeom hSmall hErr hU hJm
  have hR : 0≤5+CE := by linarith only [hCE₀]
  have hm₁ : 1≤m := by omega
  obtain ⟨h₀,h₁⟩ := infoGram_grid_spectral hf (5+CE) hR hm₁ F f₀ hF hf₀ hupper
    (hlow 0 (tb_zero_mem hf.hT)) (U_t D.Ufam t) hU
  refine ⟨?_,?_,?_⟩
  · exact h₀
  · exact h₁
  · rw [infoGram_grid_gram_difference D]
    exact h m (by omega) t ht htT ht1 hGeom hSmall hErr hJm

end RieszChaos
