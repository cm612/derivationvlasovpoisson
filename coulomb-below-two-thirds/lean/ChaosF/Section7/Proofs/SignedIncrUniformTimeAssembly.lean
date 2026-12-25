module
public import ChaosF.Section7.Proofs.SignedIncrSegmentSupported
public import ChaosF.Section7.Proofs.SignedIncrUniformDerivativeCap

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal RealInnerProductSpace

/-- Integrate the displacement-linear force difference along a
monotone projected path. Only the nonzero differences need the
corresponding score bound. -/
theorem signed_incr_uniform_time_assembly (Bs : ℕ → ℝ) (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ζ : ℝ → ℝ), Cutoff ζ → CutoffBound Cf ζ →
    ∀ ε ρ : ℝ, 0 < ε → ε ≤ ρ →
    ∀ Kt : Pos → Pos, ContDiff ℝ (⊤ : ℕ∞) Kt →
    (∀ x, ‖fderiv ℝ Kt x‖ ≤ Bs 1*((ρ+‖x‖)^3)⁻¹) →
    ∀ (a b w B A : ℝ), 0 < w → 0 ≤ B → 0 ≤ A →
    ∀ (Y Q W : ℝ → Pos) (e : Pos), ‖e‖=1 →
    (∀ t ∈ Icc a b, ‖Q t‖ ≤ B) →
    (∀ θ ∈ Icc (0:ℝ) 1, ∃ g' : ℝ → ℝ,
      (∀ t ∈ Icc a b, HasDerivAt (fun u => inner ℝ e (Y u+θ • Q u)) (g' t) t) ∧
      ∀ t ∈ Icc a b, w ≤ g' t) →
    let K := fun x => coreForce ζ ε x-Kt x
    let D := fun t => K (Y t+Q t)-K (Y t)
    (∀ t ∈ Icc a b, D t = ∫ θ in Icc (0:ℝ) 1, fderiv ℝ K (Y t+θ • Q t) (Q t)) →
    IntegrableOn (fun t => inner ℝ (D t) (W t)) (Icc a b) →
    (∀ t ∈ Icc a b, D t ≠ 0 → ‖W t‖ ≤ A*w) →
    AEMeasurable (fun p : ℝ×ℝ => ENNReal.ofReal ‖fderiv ℝ K (Y p.1+p.2 • Q p.1)‖)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0:ℝ) 1))) →
    |∫ t in Icc a b, inner ℝ (D t) (W t)| ≤ C*A*B/ε^2 := by
  obtain ⟨C,hC,hcap⟩ := signed_incr_derivative_cap_uniform Bs Cf hCf
  refine ⟨C,hC,?_⟩
  intro ζ hζ hζb ε ρ hε hρ Kt hKt hKt' a b w B A hw hB hA Y Q W e he hQ hproj K D hseg hI hW hm
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have hJ : 0 ≤ C/(w*ε^2) := by positivity
  have hinner (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :
      (∫⁻ t, ENNReal.ofReal ‖fderiv ℝ K (Y t+θ • Q t)‖ ∂μ) ≤ ENNReal.ofReal (C/(w*ε^2)) := by
    obtain ⟨g',hd,hs⟩ := hproj θ hθ
    exact hcap ζ hζ hζb ε ρ hε hρ Kt hKt hKt' (fun t => Y t+θ • Q t) e he a b w hw g' hd hs
  have hμ : ∀ᵐ t ∂μ,t ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  refine (signed_incr_segment_cap_supported μ Y Q W D K B (A*w) (C/(w*ε^2)) hB
    (mul_nonneg hA hw.le) hJ (hμ.mono hQ) (hμ.mono hW) (hμ.mono hseg) hI hm hinner).trans_eq ?_
  field_simp [hw.ne',hε.ne']
  <;> ring

end ChaosF.S7
