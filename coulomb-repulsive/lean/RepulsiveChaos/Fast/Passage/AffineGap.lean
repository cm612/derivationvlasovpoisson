module
public import RepulsiveChaos.Fast.Passage.Kinetic
public import RepulsiveChaos.Fast.Passage.Velocity

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem gap_sup_real {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Space d → ℝ), ConvexLip φ → ∀ (center : Space d) (R κ T : ℝ), 0 < κ → κ ≤ R →
      0 ≤ T → ∀ (Z Z' : ℝ → Space d), IntegrableOn Z' (Icc 0 T) →
      (∀ t ∈ Icc 0 T, Z t ∈ Metric.closedBall center R) →
      (∀ t ∈ Icc 0 T, Z t = Z 0 + ∫ s in Icc 0 t, Z' s) →
      ∀ ξ ∈ Metric.closedBall (0 : Space d) 1, ∀ α β, 0 ≤ α → α ≤ β → β ≤ T →
        IntegrableOn (fun t => metricEnergy φ center R κ (Z t) (Z' t)) (Icc α β) →
        ∀ τ₀ ∈ Icc α β, ∀ τ ∈ Icc α β,
        supportGap φ center ξ (Z τ) R ≤
          2*(κ+supportGap φ center ξ (Z τ₀) R)+2*C*(β-α)*∫ t in Icc α β,metricEnergy φ center R κ (Z t) (Z' t) := by
  obtain ⟨C,hC,h⟩ := gap_sup_bound d hd
  refine ⟨C,hC,?_⟩
  intro φ hφ center R κ T hκ hκR hT Z Z' hI hball hrepr ξ hξ α β hα hαβ hβ hE τ₀ hτ₀ τ hτ
  have hR : 0 ≤ R := hκ.le.trans hκR
  have hav (t : ℝ) : 0 ≤ metricEnergy φ center R κ (Z t) (Z' t) := metricEnergy_nn hd hφ center R κ hR hκ.le _ _
  have hgn : 0 ≤ supportGap φ center ξ (Z τ₀) R :=
    ((supportGap_facts hφ center hR (hball τ₀ ⟨hα.trans hτ₀.1,hτ₀.2.trans hβ⟩)).1 ξ hξ).1
  have hInt : 0 ≤ ∫ t in Icc α β,metricEnergy φ center R κ (Z t) (Z' t) := integral_nonneg hav
  have hB : 0 ≤ 2*C*(β-α) := by positivity
  have hh := h φ hφ center R κ T hκ hκR hT Z Z' hI hball hrepr ξ hξ α β hα hαβ hβ τ₀ hτ₀ τ hτ
  rw [← ofReal_integral_eq_lintegral_ofReal hE (Filter.Eventually.of_forall hav),← ENNReal.ofReal_mul hB,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hB hInt)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hh

theorem frameKappa_le_radius (p : StressParams) (hp : p.Valid) : 0 < metricKappa p ∧ metricKappa p ≤ metricRadius p := by
  have hN : (1:ℝ) ≤ p.N := by exact_mod_cast (le_trans (by decide : 1≤2) hp.1)
  have hD := hp.2.2.2.1
  unfold metricKappa metricRadius
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,Real.rpow_le_rpow_of_exponent_le hN (by linarith)⟩

theorem frameChi_compare_on_good {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1/2) (H s rho c K : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hgeom : FastGeometryAt c K) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i ≠ j) (he : retainedExcursion a H s rho i j e)
    (hfast : fastPassage p a H c i j e) (hext : fastExteriorGood a H c i j e) (b : Frame)
    (τ : ℝ) (hτ : τ ∈ Icc e.1 e.2) :
    min (frameChi a H e.1 b i) (frameChi a H e.2 b i) ≤ Real.exp (6*ProfileFamily.Cg+2*K)*frameChi a H τ b i ∧
    min (frameChi a H e.1 b i) (frameChi a H e.2 b i) ≤ Real.exp (6*ProfileFamily.Cg+2*K)*frameChi a H τ b j := by
  have h₁ : e.1 ∈ Icc e.1 e.2 := ⟨le_rfl,he.1.2.1.le⟩
  have hosc := (excursion_velocity_osc_at p a ha hσ H s rho c K hK hc hc1 hgeom hH hs hrho i j e hij he hfast hext τ hτ e.1 h₁).1
  have hg := (hgeom p a ha hσ H s rho hH hs hrho i j e hij he hfast hext τ hτ).2
  have hCg1 := (ProfileFamily.one_le : (1:ℝ) ≤ ProfileFamily.Cg)
  have haux (l : Fin n) (hl : ‖scaledV a H τ l-scaledV a H e.1 i‖ ≤ 6*ProfileFamily.Cg+2*K) :
      min (frameChi a H e.1 b i) (frameChi a H e.2 b i) ≤ Real.exp (6*ProfileFamily.Cg+2*K)*frameChi a H τ b l := by
    refine (min_le_left _ _).trans ?_
    unfold frameChi
    have h := velocityWeight_shift (scaledV a H e.1 i-frameVec b) (scaledV a H τ l-frameVec b)
    have heq : scaledV a H τ l-frameVec b-(scaledV a H e.1 i-frameVec b) =
      scaledV a H τ l-scaledV a H e.1 i := by abel
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) (velocityWeight_nonneg _))
  refine ⟨haux i (hosc.trans (by linarith)),haux j ?_⟩
  calc
    _ = ‖(scaledV a H τ j-scaledV a H τ i)+(scaledV a H τ i-scaledV a H e.1 i)‖ := by congr 1; abel
    _ ≤ ‖scaledV a H τ j-scaledV a H τ i‖+‖scaledV a H τ i-scaledV a H e.1 i‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_sub_rev (scaledV a H τ j)]
      change ‖scaledW a H τ i j‖+_ ≤ _
      linarith

end RepulsiveChaos
