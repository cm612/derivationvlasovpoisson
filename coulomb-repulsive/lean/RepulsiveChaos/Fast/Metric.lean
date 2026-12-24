module
public import RepulsiveChaos.Fast.Metric.Defs
public import RepulsiveChaos.Fast.Metric.Admissible
public import RepulsiveChaos.Fast.Metric.Energy
public import RepulsiveChaos.Fast.Metric.ACMetric

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- F6: normalizers, supporting costs, and soft maximum Hessians.
The ball is closed compact; all integral normalizers are strictly positive. -/
theorem softmax_test_facts {d : ℕ} (hd : 1 ≤ d) (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) (hu : 0 < u) :
    AdmissibleTest (softmaxTest φ center R u) ∧
    ∀ z : Space d,
      IntegrableOn (fun ξ : Space d =>
        Real.exp ((inner ℝ ξ z-supportingCost φ center ξ R)/u)) (Metric.closedBall 0 1) ∧
      0 < (∫ ξ in Metric.closedBall (0:Space d) 1,
        Real.exp ((inner ℝ ξ z-supportingCost φ center ξ R)/u)) := by
  obtain ⟨hconv,hess⟩ := softmax_convexLip_hessian hd hφ center hR hu
  refine ⟨⟨hconv,softmax_contDiff hd hφ center hR hu,u⁻¹,inv_nonneg.mpr hu.le,hess⟩,?_⟩
  intro z
  exact (softmax_weight_facts hd hφ center hR hu z).2


/-- F6: metric lemma along AC curves specified by integral of their derivative.
At a.e. time the bound holds for every slope at once. -/
theorem convex_gap_metric (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Space d → ℝ), ConvexLip φ →
      ∀ (center : Space d) (R κ T : ℝ), 0 < κ → κ ≤ R → 0 ≤ T →
      ∀ (Z Z' : ℝ → Space d),
      IntegrableOn Z' (Icc 0 T) → (∀ t ∈ Icc 0 T, Z t ∈ Metric.closedBall center R) →
      (∀ t ∈ Icc 0 T, Z t=Z 0+(∫ s in Icc 0 t, Z' s)) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 T : Set ℝ)),
        ∀ ξ ∈ Metric.closedBall (0:Space d) 1,
          DifferentiableAt ℝ (fun u => gapMetric φ center ξ (Z u) R κ) t ∧
          |deriv (fun u => gapMetric φ center ξ (Z u) R κ) t|^2 ≤
            C*metricEnergy φ center R κ (Z t) (Z' t)) ∧
      ∀ ξ ∈ Metric.closedBall (0:Space d) 1, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        ENNReal.ofReal |gapMetric φ center ξ (Z b) R κ-gapMetric φ center ξ (Z a) R κ|^2 ≤
          ENNReal.ofReal (C*(b-a))*(∫⁻ t in Icc a b, ENNReal.ofReal (metricEnergy φ center R κ (Z t) (Z' t))) := by
  obtain ⟨C,hC,hder⟩ := gapMetric_deriv_bound hd
  refine ⟨C,hC,?_⟩
  intro φ hφ center R κ T hκ hκR hT Z Z' hZ' hball hrepr
  obtain ⟨hAC,_,hAE⟩ := curve_ae_differentiable hφ hT hZ' hrepr
  have hpoint : ∀ᵐ t ∂(volume.restrict (Icc 0 T : Set ℝ)),
      ∀ ξ ∈ Metric.closedBall (0:Space d) 1,
        DifferentiableAt ℝ (fun u => gapMetric φ center ξ (Z u) R κ) t ∧
        |deriv (fun u => gapMetric φ center ξ (Z u) R κ) t|^2 ≤
          C*metricEnergy φ center R κ (Z t) (Z' t) := by
    filter_upwards [hAE,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t ht hmem
    exact hder hφ center hκ hκR Z (Z' t) t ht.1 ht.2 (hball t hmem)
  refine ⟨hpoint,?_⟩
  intro ξ hξ
  exact ac_sq_increment hC.le (gapMetric_ac hφ center hκ hT hAC hball hξ)
    (fun t => metricEnergy φ center R κ (Z t) (Z' t)) (hpoint.mono fun t ht => (ht ξ hξ).2)


/-- F7: marked kinetic/chord bound; D3a ensures J finite. -/
theorem marked_metric_bound (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    p.D=D → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) H s,
    (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    ∀ c : FrameTests d, (∀ b ∈ c.frames, ConvexLip (c.test b)) →
    (∀ b ∈ c.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
      (∀ b ∈ c.frames, ∀ τ ∈ Icc 0 (H*s), ∀ i,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) ∧
      (∫ τ in Icc 0 (H*s), ∑ b ∈ c.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (c.test b) i +
          ∑ j, markedWeight p a H τ i j*metricChord p a P H τ b (c.test b) i j)) ≤
        C*logScale p.N*stressJReal p a s := by
  sorry

/-- F6: trimming far frames costs a polynomially negligible tail, using total
deep excursion count bound D2/V2. -/
theorem trim_frame_budget (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    p.D=D → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) H s rho,
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ c : FrameTests d, c.Valid →
      let c' := trimFrames p c
      levelBudget p a P H s rho c (fun _ _ _ => True) ≤
        levelBudget p a P H s rho c' (fun _ _ _ => True)+ENNReal.ofReal (C*ell p H*(p.k:ℝ)^2) := by
  sorry

end RepulsiveChaos
