module
public import RepulsiveChaos.Fast.Metric.Defs
public import RepulsiveChaos.Fast.Metric.TrimBudget
public import RepulsiveChaos.Fast.Metric.Admissible
public import RepulsiveChaos.Fast.Metric.Energy
public import RepulsiveChaos.Fast.Metric.ACMetric
public import RepulsiveChaos.Fast.Metric.MarkedBall
public import RepulsiveChaos.Fast.Metric.MarkedDensity
public import RepulsiveChaos.Fast.Metric.MarkedIntegral

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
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
  obtain ⟨N₁,hball⟩ := marked_ball_membership D hD
  obtain ⟨C,hC,N₂,hcount⟩ := metricScaleCount_le D hD
  refine ⟨2*Real.exp 3*C,by positivity,max N₁ N₂,?_⟩
  intro n d p a hp hN ha P H s hd hH hs hJ c hc hb
  refine ⟨fun b hmem τ hτ i => hball p a hp ((le_max_left _ _).trans hN) ha P H s hH hs b (hb b hmem) τ hτ i,?_⟩
  have hNp : 0 < p.N := lt_of_lt_of_le (by decide : 0 < 2) ha.valid.1
  have hN' : 0 < (p.N:ℝ) := by exact_mod_cast hNp
  have hR : 0 < metricRadius p := by unfold metricRadius; positivity
  have hκ : 0 < metricKappa p := by unfold metricKappa; positivity
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH.choose_spec.2.1
  have hlam : 0 ≤ p.lam := by
    obtain ⟨_,_,_,_,_,_,_,hl,_,_,_⟩ := ha.valid
    exact hl.le
  let F (k : ℕ) : FrameTests d := ⟨c.frames, fun b => softmaxTest (c.test b) (frameCenter a P H b)
    (metricRadius p) ((2:ℝ)^k*metricKappa p)⟩
  have hF (k : ℕ) : (F k).Valid := softmax_frameTests_valid p a P H _ _ hR (by positivity) c hc
  have hI : IntegrableOn (fun τ => 2*Real.exp 3 *
      ∑ k ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)),
        ∑ b ∈ (F k).frames, actionDensity p a P H τ b ((F k).test b)) (Icc 0 (H*s)) := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro k _
    apply integrable_finsetSum
    intro b hmem
    exact ((action_facts p a ha P H s hH hs (F k) (hF k)).1 b hmem).1
  refine le_trans (integral_mono_of_nonneg ?_ hI ?_) ?_
  · exact Filter.Eventually.of_forall (fun τ => marked_density_nonneg p a P H τ c hc hlam)
  · exact Filter.Eventually.of_forall (fun τ => marked_density_le p a P H τ c hc hlam hHp)
  · refine (marked_integral_le p a ha P H s hd hH hs hJ c hc).trans ?_
    have hh := hcount p hp ((le_max_right _ _).trans hN)
    calc
      _ ≤ 2*Real.exp 3 * (C*logScale p.N) * stressJReal p a s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) ENNReal.toReal_nonneg
      _ = _ := by ring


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
  obtain ⟨C,hC,N₀,h⟩ := trim_frame_budget_select D hD
  exact ⟨C,hC,N₀,fun p a hp hN ha P H s rho hH hs hrho c hc => h p a hp hN ha P H s rho hH hs hrho c hc (fun _ _ _ => True)⟩

end RepulsiveChaos
