module
public import RepulsiveChaos.Long.Affine.Passage

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB5 chain, one step) Integrating a pointwise step inequality over two probability laws: the
integral of `g'` against `μ` is bounded by the double integral of the link cost `k` (inner over `μ`, outer
over `ν`, as in `angleCost`), plus the slope term and the previous integral. -/
theorem chain_step_w (ν μ : Measure Pos) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (g g' s : Pos → ℝ) (k : Pos → Pos → ℝ)
    (hg : Continuous g) (hg' : Continuous g') (hs : Continuous s)
    (hk : Continuous (fun q : Pos × Pos => k q.1 q.2))
    (hgi : Integrable g ν) (hsi : Integrable s ν) (hg'i : Integrable g' μ)
    (hki : Integrable (fun q : Pos × Pos => k q.1 q.2) (ν.prod μ))
    (hstep : ∀ᵐ v ∂ν, ∀ᵐ w ∂μ, g' w ≤ k v w + s v + g v) :
    ∫ w, g' w ∂μ ≤ (∫ v, ∫ w, k v w ∂μ ∂ν) + (∫ v, s v ∂ν) + ∫ v, g v ∂ν := by
  have hmeas : MeasurableSet {q : Pos × Pos | g' q.2 ≤ k q.1 q.2 + s q.1 + g q.1} :=
    measurableSet_le ((hg'.measurable).comp measurable_snd)
      (((hk.measurable).add ((hs.measurable).comp measurable_fst)).add ((hg.measurable).comp measurable_fst))
  have hp : ∀ᵐ q ∂(ν.prod μ), g' q.2 ≤ k q.1 q.2 + s q.1 + g q.1 :=
    (Measure.ae_prod_iff_ae_ae hmeas).2 hstep
  have hA : Integrable (fun q : Pos × Pos => g' q.2) (ν.prod μ) := hg'i.comp_snd ν
  have hB : Integrable (fun q : Pos × Pos => s q.1) (ν.prod μ) := hsi.comp_fst μ
  have hC : Integrable (fun q : Pos × Pos => g q.1) (ν.prod μ) := hgi.comp_fst μ
  have hmono : ∫ q : Pos × Pos, g' q.2 ∂(ν.prod μ) ≤
      ∫ q : Pos × Pos, (k q.1 q.2 + s q.1 + g q.1) ∂(ν.prod μ) :=
    integral_mono_ae hA ((hki.add hB).add hC) hp
  have hsum : ∫ q : Pos × Pos, (k q.1 q.2 + s q.1 + g q.1) ∂(ν.prod μ) =
      (∫ q : Pos × Pos, k q.1 q.2 ∂(ν.prod μ)) + (∫ q : Pos × Pos, s q.1 ∂(ν.prod μ)) +
        ∫ q : Pos × Pos, g q.1 ∂(ν.prod μ) := by
    have e1 := integral_add (μ := ν.prod μ) (hki.add hB) hC
    have e2 := integral_add (μ := ν.prod μ) hki hB
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  rw [hsum, integral_prod _ hA, integral_prod _ hki, integral_prod _ hB, integral_prod _ hC] at hmono
  simpa [integral_const] using hmono

/-- (PB5/PB2/PB4 chain) Induction along a chain of probability laws `μ 0, μ 1, …`: the expected
integrand at stage `r` is bounded by its start value plus the sum of the link costs and slope terms. -/
theorem chain_induction_w (μ : ℕ → Measure Pos) [∀ t, IsProbabilityMeasure (μ t)]
    (g s : ℕ → Pos → ℝ) (k : ℕ → Pos → Pos → ℝ)
    (hg : ∀ t, Continuous (g t)) (hs : ∀ t, Continuous (s t))
    (hk : ∀ t, Continuous (fun q : Pos × Pos => k t q.1 q.2))
    (hgi : ∀ t, Integrable (g t) (μ t)) (hsi : ∀ t, Integrable (s t) (μ t))
    (hki : ∀ t, Integrable (fun q : Pos × Pos => k t q.1 q.2) ((μ t).prod (μ (t+1))))
    (hstep : ∀ t, ∀ᵐ v ∂(μ t), ∀ᵐ w ∂(μ (t+1)), g (t+1) w ≤ k t v w + s t v + g t v) (r : ℕ) :
    ∫ w, g r w ∂(μ r) ≤ ∫ w, g 0 w ∂(μ 0) +
      ∑ t ∈ Finset.range r, ((∫ v, ∫ w, k t v w ∂(μ (t+1)) ∂(μ t)) + ∫ v, s t v ∂(μ t)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := chain_step_w (μ r) (μ (r+1)) (g r) (g (r+1)) (s r) (k r) (hg r) (hg (r+1)) (hs r)
      (hk r) (hgi r) (hsi r) (hgi (r+1)) (hki r) (hstep r)
    rw [Finset.sum_range_succ]
    linarith

/-- (PB5 helper) `crossNorm` is continuous. -/
theorem crossNorm_continuous_w : Continuous (fun q : Pos × Pos => crossNorm q.1 q.2) := by
  unfold crossNorm
  fun_prop

/-- (PB5 helper) For unit vectors `|crossNorm x y| ≤ 1`. -/
theorem crossNorm_le_one_unit_w (x y : Pos) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |crossNorm x y| ≤ 1 := by
  rw [crossNorm_unit_sq_w x y hx hy]
  have h1 : (inner ℝ x y) ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm x y
    rw [hx, hy] at this
    nlinarith [abs_nonneg (inner ℝ x y), sq_abs (inner ℝ x y)]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sqrt_le_one]
  linarith [sq_nonneg (inner ℝ x y)]

/-- (PB5 core, abstract chain) If the directions travel along a chain of laws `μ 0 = δ_{x0}`,
`μ m = δ_{x1}`, then `crossNorm x0 x1 ≤ ∑_t ∫∫ crossNorm ∂μ(t+1) ∂μ t`: the sine distance between the ends is at most
the sum of the link costs (triangle inequality, induction). -/
theorem crossNorm_chain_w (m : ℕ) (μ : ℕ → Measure Pos) [∀ t, IsProbabilityMeasure (μ t)]
    (x0 x1 : Pos) (hx0 : ‖x0‖ = 1) (hunit : ∀ t, ∀ᵐ v ∂(μ t), ‖v‖ = 1)
    (h0 : μ 0 = Measure.dirac x0) (hm : μ m = Measure.dirac x1) :
    crossNorm x0 x1 ≤ ∑ t ∈ Finset.range m, ∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t) := by
  have hself : crossNorm x0 x0 = 0 := by
    rw [crossNorm_unit_sq_w x0 x0 hx0 hx0, real_inner_self_eq_norm_sq, hx0]
    norm_num
  have hcont : Continuous (fun w : Pos => crossNorm x0 w) := by
    unfold crossNorm; fun_prop
  -- a.e. unit norm on products
  have hprod : ∀ t, ∀ᵐ q ∂((μ t).prod (μ (t+1))), ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 := by
    intro t
    have hm1 : MeasurableSet {q : Pos × Pos | ‖q.1‖ = 1} :=
      (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet
    have hm2 : MeasurableSet {q : Pos × Pos | ‖q.2‖ = 1} :=
      (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const).measurableSet
    have e1 : ∀ᵐ q ∂((μ t).prod (μ (t+1))), ‖q.1‖ = 1 :=
      (Measure.ae_prod_iff_ae_ae hm1).2 ((hunit t).mono fun v hv => ae_of_all _ fun w => hv)
    have e2 : ∀ᵐ q ∂((μ t).prod (μ (t+1))), ‖q.2‖ = 1 :=
      (Measure.ae_prod_iff_ae_ae hm2).2 (ae_of_all _ fun v => (hunit (t+1)))
    exact e1.and e2
  have hgi : ∀ t, Integrable (fun w : Pos => crossNorm x0 w) (μ t) := by
    intro t
    refine Integrable.mono' (integrable_const (1:ℝ)) hcont.aestronglyMeasurable ?_
    filter_upwards [hunit t] with w hw
    simpa [Real.norm_eq_abs] using crossNorm_le_one_unit_w x0 w hx0 hw
  have hki : ∀ t, Integrable (fun q : Pos × Pos => crossNorm q.1 q.2) ((μ t).prod (μ (t+1))) := by
    intro t
    refine Integrable.mono' (integrable_const (1:ℝ)) crossNorm_continuous_w.aestronglyMeasurable ?_
    filter_upwards [hprod t] with q hq
    simpa [Real.norm_eq_abs] using crossNorm_le_one_unit_w q.1 q.2 hq.1 hq.2
  have hstep : ∀ t, ∀ᵐ v ∂(μ t), ∀ᵐ w ∂(μ (t+1)),
      (fun w : Pos => crossNorm x0 w) w ≤ (fun v w : Pos => crossNorm v w) v w + (fun _ => (0:ℝ)) v +
        (fun w : Pos => crossNorm x0 w) v := by
    intro t
    filter_upwards [hunit t] with v hv
    filter_upwards [hunit (t+1)] with w hw
    have := crossNorm_triangle_unit_w x0 v w hx0 hv hw
    show crossNorm x0 w ≤ crossNorm v w + 0 + crossNorm x0 v
    linarith
  have key := chain_induction_w μ (fun _ => fun w : Pos => crossNorm x0 w) (fun _ _ => (0:ℝ))
    (fun _ => fun v w : Pos => crossNorm v w)
    (fun _ => hcont) (fun _ => continuous_const) (fun _ => crossNorm_continuous_w)
    (fun t => hgi t) (fun _ => integrable_zero _ _ _) (fun t => hki t) hstep m
  rw [hm, h0] at key
  simp only [integral_dirac, hself, integral_zero, add_zero, zero_add] at key
  simpa using key

end RepulsiveChaos
