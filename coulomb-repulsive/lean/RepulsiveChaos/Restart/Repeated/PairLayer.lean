module
public import RepulsiveChaos.Restart.Repeated.Impulse

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Tail integral of the layer-cake kernel: `∫_{x}^∞ 2 (ε+y)^{-3} dy = (ε+x)^{-2}`. -/
lemma tail_layer_integral {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ => 2*(ε+y)^(-3:ℝ)) (Ioi x) ∧
    ∫ y in Ioi x, 2*(ε+y)^(-3:ℝ) = (ε+x)^(-2:ℝ) := by
  have hpos : ∀ y, x ≤ y → 0 < ε + y := fun y hy => by linarith
  have hderiv : ∀ y ∈ Ici x, HasDerivAt (fun y : ℝ => -(ε+y)^(-2:ℝ))
      (2*(ε+y)^(-3:ℝ)) y := by
    intro y hy
    have h0 : 0 < ε + y := hpos y (Set.mem_Ici.1 hy)
    have h1 : HasDerivAt (fun y : ℝ => ε+y) 1 y := by
      simpa using (hasDerivAt_id y).const_add ε
    have h2 := ((h1.rpow_const (p := -2) (Or.inl h0.ne')).neg)
    convert h2 using 1
    norm_num
  have hg'pos : ∀ y ∈ Ioi x, 0 ≤ 2*(ε+y)^(-3:ℝ) := fun y hy =>
    mul_nonneg (by norm_num) (Real.rpow_nonneg (hpos y (le_of_lt hy)).le _)
  have hlim : Tendsto (fun y : ℝ => -(ε+y)^(-2:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := 2) (by norm_num)).comp
      (tendsto_atTop_add_const_left atTop ε tendsto_id)
    have h' := h.neg
    simpa using h'
  have hint : IntegrableOn (fun y : ℝ => 2*(ε+y)^(-3:ℝ)) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'pos hlim
  refine ⟨hint, ?_⟩
  have hcont : ContinuousWithinAt (fun y : ℝ => -(ε+y)^(-2:ℝ)) (Ici x) x :=
    (hderiv x (Set.mem_Ici.2 le_rfl)).continuousAt.continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun y hy => hderiv y (Ioi_subset_Ici le_rfl hy)) hint hlim]
  simp

/-- The one-dimensional layer-cake kernel evaluated at a nonnegative level. -/
lemma lintegral_layer_kernel {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    ∫⁻ y in Ioi 0, (Ioi x).indicator (fun y : ℝ => ENNReal.ofReal (2*(ε+y)^(-3:ℝ))) y =
      ENNReal.ofReal ((ε+x)^(-2:ℝ)) := by
  obtain ⟨hint, hval⟩ := tail_layer_integral hε hx
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_left hx]
  have hnn : (fun _ : ℝ => (0:ℝ)) ≤ᵐ[volume.restrict (Ioi x)] (fun y : ℝ => 2*(ε+y)^(-3:ℝ)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => by
      have h0 : 0 < ε + y := by linarith [mem_Ioi.1 hy]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg h0.le _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]


/-- Layer-cake identity for a singular kernel restricted to a set `E`: the lower integral of
`1_E (ε+X)^{-2}` against a finite measure is the `y`-integral of the masses `ν(E ∩ {X < y})`. -/
lemma layer_cake_mass {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (X : α → ℝ) (hX : Measurable X) (hX0 : ∀ a, 0 ≤ X a) (E : Set α) (hE : MeasurableSet E)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ a, ENNReal.ofReal (E.indicator (fun a => (ε + X a)^(-2:ℝ)) a) ∂ν =
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * ν (E ∩ {a | X a < y}) := by
  set S : Set (α × ℝ) := {p | p.1 ∈ E ∧ X p.1 < p.2} with hS
  set c : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) with hc
  let F : α → ℝ → ℝ≥0∞ := fun a y => S.indicator (fun p => c p.2) (a, y)
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {p : α × ℝ | p.1 ∈ E} := measurable_fst hE
    have h2 : MeasurableSet {p : α × ℝ | X p.1 < p.2} :=
      measurableSet_lt (hX.comp measurable_fst) measurable_snd
    exact h1.inter h2
  have hcm : Measurable (fun p : α × ℝ => c p.2) :=
    (((measurable_const.add measurable_snd).pow_const _).const_mul 2).ennreal_ofReal
  have hFm : Measurable (fun p : α × ℝ => F p.1 p.2) := hcm.indicator hSm
  have step1 : ∀ a, ENNReal.ofReal (E.indicator (fun a => (ε + X a)^(-2:ℝ)) a) =
      (∫⁻ y in Ioi (0:ℝ), F a y) := by
    intro a
    by_cases ha : a ∈ E
    · rw [indicator_of_mem ha]
      have hfun : (fun y => F a y) = (Ioi (X a)).indicator (fun y => c y) := by
        funext y
        by_cases h2 : X a < y <;> simp [F, hS, Set.indicator_apply, ha, h2, Set.mem_Ioi]
      rw [hfun, lintegral_layer_kernel hε (hX0 a)]
    · have hz : (fun y => F a y) = fun _ => 0 := by
        funext y
        simp [F, hS, Set.indicator_apply, ha]
      rw [hz]
      simp [Set.indicator, ha]
  calc ∫⁻ a, ENNReal.ofReal (E.indicator (fun a => (ε + X a)^(-2:ℝ)) a) ∂ν
      = ∫⁻ a, (∫⁻ y in Ioi (0:ℝ), F a y) ∂ν := lintegral_congr fun a => step1 a
    _ = ∫⁻ y in Ioi (0:ℝ), (∫⁻ a, F a y ∂ν) :=
        lintegral_lintegral_swap hFm.aemeasurable
    _ = ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (2*(ε+y)^(-3:ℝ)) * ν (E ∩ {a | X a < y}) := by
        apply lintegral_congr fun y => ?_
        have hfun : (fun a => F a y) = (E ∩ {a | X a < y}).indicator (fun _ => c y) := by
          funext a
          by_cases h1 : a ∈ E <;> by_cases h2 : X a < y <;>
            simp [F, hS, Set.indicator_apply, h1, h2]
        rw [hfun, lintegral_indicator_const (hE.inter (measurableSet_lt hX measurable_const))]

end RepulsiveChaos
