module
public import ThermalChaos.Infra.OneSided.Partition.Data
public import ThermalChaos.Infra.OneSided.Centered
public import Mathlib.Probability.Independence.Basic

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-- Measurability of a kernel evaluated at two coordinates of a finite tuple. -/
theorem oj_meas_pair {α : Type*} [MeasurableSpace α] (F : α → α → ℝ) (hF : Measurable (Function.uncurry F))
    {N : ℕ} (i j : Fin N) : Measurable (fun X : Fin N → α => F (X i) (X j)) :=
  have h2 : Measurable (fun X : Fin N → α => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  hF.comp h2

/-- A1. Constant shift invariance on the Coulomb kernel: `BG = Bkernel` of the shifted kernel. -/
theorem oj_BG_shift (g : Geometry) (ρ : Position g → ℝ) (N : ℕ) (C₁ b v : ℝ)
    [IsProbabilityMeasure (mu g ρ)]
    (hk : KernelData (mu g ρ) (fun x y => green g (x.val - y.val) + C₁) b v)
    (X : Fin N → Position g) :
    BG g ρ X = Bkernel (mu g ρ) (fun x y => green g (x.val - y.val) + C₁) N X := by
  have hfun : (fun x y : Position g => green g (x.val - y.val)) =
      fun x y => (green g (x.val - y.val) + C₁) + -C₁ := by
    funext x y; ring
  have e : ∀ i j : Fin N, centered (mu g ρ) (fun x y : Position g => green g (x.val - y.val)) (X i) (X j) =
      centered (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) (X i) (X j) := by
    intro i j
    rw [hfun]
    exact ob_centered_shift (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) b v hk (-C₁) (X i) (X j)
  unfold BG Bkernel
  simp only [e]

/-- Lower bound for a Bkernel with nonnegative kernel: `centered ≥ -2b` summed with the factor `q N`. -/
theorem oj_Bkernel_lower {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (N : ℕ) {n : ℕ} (X : Fin n → α) :
    -(q N * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, 2 * b) ≤ Bkernel ν h N X := by
  unfold Bkernel
  have hq : 0 ≤ q N := by unfold q; positivity
  have hsum : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (-2 * b) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (ob_centered_basic ν h b v hh).2 (X i) (X j) |>.2
  have e : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (-2 * b) = -∑ i : Fin n, ∑ j ∈ Finset.Ioi i, 2 * b := by
    simp [Finset.sum_neg_distrib]
  have hm := mul_le_mul_of_nonneg_left hsum hq
  rw [e, mul_neg] at hm
  linarith

/-- A2. Uniform lower bound for `BG` (for fixed `N`). -/
theorem oj_BG_lower (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    ∃ K : ℝ, ∀ X : Fin N → Position g, -K ≤ BG g ρ X := by
  obtain ⟨C₁, b, v, -, -, -, hk⟩ := oj_kernelData_green g hg Cρ hC
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  refine ⟨q N * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, 2 * b, fun X => ?_⟩
  rw [oj_BG_shift g ρ N C₁ b v (hk ρ hρ) X]
  exact oj_Bkernel_lower _ _ b v (hk ρ hρ) N X

/-- A3. Measurability of `BG`. -/
theorem oj_BG_measurable (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Measurable (fun X : Fin N → Position g => BG g ρ X) := by
  obtain ⟨C₁, b, v, -, -, -, hk⟩ := oj_kernelData_green g hg Cρ hC
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hm := (ob_centered_basic (mu g ρ) _ b v (hk ρ hρ)).1
  have hfun : (fun X : Fin N → Position g => BG g ρ X) =
      fun X => Bkernel (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) N X :=
    funext (oj_BG_shift g ρ N C₁ b v (hk ρ hρ))
  rw [hfun]
  have hs : Measurable (fun X : Fin N → Position g => ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
      centered (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) (X i) (X j)) := by
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact oj_meas_pair _ hm i j
  unfold Bkernel
  exact hs.const_mul _

/-- A4 helper. Exponential of a bounded-below measurable function is integrable (probability measure). -/
theorem oj_exp_integrable_of_bound {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (F : α → ℝ) (hF : AEStronglyMeasurable F P) (K s : ℝ) (hs : 0 ≤ s) (hK : ∀ x, -K ≤ F x) :
    Integrable (fun x => Real.exp (-s * F x)) P := by
  refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hF.const_mul (-s)))
    (Real.exp (s * K))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  nlinarith [hK x, hs]

/-- A5 helper. The law of `(W i, W j)` under a product measure, `i ≠ j`. -/
theorem oj_pair_map {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Measure.map (fun W : Fin N → α => (W i, W j)) (Measure.pi fun _ : Fin N => μ) = μ.prod μ := by
  have hind := (iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ => (id : α → α))
    (fun _ => aemeasurable_id)).indepFun hij
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 hind
  have h1 := (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
  have h2 := (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq
  change Measure.map (fun W : Fin N → α => (W i, W j)) _ =
    Measure.prod (Measure.map (fun W : Fin N → α => W i) _) (Measure.map (fun W : Fin N → α => W j) _) at hmap
  rw [h1, h2] at hmap
  exact hmap

/-- A5. For `i ≠ j`, the centred pair function of two distinct coordinates is integrable with mean zero. -/
theorem oj_pair_centered {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun W : Fin N → α => centered ν h (W i) (W j)) (Measure.pi fun _ : Fin N => ν) ∧
      ∫ W : Fin N → α, centered ν h (W i) (W j) ∂(Measure.pi fun _ : Fin N => ν) = 0 := by
  obtain ⟨hF, -⟩ := ob_centered_basic ν h b v hh
  have hrow := fun x => ob_centered_row ν h b v hh x
  have hmeas : Measurable (fun W : Fin N → α => (W i, W j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hpair := oj_pair_map ν hij
  have hkey : Integrable (Function.uncurry (centered ν h)) (ν.prod ν) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => (hrow x).1, ?_⟩
    have hmeasN : Measurable (fun x => ∫ y, ‖centered ν h x y‖ ∂ν) :=
      (hF.norm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    refine Integrable.mono' (integrable_const (4 * b)) hmeasN.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hnn : 0 ≤ ∫ y, ‖centered ν h x y‖ ∂ν := integral_nonneg fun y => norm_nonneg _
    show |∫ y, ‖centered ν h x y‖ ∂ν| ≤ 4 * b
    rw [abs_of_nonneg hnn]
    simp only [Real.norm_eq_abs]
    exact (hrow x).2.2.1
  have hI : Integrable (fun W : Fin N → α => centered ν h (W i) (W j)) (Measure.pi fun _ : Fin N => ν) := by
    have : Integrable (Function.uncurry (centered ν h)) (Measure.map (fun W : Fin N → α => (W i, W j))
        (Measure.pi fun _ : Fin N => ν)) := by
      rw [hpair]; exact hkey
    exact (integrable_map_measure hF.aestronglyMeasurable hmeas.aemeasurable).1 this
  refine ⟨hI, ?_⟩
  have hmap : ∫ W : Fin N → α, centered ν h (W i) (W j) ∂(Measure.pi fun _ : Fin N => ν) =
      ∫ p, Function.uncurry (centered ν h) p ∂(Measure.map (fun W : Fin N → α => (W i, W j))
        (Measure.pi fun _ : Fin N => ν)) := by
    rw [integral_map hmeas.aemeasurable hF.aestronglyMeasurable]; rfl
  rw [hmap, hpair, integral_prod _ hkey]
  simp [fun x => (hrow x).2.1]

/-- A6. Integrability of `exp(−s BG)` and the Jensen lower bound `1 ≤ E exp(−s BG)`. -/
theorem oj_integrable_lower (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun X : Fin N → Position g => Real.exp (-s * BG g ρ X))
        (Measure.pi fun _ => mu g ρ) ∧
      1 ≤ ∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ) := by
  obtain ⟨C₁, b, v, -, -, -, hk⟩ := oj_kernelData_green g hg Cρ hC
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hkρ := hk ρ hρ
  obtain ⟨K, hK⟩ := oj_BG_lower g hg Cρ hC ρ hρ N
  have hmeas := oj_BG_measurable g hg Cρ hC ρ hρ N
  have hfun : (fun X : Fin N → Position g => BG g ρ X) =
      fun X => q N * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        centered (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) (X i) (X j) :=
    funext fun X => by
      rw [oj_BG_shift g ρ N C₁ b v hkρ X]
      unfold Bkernel
      rfl
  have hBint : Integrable (fun X : Fin N → Position g => BG g ρ X) (Measure.pi fun _ => mu g ρ) := by
    rw [hfun]
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => ?_
    exact (oj_pair_centered (mu g ρ) _ b v hkρ (Finset.mem_Ioi.mp hj).ne).1
  have hint : ∀ i : Fin N, Integrable (fun X : Fin N → Position g => ∑ j ∈ Finset.Ioi i,
      centered (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) (X i) (X j))
      (Measure.pi fun _ => mu g ρ) := fun i =>
    integrable_finsetSum _ fun j hj => (oj_pair_centered (mu g ρ) _ b v hkρ (Finset.mem_Ioi.mp hj).ne).1
  have hmean : ∫ X : Fin N → Position g, BG g ρ X ∂(Measure.pi fun _ => mu g ρ) = 0 := by
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∫ X : Fin N → Position g, ∑ j ∈ Finset.Ioi i,
        centered (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) (X i) (X j)
          ∂(Measure.pi fun _ => mu g ρ) = 0 := fun i _ => by
      rw [integral_finsetSum _ fun j hj => (oj_pair_centered (mu g ρ) _ b v hkρ (Finset.mem_Ioi.mp hj).ne).1]
      exact Finset.sum_eq_zero fun j hj =>
        (oj_pair_centered (mu g ρ) _ b v hkρ (Finset.mem_Ioi.mp hj).ne).2
    rw [hfun, integral_const_mul, integral_finsetSum _ fun i _ => hint i, Finset.sum_eq_zero hz, mul_zero]
  have hexp : Integrable (fun X : Fin N → Position g => Real.exp (-s * BG g ρ X))
      (Measure.pi fun _ => mu g ρ) :=
    oj_exp_integrable_of_bound _ _ hmeas.aestronglyMeasurable K s hs hK
  refine ⟨hexp, ?_⟩
  have hL : Integrable (fun X : Fin N → Position g => -s * BG g ρ X + 1) (Measure.pi fun _ => mu g ρ) :=
    (hBint.const_mul (-s)).add (integrable_const 1)
  calc (1 : ℝ) = ∫ X : Fin N → Position g, (-s * BG g ρ X + 1) ∂(Measure.pi fun _ => mu g ρ) := by
        rw [integral_add (hBint.const_mul (-s)) (integrable_const 1), integral_const_mul, hmean,
          integral_const]
        simp
    _ ≤ ∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ) :=
        integral_mono hL hexp fun X => Real.add_one_le_exp _

end ThermalChaos.OneSidedProofs
