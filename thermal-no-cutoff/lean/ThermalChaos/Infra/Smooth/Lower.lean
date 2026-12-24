module
public import ThermalChaos.Infra.GreenDefs
public import ThermalChaos.Setting.GeometryProofs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos MeasureTheory Set

/-- GF4. Algebra of the diagonal subtraction: `Σ_{i<j} c_ij = (Σ_{ij} c_ij − Σ_i c_ii)/2` for a symmetric array. -/
theorem gf_pair_sum_symm {N : ℕ} (c : Fin N → Fin N → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∑ i, ∑ j ∈ Finset.Ioi i, c i j = ((∑ i, ∑ j, c i j) - ∑ i, c i i) / 2 := by
  have hlow : ∑ i, ∑ j ∈ Finset.Iio i, c i j = ∑ i, ∑ j ∈ Finset.Ioi i, c i j := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j) (fun i j => by simp)]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by rw [hc i j]))
  have hsplit : ∀ i, ∑ j, c i j = ∑ j ∈ Finset.Iio i, c i j + c i i + ∑ j ∈ Finset.Ioi i, c i j := by
    intro i
    have hpt : ∀ j, c i j = (if j ∈ Finset.Iio i then c i j else 0) + (if j = i then c i j else 0)
        + (if j ∈ Finset.Ioi i then c i j else 0) := by
      intro j
      rcases lt_trichotomy j i with h | h | h
      · simp [Finset.mem_Iio, Finset.mem_Ioi, h, ne_of_lt h, not_lt.mpr h.le]
      · subst h
        simp
      · simp [Finset.mem_Iio, Finset.mem_Ioi, h, ne_of_gt h, not_lt.mpr h.le]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter]
    simp
  have hS : ∑ i, ∑ j, c i j = ∑ i, (∑ j ∈ Finset.Iio i, c i j + c i i + ∑ j ∈ Finset.Ioi i, c i j) :=
    Finset.sum_congr rfl (fun i _ => hsplit i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hS
  linarith [hlow]

/-- GF5. Pointwise bound of the centred kernel: `|centered μ h x y| ≤ 4B` if `|h| ≤ B` everywhere. -/
theorem gf_centered_bound {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (hm : Measurable (Function.uncurry h)) (B : ℝ) (hB : ∀ x y, |h x y| ≤ B)
    (x y : α) : |centered ν h x y| ≤ 4 * B := by
  have hr : ∀ z, |rowMean ν h z| ≤ B := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun w => h z w) (C := B)
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hB z w)
    simpa [rowMean, Real.norm_eq_abs, probReal_univ] using this
  have hM : |∫ z, rowMean ν h z ∂ν| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => rowMean ν h z) (C := B)
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hr z)
    simpa [Real.norm_eq_abs, probReal_univ] using this
  have h1 := abs_le.mp (hB x y)
  have h2 := abs_le.mp (hr x)
  have h3 := abs_le.mp (hr y)
  have h4 := abs_le.mp hM
  unfold centered
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- `smooth_B_lower` (K3 diagonal subtraction), with the inputs supplied as hypotheses:
the frozen `smooth_positive_form` (`hpos`), the bound `|smoothGreen| ≤ C0/a` (GE2), the evenness of `smoothGreen`
(GE3), measurability of the kernel (GE1), and the probability instance of `mu` (S2/S4). -/
theorem smooth_B_lower_of (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ)
    (hprob : ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → IsProbabilityMeasure (mu g ρ))
    (hpos : ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ (N : ℕ) (X : Fin N → Position g),
        0 ≤ ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j))
    (hbd : ∃ C0 : ℝ, 0 < C0 ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ x, |smoothGreen g a x| ≤ C0 / a)
    (heven : ∀ a : ℝ, 0 < a → a < 1/16 → ∀ x, smoothGreen g a (-x) = smoothGreen g a x)
    (hmeas : ∀ a : ℝ, 0 < a → a < 1/16 →
      Measurable (fun p : Position g × Position g => smoothGreen g a (p.1.val - p.2.val))) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 1 ≤ N → ∀ X : Fin N → Position g,
        -C/a ≤ Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val)) N X := by
  obtain ⟨C0, hC0, hbd'⟩ := hbd
  refine ⟨2 * C0, by linarith, ?_⟩
  intro a ha ha' ρ hρ N hN X
  haveI := hprob ρ hρ
  have hsumpos := hpos ρ hρ a ha ha' N X
  have hsym : ∀ x y : Position g, smoothGreen g a (x.val - y.val) = smoothGreen g a (y.val - x.val) := by
    intro x y
    rw [← neg_sub x.val y.val, heven a ha ha']
  have hcb : ∀ i j : Fin N, |centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j)|
      ≤ 4 * (C0 / a) :=
    fun i j => gf_centered_bound (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val))
      (hmeas a ha ha') (C0 / a) (fun x y => hbd' a ha ha' _) (X i) (X j)
  have hcsym : ∀ i j : Fin N, centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j)
      = centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X j) (X i) := by
    intro i j
    unfold centered
    beta_reduce
    rw [hsym (X i) (X j)]
    ring_nf
  have hpair := gf_pair_sum_symm (N := N)
    (fun i j => centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j)) hcsym
  beta_reduce at hpair
  have hdiag : ∑ i, centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X i)
      ≤ (N : ℝ) * (4 * (C0 / a)) := by
    calc ∑ i, centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X i)
        ≤ ∑ _i : Fin N, 4 * (C0 / a) :=
          Finset.sum_le_sum (fun i _ => (abs_le.mp (hcb i i)).2)
      _ = (N : ℝ) * (4 * (C0 / a)) := by simp [mul_comm]
  have hA : -(2 * (N : ℝ) * (C0 / a)) ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j) := by
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : (N : ℝ)⁻¹ * (-(2 * (N : ℝ) * (C0 / a))) = -(2 * C0) / a := by
    field_simp
  unfold Bkernel
  unfold q
  calc -(2 * C0) / a = (N : ℝ)⁻¹ * (-(2 * (N : ℝ) * (C0 / a))) := hq.symm
    _ ≤ (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
        centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j) :=
      mul_le_mul_of_nonneg_left hA (by positivity)

end ThermalChaos.GreenProofs
