module
public import ThermalChaos.Partition.Split
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Infra.Green
public import ThermalChaos.Infra.OneSided
public import ThermalChaos.Infra.OneSided.Centered
public import ThermalChaos.Partition.Kernel.Decomposition
public import ThermalChaos.Stop.RowEst.Marks
public import ThermalChaos.Stop.RowEst.Moment
public import ThermalChaos.Stop.RowEst.Small

/-! Gate E2b, block A, row estimate part (3) for every small `a` (RW6).  Proof file for `row3_all_a`
(plan, `harness/blueprint/lean/StopProofs.lean`).  The smooth part `smoothGreen` is signed; it is shifted
by the constant `C/a` to a nonnegative kernel `K` (centering does not see constants). -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set Finset
open scoped ENNReal

/-- A measurable kernel with values in `[0, B]` is a `KernelData` with `b = B`, `v = B²`. -/
theorem kernelData_of_bounded {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (hm : Measurable (Function.uncurry h))
    (hsym : ∀ x y, h x y = h y x) (B : ℝ) (h0 : ∀ x y, 0 ≤ h x y) (hB : ∀ x y, h x y ≤ B)
    (hB0 : 0 ≤ B) : KernelData ν h B (B ^ 2) := by
  have hrow : ∀ x, Measurable (h x) := fun x => hm.comp (measurable_const.prodMk measurable_id)
  have hsq : ∀ x, Measurable (fun y => (h x y) ^ 2) := fun x => (hrow x).pow_const 2
  have hint : ∀ x, Integrable (h x) ν := fun x =>
    Integrable.of_bound (hrow x).aestronglyMeasurable B (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x y)]; exact hB x y)
  have hsqint : ∀ x, Integrable (fun y => (h x y) ^ 2) ν := fun x =>
    Integrable.of_bound (hsq x).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (h0 x y) (hB x y) 2)
  refine ⟨hB0, sq_nonneg B, hm, hsym, h0, hint, hsqint, ?_, ?_⟩
  · intro x
    show ∫ y, h x y ∂ν ≤ B
    have := integral_mono (hint x) (integrable_const B) (fun y => hB x y)
    simpa using this
  · intro x
    have := integral_mono (hsqint x) (integrable_const (B ^ 2))
      (fun y => pow_le_pow_left₀ (h0 x y) (hB x y) 2)
    simpa using this

/-- Constant shift invariance of `centered` for a bounded signed kernel. -/
theorem centered_shift_bdd {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (hm : Measurable (Function.uncurry h)) (B : ℝ)
    (hB : ∀ x y, |h x y| ≤ B) (k : ℝ) (x y : α) :
    centered ν (fun x y => h x y + k) x y = centered ν h x y := by
  have hrow : ∀ z, Measurable (h z) := fun z => hm.comp (measurable_const.prodMk measurable_id)
  have hint : ∀ z, Integrable (h z) ν := fun z =>
    Integrable.of_bound (hrow z).aestronglyMeasurable B (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact hB z w)
  have hrm : Measurable (rowMean ν h) := PartitionProofs.rowMean_meas' ν h hm
  have hrmB : ∀ z, |rowMean ν h z| ≤ B := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := h z) (C := B)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hB z w)
    simp only [probReal_univ, mul_one] at this
    rw [← Real.norm_eq_abs]
    exact this
  have hrmint : Integrable (rowMean ν h) ν :=
    Integrable.of_bound hrm.aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hrmB z)
  have hsh : ∀ z, rowMean ν (fun x y => h x y + k) z = rowMean ν h z + k := fun z => by
    unfold rowMean
    rw [integral_add (hint z) (integrable_const k)]
    simp
  have hI : ∫ z, rowMean ν (fun x y => h x y + k) z ∂ν = (∫ z, rowMean ν h z ∂ν) + k := by
    simp only [hsh]
    rw [integral_add hrmint (integrable_const k)]
    simp
  unfold centered
  beta_reduce
  rw [hI, hsh x, hsh y]
  ring

/-- Measurability of a partial kernel-sum `Bkernel` as a function of the configuration. -/
theorem bkernel_measurable {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) :
    Measurable (fun X : Fin n → α => Bkernel ν h N X) := by
  have hc := (OneSidedProofs.ob_centered_basic ν h b v hh).1
  unfold Bkernel
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_) _
  have h2 : Measurable (fun X : Fin n → α => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact hc.comp h2

/-- Full restriction: with all kernel values in `[0, b]` and `4|lam| b ≤ 1`, the restriction of the
tail array is void. -/
theorem restr_full {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (hle : ∀ x y, h x y ≤ b) {N : ℕ}
    (hN : 1 ≤ N) (lam : ℝ) (hlam : |lam| * b ≤ 1/4) :
    restrictedEvent ν h N lam 1 N = univ := by
  have hNr : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hqN : q N * (N:ℝ) = 1 := by unfold q; field_simp
  have hqpos : 0 ≤ q N := by unfold q; positivity
  have hb0 : 0 ≤ b := hh.b_nonneg
  have hcen : ∀ x y, |centered ν h x y| ≤ 2 * b := fun x y => by
    obtain ⟨h1, h2⟩ := centered_bounds_row ν h b v hh x y
    have := hle x y
    rw [abs_le]
    constructor <;> linarith
  apply Set.eq_univ_of_forall
  intro X
  unfold restrictedEvent
  show ∀ m : Fin N, zStep ν h N lam X m (X m) ≤ 1
  intro m
  unfold zStep
  have hc : (Finset.Iio m).card ≤ N := by
    have := Finset.card_le_univ (Finset.Iio m)
    simpa using this
  have hcard : ((Finset.Iio m).card : ℝ) ≤ N := by exact_mod_cast hc
  have hS : |∑ i ∈ Finset.Iio m, centered ν h (X i) (X m)| ≤ (N:ℝ) * (2 * b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hcen (X i) (X m)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by linarith)
  have e : |2 * lam * q N * ∑ i ∈ Finset.Iio m, centered ν h (X i) (X m)|
      = 2 * |lam| * q N * |∑ i ∈ Finset.Iio m, centered ν h (X i) (X m)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hqpos]
  have h2 : 2 * |lam| * q N * |∑ i ∈ Finset.Iio m, centered ν h (X i) (X m)|
      ≤ 2 * |lam| * q N * ((N:ℝ) * (2 * b)) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hqpos)
  have h3 : 2 * |lam| * q N * ((N:ℝ) * (2 * b)) = 4 * (|lam| * b) := by
    linear_combination (4 * |lam| * b) * hqN
  have hfin : |2 * lam * q N * ∑ i ∈ Finset.Iio m, centered ν h (X i) (X m)| ≤ 1 := by
    rw [e]; linarith
  exact le_trans (le_abs_self _) hfin

theorem row3_all_a (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∀ a : ℝ, 0 < a → a < 1/16 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∫⁻ X, ENNReal.ofReal (Real.exp (c * |Lval g a ρ X|)) ∂(Measure.pi fun _ : Fin N => mu g ρ)
          ≤ ENNReal.ofReal C := by
  intro a ha ha1
  obtain ⟨Cg, hCg, hgs⟩ := green_split g hg Cρ hCρ
  obtain ⟨hcd, hbd, hev, -⟩ := hgs a ha ha1
  obtain ⟨cO, CO, hcO, hCO, -, hOSE⟩ := one_sided_exponential.{0} 1 le_rfl
  have hmeasS : Measurable (smoothGreen g a) := hcd.continuous.measurable
  have hmeasU : Measurable (Function.uncurry fun x y : Position g => smoothGreen g a (x.val - y.val)) :=
    PartitionProofs.pair_meas g (smoothGreen g a) hmeasS
  set b : ℝ := 2 * Cg / a with hb_def
  have hb : 0 < b := by rw [hb_def]; positivity
  set K : Position g → Position g → ℝ := fun x y => smoothGreen g a (x.val - y.val) + Cg / a
    with hK_def
  have hKle : ∀ x y, K x y ≤ b := fun x y => by
    have := abs_le.1 (hbd (x.val - y.val))
    rw [hb_def, hK_def]
    simp only
    have e : 2 * Cg / a = Cg / a + Cg / a := by ring
    rw [e]
    linarith [this.2]
  have hK0 : ∀ x y, 0 ≤ K x y := fun x y => by
    have := abs_le.1 (hbd (x.val - y.val))
    rw [hK_def]
    simp only
    linarith [this.1]
  have hKsym : ∀ x y, K x y = K y x := fun x y => by
    rw [hK_def]
    simp only
    rw [← neg_sub, (hev _).1]
  have hKm : Measurable (Function.uncurry K) := hmeasU.add measurable_const
  -- shift identity: `Lval` is `Bkernel` of `K`
  have hL : ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, ∀ X : Fin N → Position g,
      Lval g a ρ X = Bkernel (mu g ρ) K N X := by
    intro ρ hρ N X
    haveI := mu_probability g Cρ ρ hρ
    unfold Lval Bkernel
    have e : ∀ i j : Fin N,
        centered (mu g ρ) (fun x y : Position g => smoothGreen g a (x.val - y.val)) (X i) (X j)
          = centered (mu g ρ) K (X i) (X j) := by
      intro i j
      exact (centered_shift_bdd (mu g ρ) _ hmeasU (Cg / a) (fun x y => hbd (x.val - y.val))
        (Cg / a) (X i) (X j)).symm
    simp only [e]
  refine ⟨min cO (1/4) / b, 2 * Real.exp (CO * (min cO (1/4) / b) ^ 2 * b ^ 2), ?_, ?_, 0, ?_⟩
  · have : 0 < min cO (1/4) := lt_min hcO (by norm_num)
    positivity
  · positivity
  intro ρ hρ N hN0 hN2
  set t : ℝ := min cO (1/4) / b with ht_def
  have ht : 0 < t := by rw [ht_def]; exact div_pos (lt_min hcO (by norm_num)) hb
  have htb : t * b = min cO (1/4) := by rw [ht_def]; exact div_mul_cancel₀ _ hb.ne'
  have htb1 : |t| * b ≤ cO := by rw [abs_of_pos ht, htb]; exact min_le_left _ _
  have htb2 : |t| * b ≤ 1/4 := by rw [abs_of_pos ht, htb]; exact min_le_right _ _
  have htneg1 : |-t| * b ≤ cO := by rw [abs_neg]; exact htb1
  have htneg2 : |-t| * b ≤ 1/4 := by rw [abs_neg]; exact htb2
  haveI := mu_probability g Cρ ρ hρ
  have hKD : KernelData (mu g ρ) K b (b ^ 2) :=
    kernelData_of_bounded (mu g ρ) K hKm hKsym b hK0 hKle hb.le
  have hN1 : 1 ≤ N := by omega
  have hres1 := restr_full (mu g ρ) K b (b ^ 2) hKD hKle hN1 t htb2
  have hres2 := restr_full (mu g ρ) K b (b ^ 2) hKD hKle hN1 (-t) htneg2
  have hO1 := hOSE (Position g) (mu g ρ) K b (b ^ 2) hKD N N hN1 le_rfl t htb1
  have hO2 := hOSE (Position g) (mu g ρ) K b (b ^ 2) hKD N N hN1 le_rfl (-t) htneg1
  rw [hres1, Measure.restrict_univ] at hO1
  rw [hres2, Measure.restrict_univ, neg_sq] at hO2
  have m1 : Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Real.exp (t * Bkernel (mu g ρ) K N X))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((bkernel_measurable (mu g ρ) K b (b ^ 2) hKD N N).const_mul t))
  have hpt : ∀ X : Fin N → Position g,
      ENNReal.ofReal (Real.exp (t * |Lval g a ρ X|))
        ≤ ENNReal.ofReal (Real.exp (t * Bkernel (mu g ρ) K N X))
          + ENNReal.ofReal (Real.exp ((-t) * Bkernel (mu g ρ) K N X)) := by
    intro X
    rw [hL ρ hρ N X, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 0 (Bkernel (mu g ρ) K N X) with hX | hX
    · rw [abs_of_nonneg hX]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hX]
      have e : t * -Bkernel (mu g ρ) K N X = (-t) * Bkernel (mu g ρ) K N X := by ring
      rw [e]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  calc ∫⁻ X, ENNReal.ofReal (Real.exp (t * |Lval g a ρ X|)) ∂(Measure.pi fun _ : Fin N => mu g ρ)
      ≤ ∫⁻ X, (ENNReal.ofReal (Real.exp (t * Bkernel (mu g ρ) K N X))
          + ENNReal.ofReal (Real.exp ((-t) * Bkernel (mu g ρ) K N X)))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) := lintegral_mono hpt
    _ = ∫⁻ X, ENNReal.ofReal (Real.exp (t * Bkernel (mu g ρ) K N X))
          ∂(Measure.pi fun _ : Fin N => mu g ρ)
        + ∫⁻ X, ENNReal.ofReal (Real.exp ((-t) * Bkernel (mu g ρ) K N X))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) := lintegral_add_left m1 _
    _ ≤ ENNReal.ofReal (Real.exp (CO * t ^ 2 * b ^ 2))
          + ENNReal.ofReal (Real.exp (CO * t ^ 2 * b ^ 2)) := add_le_add hO1 hO2
    _ = ENNReal.ofReal (2 * Real.exp (CO * t ^ 2 * b ^ 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

end ThermalChaos.StopProofs
