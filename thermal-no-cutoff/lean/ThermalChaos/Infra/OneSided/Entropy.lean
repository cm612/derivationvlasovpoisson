module
public import ThermalChaos.Infra.OneSidedDefs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

universe u

/-! ## Entropy helpers (OF) -/

theorem of_int_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

theorem of_mul_bd {u v K1 K2 : ℝ} (hu : |u| ≤ K1) (hv : |v| ≤ K2) (hK1 : 0 ≤ K1) :
    |u * v| ≤ K1 * K2 := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) hK1

theorem of_mean_bd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf : Integrable f P) (a A : ℝ) (h : ∀ ω, a ≤ f ω ∧ f ω ≤ A) :
    a ≤ ∫ ω, f ω ∂P ∧ ∫ ω, f ω ∂P ≤ A := by
  constructor
  · have := integral_mono (integrable_const a) hf (fun ω => (h ω).1)
    simpa using this
  · have := integral_mono hf (integrable_const A) (fun ω => (h ω).2)
    simpa using this

/-- Bounds for `t ∈ [a, A]`, `0 < a`: `|t| ≤ |a| + |A|` and `|log t| ≤ |log a| + |log A|`. -/
theorem of_bounds_pt {a A t : ℝ} (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ A) :
    |t| ≤ |a| + |A| ∧ |Real.log t| ≤ |Real.log a| + |Real.log A| := by
  have ht : 0 < t := lt_of_lt_of_le ha h1
  constructor
  · exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg A], by linarith [le_abs_self A, abs_nonneg a]⟩
  · have hla : Real.log a ≤ Real.log t := Real.log_le_log ha h1
    have hlt : Real.log t ≤ Real.log A := Real.log_le_log ht h2
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log A)],
      by linarith [le_abs_self (Real.log A), abs_nonneg (Real.log a)]⟩

/-- Scalar Gibbs inequality: `u log u - u log w - u + w ≥ 0` for `u, w > 0`. -/
theorem of_gibbs_scalar {u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    0 ≤ u * Real.log u - u * Real.log w - u + w := by
  have h := Real.log_le_sub_one_of_pos (div_pos hw hu)
  rw [Real.log_div hw.ne' hu.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h hu.le
  have h2 : u * (w / u - 1) = w - u := by field_simp
  nlinarith [h1, h2]

/-- OF2. Convexity of entropy under mixtures (Gibbs route). -/
theorem of_mixture_proof {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (Y : α × β → ℝ) (hY : Measurable Y) (a A : ℝ) (ha : 0 < a)
    (hb : ∀ p, a ≤ Y p ∧ Y p ≤ A) :
    entropyFunctional ν (fun y => ∫ x, Y (x, y) ∂μ) ≤ ∫ x, entropyFunctional ν (fun y => Y (x, y)) ∂μ := by
  obtain ⟨m, hm⟩ : ∃ m : α → ℝ, ∀ x, m x = ∫ y, Y (x, y) ∂ν := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : β → ℝ, ∀ y, M y = ∫ x, Y (x, y) ∂μ := ⟨_, fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∫ p, Y p ∂(μ.prod ν) := ⟨_, rfl⟩
  have hbd : ∀ t, a ≤ t → t ≤ A → |t| ≤ |a| + |A| ∧ |Real.log t| ≤ |Real.log a| + |Real.log A| :=
    fun t h1 h2 => of_bounds_pt ha h1 h2
  have hK1 : 0 ≤ |a| + |A| := by positivity
  have hK2 : 0 ≤ |Real.log a| + |Real.log A| := by positivity
  have hYint : Integrable Y (μ.prod ν) :=
    of_int_bdd _ hY (|a| + |A|) (fun p => (hbd (Y p) (hb p).1 (hb p).2).1)
  have hYlog : Integrable (fun p => Y p * Real.log (Y p)) (μ.prod ν) :=
    of_int_bdd _ (hY.mul (Real.measurable_log.comp hY)) ((|a| + |A|) * (|Real.log a| + |Real.log A|))
      (fun p => of_mul_bd (hbd (Y p) (hb p).1 (hb p).2).1 (hbd (Y p) (hb p).1 (hb p).2).2 hK1)
  -- measurability of the marginal means
  have hmeas_m : Measurable m := by
    have hU : Function.uncurry (fun x y => Y (x, y)) = Y := by funext p; rfl
    have hS : StronglyMeasurable (Function.uncurry (fun x y => Y (x, y))) := by
      rw [hU]; exact hY.stronglyMeasurable
    have := hS.integral_prod_right (ν := ν)
    have hm' : m = fun x => ∫ y, Y (x, y) ∂ν := funext hm
    rw [hm']; exact this.measurable
  have hmeas_M : Measurable M := by
    have hU : Function.uncurry (fun y x => Y (x, y)) = Y ∘ Prod.swap := by funext p; rfl
    have hS : StronglyMeasurable (Function.uncurry (fun y x => Y (x, y))) := by
      rw [hU]; exact (hY.comp measurable_swap).stronglyMeasurable
    have := hS.integral_prod_right (ν := μ)
    have hM' : M = fun y => ∫ x, Y (x, y) ∂μ := funext hM
    rw [hM']; exact this.measurable
  -- pointwise bounds of the marginal means
  have hmb : ∀ x, a ≤ m x ∧ m x ≤ A := by
    intro x
    rw [hm x]
    exact of_mean_bd ν _ (of_int_bdd ν (hY.comp (measurable_const.prodMk measurable_id)) (|a| + |A|)
      (fun y => (hbd _ (hb (x, y)).1 (hb (x, y)).2).1)) a A (fun y => hb (x, y))
  have hMb : ∀ y, a ≤ M y ∧ M y ≤ A := by
    intro y
    rw [hM y]
    exact of_mean_bd μ _ (of_int_bdd μ (hY.comp (measurable_id.prodMk measurable_const)) (|a| + |A|)
      (fun x => (hbd _ (hb (x, y)).1 (hb (x, y)).2).1)) a A (fun x => hb (x, y))
  have hEb : a ≤ E ∧ E ≤ A := by
    rw [hE]; exact of_mean_bd _ Y hYint a A hb
  have hE0 : 0 < E := lt_of_lt_of_le ha hEb.1
  have eEm : ∫ x, m x ∂μ = E := by
    rw [hE, integral_prod Y hYint]; simp only [hm]
  have eEM : ∫ y, M y ∂ν = E := by
    rw [hE, integral_prod_symm Y hYint]; simp only [hM]
  -- integrability of the pieces on the product
  have hmp : Measurable fun p : α × β => m p.1 := hmeas_m.comp measurable_fst
  have hMp : Measurable fun p : α × β => M p.2 := hmeas_M.comp measurable_snd
  have hmlog : Measurable fun p : α × β => Real.log (m p.1) := Real.measurable_log.comp hmp
  have hMlog : Measurable fun p : α × β => Real.log (M p.2) := Real.measurable_log.comp hMp
  have i2 : Integrable (fun p : α × β => Y p * Real.log (m p.1)) (μ.prod ν) :=
    of_int_bdd _ (hY.mul hmlog) ((|a| + |A|) * (|Real.log a| + |Real.log A|)) (fun p =>
      of_mul_bd (hbd (Y p) (hb p).1 (hb p).2).1 (hbd (m p.1) (hmb p.1).1 (hmb p.1).2).2 hK1)
  have i3 : Integrable (fun p : α × β => Y p * Real.log (M p.2)) (μ.prod ν) :=
    of_int_bdd _ (hY.mul hMlog) ((|a| + |A|) * (|Real.log a| + |Real.log A|)) (fun p =>
      of_mul_bd (hbd (Y p) (hb p).1 (hb p).2).1 (hbd (M p.2) (hMb p.2).1 (hMb p.2).2).2 hK1)
  have imM : Integrable (fun p : α × β => m p.1 * M p.2) (μ.prod ν) :=
    of_int_bdd _ (hmp.mul hMp) ((|a| + |A|) * (|a| + |A|)) (fun p =>
      of_mul_bd (hbd (m p.1) (hmb p.1).1 (hmb p.1).2).1 (hbd (M p.2) (hMb p.2).1 (hMb p.2).2).1 hK1)
  have i6 : Integrable (fun p : α × β => m p.1 * M p.2 / E) (μ.prod ν) := imM.div_const E
  have i4 : Integrable (fun p : α × β => Y p * Real.log E) (μ.prod ν) :=
    hYint.mul_const _
  have i5 : Integrable (fun p : α × β => Y p) (μ.prod ν) := hYint
  -- pointwise Gibbs inequality
  have hG : ∀ p : α × β, 0 ≤ Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)
      + Y p * Real.log E - Y p + m p.1 * M p.2 / E := by
    intro p
    have hu : 0 < Y p := lt_of_lt_of_le ha (hb p).1
    have hmp0 : 0 < m p.1 := lt_of_lt_of_le ha (hmb p.1).1
    have hMp0 : 0 < M p.2 := lt_of_lt_of_le ha (hMb p.2).1
    have hw : 0 < m p.1 * M p.2 / E := by positivity
    have key := of_gibbs_scalar hu hw
    have hlw : Real.log (m p.1 * M p.2 / E) = Real.log (m p.1) + Real.log (M p.2) - Real.log E := by
      rw [Real.log_div (by positivity) hE0.ne', Real.log_mul hmp0.ne' hMp0.ne']
    rw [hlw] at key
    linarith [key]
  have hIG : 0 ≤ ∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)
      + Y p * Real.log E - Y p + m p.1 * M p.2 / E) ∂(μ.prod ν) :=
    integral_nonneg hG
  -- evaluate the integral term by term
  have eT2 : ∫ p, Y p * Real.log (m p.1) ∂(μ.prod ν) = ∫ x, m x * Real.log (m x) ∂μ := by
    rw [integral_prod _ i2]
    simp only [integral_mul_const, ← hm]
  have eT3 : ∫ p, Y p * Real.log (M p.2) ∂(μ.prod ν) = ∫ y, M y * Real.log (M y) ∂ν := by
    rw [integral_prod_symm _ i3]
    simp only [integral_mul_const, ← hM]
  have eT4 : ∫ p, Y p * Real.log E ∂(μ.prod ν) = E * Real.log E := by
    rw [integral_mul_const, ← hE]
  have eT6 : ∫ p, m p.1 * M p.2 / E ∂(μ.prod ν) = E := by
    rw [integral_div, integral_prod_mul m M, eEm, eEM]
    field_simp
  have eT5 : ∫ p, Y p ∂(μ.prod ν) = E := hE.symm
  have j1 : Integrable (fun p : α × β => Y p * Real.log (Y p) - Y p * Real.log (m p.1)) (μ.prod ν) :=
    hYlog.sub i2
  have j2 : Integrable (fun p : α × β => Y p * Real.log (Y p) - Y p * Real.log (m p.1)
      - Y p * Real.log (M p.2)) (μ.prod ν) := j1.sub i3
  have j3 : Integrable (fun p : α × β => Y p * Real.log (Y p) - Y p * Real.log (m p.1)
      - Y p * Real.log (M p.2) + Y p * Real.log E) (μ.prod ν) := j2.add i4
  have j4 : Integrable (fun p : α × β => Y p * Real.log (Y p) - Y p * Real.log (m p.1)
      - Y p * Real.log (M p.2) + Y p * Real.log E - Y p) (μ.prod ν) := j3.sub i5
  have s1 : ∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1)) ∂(μ.prod ν) =
      (∫ p, Y p * Real.log (Y p) ∂(μ.prod ν)) - ∫ p, Y p * Real.log (m p.1) ∂(μ.prod ν) :=
    integral_sub hYlog i2
  have s2 : ∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)) ∂(μ.prod ν) =
      (∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1)) ∂(μ.prod ν)) -
        ∫ p, Y p * Real.log (M p.2) ∂(μ.prod ν) :=
    integral_sub j1 i3
  have s3 : ∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)
      + Y p * Real.log E) ∂(μ.prod ν) =
      (∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)) ∂(μ.prod ν)) +
        ∫ p, Y p * Real.log E ∂(μ.prod ν) :=
    integral_add j2 i4
  have s4 : ∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)
      + Y p * Real.log E - Y p) ∂(μ.prod ν) =
      (∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)
        + Y p * Real.log E) ∂(μ.prod ν)) - ∫ p, Y p ∂(μ.prod ν) :=
    integral_sub j3 i5
  have s5 : ∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)
      + Y p * Real.log E - Y p + m p.1 * M p.2 / E) ∂(μ.prod ν) =
      (∫ p, (Y p * Real.log (Y p) - Y p * Real.log (m p.1) - Y p * Real.log (M p.2)
        + Y p * Real.log E - Y p) ∂(μ.prod ν)) + ∫ p, m p.1 * M p.2 / E ∂(μ.prod ν) :=
    integral_add j4 i6
  -- the right-hand side
  have hA : Integrable (fun x => ∫ y, Y (x, y) * Real.log (Y (x, y)) ∂ν) μ := hYlog.integral_prod_left
  have hB : Integrable (fun x => m x * Real.log (m x)) μ := by
    have hmeas : Measurable fun x => m x * Real.log (m x) :=
      hmeas_m.mul (Real.measurable_log.comp hmeas_m)
    exact of_int_bdd μ hmeas ((|a| + |A|) * (|Real.log a| + |Real.log A|)) (fun x =>
      of_mul_bd (hbd (m x) (hmb x).1 (hmb x).2).1 (hbd (m x) (hmb x).1 (hmb x).2).2 hK1)
  have hI : ∫ x, ∫ y, Y (x, y) * Real.log (Y (x, y)) ∂ν ∂μ = ∫ p, Y p * Real.log (Y p) ∂(μ.prod ν) :=
    (integral_prod _ hYlog).symm
  unfold entropyFunctional
  simp only [← hM, ← hm]
  rw [integral_sub hA hB, hI, eEM]
  linarith [hIG, s1, s2, s3, s4, s5, eT2, eT3, eT4, eT5, eT6]

/-- Bounded measurable `g ∈ [a, A]` has `g log g` integrable. -/
theorem of_mlog_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (g : Ω → ℝ)
    (hg : Measurable g) (a A : ℝ) (ha : 0 < a) (hb : ∀ ω, a ≤ g ω ∧ g ω ≤ A) :
    Integrable (fun ω => g ω * Real.log (g ω)) P :=
  of_int_bdd P (hg.mul (Real.measurable_log.comp hg)) ((|a| + |A|) * (|Real.log a| + |Real.log A|))
    (fun ω => of_mul_bd (of_bounds_pt ha (hb ω).1 (hb ω).2).1 (of_bounds_pt ha (hb ω).1 (hb ω).2).2
      (by positivity))

theorem of_marg_snd_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (ν : Measure β) [SFinite ν]
    (Y : α × β → ℝ) (hY : Measurable Y) : Measurable (fun x => ∫ y, Y (x, y) ∂ν) := by
  have hS : StronglyMeasurable (Function.uncurry (fun x y => Y (x, y))) := by
    have hU : Function.uncurry (fun x y => Y (x, y)) = Y := by funext p; rfl
    rw [hU]; exact hY.stronglyMeasurable
  exact (hS.integral_prod_right (ν := ν)).measurable

theorem of_marg_fst_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [SFinite μ]
    (Y : α × β → ℝ) (hY : Measurable Y) : Measurable (fun y => ∫ x, Y (x, y) ∂μ) := by
  have hS : StronglyMeasurable (Function.uncurry (fun y x => Y (x, y))) := by
    have hU : Function.uncurry (fun y x => Y (x, y)) = Y ∘ Prod.swap := by funext p; rfl
    rw [hU]; exact (hY.comp measurable_swap).stronglyMeasurable
  exact (hS.integral_prod_right (ν := μ)).measurable

/-- OF1. Chain rule of entropy for a product of two probability spaces. -/
theorem of_chain_proof {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (Y : α × β → ℝ) (hY : Measurable Y) (a A : ℝ) (ha : 0 < a)
    (hb : ∀ p, a ≤ Y p ∧ Y p ≤ A) :
    entropyFunctional (μ.prod ν) Y = (∫ y, entropyFunctional μ (fun x => Y (x, y)) ∂ν) +
      entropyFunctional ν (fun y => ∫ x, Y (x, y) ∂μ) := by
  obtain ⟨M, hM⟩ : ∃ M : β → ℝ, ∀ y, M y = ∫ x, Y (x, y) ∂μ := ⟨_, fun _ => rfl⟩
  have hK1 : 0 ≤ |a| + |A| := by positivity
  have hYint : Integrable Y (μ.prod ν) :=
    of_int_bdd _ hY (|a| + |A|) (fun p => (of_bounds_pt ha (hb p).1 (hb p).2).1)
  have hYlog : Integrable (fun p => Y p * Real.log (Y p)) (μ.prod ν) :=
    of_mlog_int _ Y hY a A ha hb
  have hMmeas : Measurable M := by
    have hM' : M = fun y => ∫ x, Y (x, y) ∂μ := funext hM
    rw [hM']; exact of_marg_fst_meas μ Y hY
  have hMb : ∀ y, a ≤ M y ∧ M y ≤ A := by
    intro y
    rw [hM y]
    exact of_mean_bd μ _ (of_int_bdd μ (hY.comp (measurable_id.prodMk measurable_const)) (|a| + |A|)
      (fun x => (of_bounds_pt ha (hb (x, y)).1 (hb (x, y)).2).1)) a A (fun x => hb (x, y))
  have eq1 : ∫ p, Y p * Real.log (Y p) ∂(μ.prod ν) = ∫ y, ∫ x, Y (x, y) * Real.log (Y (x, y)) ∂μ ∂ν :=
    integral_prod_symm _ hYlog
  have eq2 : ∫ p, Y p ∂(μ.prod ν) = ∫ y, M y ∂ν := by
    rw [integral_prod_symm Y hYint]; simp only [hM]
  have h1 : Integrable (fun y => ∫ x, Y (x, y) * Real.log (Y (x, y)) ∂μ) ν := hYlog.integral_prod_right
  have h2 : Integrable (fun y => M y * Real.log (M y)) ν :=
    of_mlog_int ν M hMmeas a A ha hMb
  unfold entropyFunctional
  simp only [← hM]
  rw [integral_sub h1 h2, ← eq1, eq2]
  ring

/-! ## OF3 helpers: product transfer, measurability, entropy bounds -/

theorem of_snoc_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin (n + 1) → α) → ℝ) :
    ∫ X, F X ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ q, F (Fin.snoc q.2 q.1) ∂(ν.prod (Measure.pi fun _ : Fin n => ν)) := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
  have h1 := mp.symm.integral_comp' F
  have hsymm : ∀ q : α × (Fin n → α),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (Fin.last n)).symm q = Fin.snoc q.2 q.1 := by
    intro q
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [Fin.insertNthEquiv]
  simp only [hsymm] at h1
  rw [← h1]

theorem of_snoc_int' {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin (n + 1) → α) → ℝ) :
    ∫ X, F X ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ p : (Fin n → α) × α, F (Fin.snoc p.1 p.2) ∂((Measure.pi fun _ : Fin n => ν).prod ν) := by
  rw [of_snoc_int]
  exact (integral_prod_swap (fun q : α × (Fin n → α) => F (Fin.snoc q.2 q.1))).symm

theorem of_snoc_meas {α : Type u} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun q : (Fin n → α) × α => (Fin.snoc (α := fun _ : Fin (n + 1) => α) q.1 q.2 : Fin (n + 1) → α)) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst

theorem of_update_meas {ι : Type*} {α : Type u} [MeasurableSpace α] [DecidableEq ι] (i : ι) :
    Measurable (fun q : (ι → α) × α => Function.update q.1 i q.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst

theorem of_update_snoc {α : Type u} {n : ℕ} (X : Fin n → α) (y z : α) (i : Fin n) :
    Function.update (Fin.snoc (α := fun _ : Fin (n + 1) => α) X y) (Fin.castSucc i) z =
      Fin.snoc (α := fun _ : Fin (n + 1) => α) (Function.update X i z) y := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last, Fin.snoc_last]
  · by_cases hk : k = i
    · subst hk; rw [Function.update_self, Fin.snoc_castSucc, Function.update_self]
    · rw [Function.update_of_ne (fun h => hk (Fin.castSucc_injective _ h)), Fin.snoc_castSucc,
        Fin.snoc_castSucc, Function.update_of_ne hk]

theorem of_int_const_bd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (C : ℝ) (h : ∀ ω, |f ω| ≤ C) : |∫ ω, f ω ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)
  rw [Real.norm_eq_abs] at this
  simpa using this

theorem of_ent_bd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ)
    (hZ : Measurable Z) (a A : ℝ) (ha : 0 < a) (hb : ∀ ω, a ≤ Z ω ∧ Z ω ≤ A) :
    |entropyFunctional P Z| ≤ 2 * ((|a| + |A|) * (|Real.log a| + |Real.log A|)) := by
  have hK : 0 ≤ (|a| + |A|) * (|Real.log a| + |Real.log A|) := by positivity
  have h1 : |∫ ω, Z ω * Real.log (Z ω) ∂P| ≤ (|a| + |A|) * (|Real.log a| + |Real.log A|) :=
    of_int_const_bd P _ _ (fun ω => of_mul_bd (of_bounds_pt ha (hb ω).1 (hb ω).2).1
      (of_bounds_pt ha (hb ω).1 (hb ω).2).2 (by positivity))
  have hint : Integrable Z P := of_int_bdd P hZ (|a| + |A|) (fun ω => (of_bounds_pt ha (hb ω).1 (hb ω).2).1)
  obtain ⟨hl, hu⟩ := of_mean_bd P Z hint a A hb
  have h2 : |(∫ ω, Z ω ∂P) * Real.log (∫ ω, Z ω ∂P)| ≤ (|a| + |A|) * (|Real.log a| + |Real.log A|) :=
    of_mul_bd (of_bounds_pt ha hl hu).1 (of_bounds_pt ha hl hu).2 (by positivity)
  unfold entropyFunctional
  have h3 := abs_sub (∫ ω, Z ω * Real.log (Z ω) ∂P) ((∫ ω, Z ω ∂P) * Real.log (∫ ω, Z ω ∂P))
  linarith

theorem of_ent_meas {β Ω : Type*} [MeasurableSpace β] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : β × Ω → ℝ) (hH : Measurable H) :
    Measurable (fun b => entropyFunctional P (fun ω => H (b, ω))) := by
  have m1 : Measurable (fun b => ∫ ω, H (b, ω) * Real.log (H (b, ω)) ∂P) :=
    of_marg_snd_meas P (fun q => H q * Real.log (H q)) (hH.mul (Real.measurable_log.comp hH))
  have m2 : Measurable (fun b => ∫ ω, H (b, ω) ∂P) := of_marg_snd_meas P H hH
  unfold entropyFunctional
  exact m1.sub (m2.mul (Real.measurable_log.comp m2))

theorem of_ent_int {β Ω : Type*} [MeasurableSpace β] [MeasurableSpace Ω] (Pb : Measure β) [IsProbabilityMeasure Pb]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : β × Ω → ℝ) (hH : Measurable H) (a A : ℝ) (ha : 0 < a)
    (hb : ∀ p, a ≤ H p ∧ H p ≤ A) :
    Integrable (fun b => entropyFunctional P (fun ω => H (b, ω))) Pb :=
  of_int_bdd Pb (of_ent_meas P H hH) (2 * ((|a| + |A|) * (|Real.log a| + |Real.log A|))) (fun b =>
    of_ent_bd P _ (hH.comp (measurable_const.prodMk measurable_id)) a A ha (fun ω => hb (b, ω)))

theorem of_ent_zero {Ω : Type*} [MeasurableSpace Ω] [Subsingleton Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω0 : Ω) (Z : Ω → ℝ) : entropyFunctional P Z ≤ 0 := by
  have hc : ∀ ω, Z ω = Z ω0 := fun ω => by rw [Subsingleton.elim ω ω0]
  unfold entropyFunctional
  simp [hc]

/-- OF3 step: one-coordinate peel-off (`entropy_tensorisation` induction step). -/
theorem of_tensorisation_step {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (Y : (Fin (n + 1) → α) → ℝ) (hYm : Measurable Y) (a A : ℝ) (ha : 0 < a) (hY : ∀ X, a ≤ Y X ∧ Y X ≤ A) :
    entropyFunctional (Measure.pi fun _ : Fin (n + 1) => ν) Y ≤
      (∫ y, entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X' => Y (Fin.snoc X' y)) ∂ν) +
        ∫ X', entropyFunctional ν (fun y => Y (Fin.snoc X' y)) ∂(Measure.pi fun _ : Fin n => ν) := by
  have hZm : Measurable (fun p : (Fin n → α) × α => Y (Fin.snoc p.1 p.2)) := hYm.comp (of_snoc_meas n)
  have hZb : ∀ p : (Fin n → α) × α, a ≤ Y (Fin.snoc p.1 p.2) ∧ Y (Fin.snoc p.1 p.2) ≤ A := fun p => hY _
  have h1 : ∫ X, Y X * Real.log (Y X) ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ p : (Fin n → α) × α, Y (Fin.snoc p.1 p.2) * Real.log (Y (Fin.snoc p.1 p.2))
        ∂((Measure.pi fun _ : Fin n => ν).prod ν) :=
    of_snoc_int' ν n (fun X => Y X * Real.log (Y X))
  have h2 : ∫ X, Y X ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫ p : (Fin n → α) × α, Y (Fin.snoc p.1 p.2) ∂((Measure.pi fun _ : Fin n => ν).prod ν) :=
    of_snoc_int' ν n Y
  have hEq : entropyFunctional (Measure.pi fun _ : Fin (n + 1) => ν) Y =
      entropyFunctional ((Measure.pi fun _ : Fin n => ν).prod ν) (fun p => Y (Fin.snoc p.1 p.2)) := by
    unfold entropyFunctional
    rw [h1, h2]
  have hmix := of_mixture_proof (Measure.pi fun _ : Fin n => ν) ν (fun p => Y (Fin.snoc p.1 p.2)) hZm a A ha hZb
  rw [hEq, of_chain_proof (Measure.pi fun _ : Fin n => ν) ν (fun p => Y (Fin.snoc p.1 p.2)) hZm a A ha hZb]
  exact add_le_add_right hmix _

theorem of_slice_meas {α : Type u} [MeasurableSpace α] {n : ℕ} (Y : (Fin (n + 1) → α) → ℝ) (hYm : Measurable Y)
    (i : Fin n) (X' : Fin n → α) (y : α) : Measurable (fun z : α => Y (Fin.snoc (Function.update X' i z) y)) :=
  have h1 : Measurable (fun z : α => (Function.update X' i z, y)) :=
    ((of_update_meas i).comp (measurable_const.prodMk measurable_id)).prodMk measurable_const
  hYm.comp ((of_snoc_meas n).comp h1)

/-- Tensorisation in sum form, by induction on `n` (for all bounded measurable `Y`). -/
theorem of_tens_sum {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) :
    ∀ (Y : (Fin n → α) → ℝ), Measurable Y → ∀ a A : ℝ, 0 < a → (∀ X, a ≤ Y X ∧ Y X ≤ A) →
      entropyFunctional (Measure.pi fun _ : Fin n => ν) Y ≤
        ∑ i, ∫ X, entropyFunctional ν (fun y => Y (Function.update X i y)) ∂(Measure.pi fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    intro Y _ a A _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact of_ent_zero _ (fun i => i.elim0) Y
  | succ n ih =>
    intro Y hYm a A ha hY
    have hstep := of_tensorisation_step ν n Y hYm a A ha hY
    have hK0 : 0 ≤ (|a| + |A|) * (|Real.log a| + |Real.log A|) := by positivity
    -- the slice entropy, as a function of (X', y)
    have hKm : ∀ i : Fin n, Measurable (fun p : (Fin n → α) × α =>
        entropyFunctional ν (fun z => Y (Fin.snoc (Function.update p.1 i z) p.2))) := by
      intro i
      have h1 : Measurable (fun q : ((Fin n → α) × α) × α => (q.1.1, q.2)) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      have h2 : Measurable (fun q : ((Fin n → α) × α) × α => Function.update q.1.1 i q.2) :=
        (of_update_meas i).comp h1
      have h3 : Measurable (fun q : ((Fin n → α) × α) × α => q.1.2) := measurable_snd.comp measurable_fst
      have hmeasq : Measurable (fun q : ((Fin n → α) × α) × α =>
          (Function.update q.1.1 i q.2, q.1.2)) := h2.prodMk h3
      have hH : Measurable (fun q : ((Fin n → α) × α) × α => Y (Fin.snoc (Function.update q.1.1 i q.2) q.1.2)) :=
        hYm.comp ((of_snoc_meas n).comp hmeasq)
      exact of_ent_meas ν _ hH
    have hKb : ∀ i : Fin n, ∀ p : (Fin n → α) × α,
        |entropyFunctional ν (fun z => Y (Fin.snoc (Function.update p.1 i z) p.2))| ≤
          2 * ((|a| + |A|) * (|Real.log a| + |Real.log A|)) :=
      fun i p => of_ent_bd ν _ (of_slice_meas Y hYm i p.1 p.2) a A ha (fun z => hY _)
    -- integrability of the outer-`y` functions
    have hI1 : Integrable (fun y : α => entropyFunctional (Measure.pi fun _ : Fin n => ν)
        (fun X' => Y (Fin.snoc X' y))) ν :=
      of_ent_int ν (Measure.pi fun _ : Fin n => ν) (fun q : α × (Fin n → α) => Y (Fin.snoc q.2 q.1))
        (hYm.comp ((of_snoc_meas n).comp (measurable_snd.prodMk measurable_fst))) a A ha (fun q => hY _)
    have hI2 : ∀ i : Fin n, Integrable (fun y : α => ∫ X', entropyFunctional ν
        (fun z => Y (Fin.snoc (Function.update X' i z) y)) ∂(Measure.pi fun _ : Fin n => ν)) ν := by
      intro i
      exact of_int_bdd ν (of_marg_fst_meas (Measure.pi fun _ : Fin n => ν) _ (hKm i))
        (2 * ((|a| + |A|) * (|Real.log a| + |Real.log A|)))
        (fun y => of_int_const_bd _ _ _ (fun X' => hKb i (X', y)))
    -- term 1: induction hypothesis slice by slice
    have hT1 : (∫ y, entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X' => Y (Fin.snoc X' y)) ∂ν) ≤
        ∫ y, ∑ i : Fin n, ∫ X', entropyFunctional ν
          (fun z => Y (Fin.snoc (Function.update X' i z) y)) ∂(Measure.pi fun _ : Fin n => ν) ∂ν := by
      refine integral_mono hI1 (integrable_finsetSum _ (fun i _ => hI2 i)) (fun y => ?_)
      exact ih (fun X' => Y (Fin.snoc X' y))
        (hYm.comp ((of_snoc_meas n).comp (measurable_id.prodMk measurable_const))) a A ha (fun X' => hY _)
    -- rewrite the double integral as an integral over the product, then over the full product space
    have hsum : (∫ y, ∑ i : Fin n, ∫ X', entropyFunctional ν
          (fun z => Y (Fin.snoc (Function.update X' i z) y)) ∂(Measure.pi fun _ : Fin n => ν) ∂ν) =
        ∑ i : Fin n, ∫ X, entropyFunctional ν (fun y => Y (Function.update X (Fin.castSucc i) y))
          ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
      rw [integral_finsetSum _ (fun i _ => hI2 i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hint : Integrable (fun p : (Fin n → α) × α => entropyFunctional ν
          (fun z => Y (Fin.snoc (Function.update p.1 i z) p.2))) ((Measure.pi fun _ : Fin n => ν).prod ν) :=
        of_int_bdd _ (hKm i) (2 * ((|a| + |A|) * (|Real.log a| + |Real.log A|)))
          (fun p => hKb i p)
      have e : (∫ y, ∫ X', entropyFunctional ν (fun z => Y (Fin.snoc (Function.update X' i z) y))
          ∂(Measure.pi fun _ : Fin n => ν) ∂ν) = ∫ p : (Fin n → α) × α, entropyFunctional ν
            (fun z => Y (Fin.snoc (Function.update p.1 i z) p.2))
              ∂((Measure.pi fun _ : Fin n => ν).prod ν) :=
        (integral_prod_symm _ hint).symm
      rw [e]
      refine Eq.trans ?_ (of_snoc_int' ν n
        (fun X => entropyFunctional ν (fun y => Y (Function.update X (Fin.castSucc i) y)))).symm
      congr 1
      funext p
      simp only [of_update_snoc]
    -- term 2: the last coordinate
    have hT2 : (∫ X', entropyFunctional ν (fun y => Y (Fin.snoc X' y)) ∂(Measure.pi fun _ : Fin n => ν)) =
        ∫ X, entropyFunctional ν (fun y => Y (Function.update X (Fin.last n) y))
          ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
      refine Eq.trans ?_ (of_snoc_int' ν n
        (fun X => entropyFunctional ν (fun y => Y (Function.update X (Fin.last n) y)))).symm
      simp only [Fin.update_snoc_last]
      have hintT : Integrable (fun p : (Fin n → α) × α => entropyFunctional ν (fun y => Y (Fin.snoc p.1 y)))
          ((Measure.pi fun _ : Fin n => ν).prod ν) :=
        of_int_bdd _ ((of_ent_meas ν (fun q : (Fin n → α) × α => Y (Fin.snoc q.1 q.2)) (hYm.comp (of_snoc_meas n))).comp
          measurable_fst) (2 * ((|a| + |A|) * (|Real.log a| + |Real.log A|)))
          (fun p => of_ent_bd ν _ (hYm.comp ((of_snoc_meas n).comp (measurable_const.prodMk measurable_id)))
            a A ha (fun y => hY _))
      rw [integral_prod _ hintT]
      simp
    calc entropyFunctional (Measure.pi fun _ : Fin (n + 1) => ν) Y
        ≤ (∫ y, entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X' => Y (Fin.snoc X' y)) ∂ν) +
          ∫ X', entropyFunctional ν (fun y => Y (Fin.snoc X' y)) ∂(Measure.pi fun _ : Fin n => ν) := hstep
      _ ≤ (∑ i : Fin n, ∫ X, entropyFunctional ν (fun y => Y (Function.update X (Fin.castSucc i) y))
            ∂(Measure.pi fun _ : Fin (n + 1) => ν)) +
          ∫ X, entropyFunctional ν (fun y => Y (Function.update X (Fin.last n) y))
            ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        add_le_add (hT1.trans (le_of_eq hsum)) (le_of_eq hT2)
      _ = ∑ i : Fin (n + 1), ∫ X, entropyFunctional ν (fun y => Y (Function.update X i y))
            ∂(Measure.pi fun _ : Fin (n + 1) => ν) :=
        (Fin.sum_univ_castSucc (fun i : Fin (n + 1) =>
          ∫ X, entropyFunctional ν (fun y => Y (Function.update X i y)) ∂(Measure.pi fun _ : Fin (n + 1) => ν))).symm

/-- P4: tensorisation of entropy (frozen conclusion of `entropy_tensorisation`). -/
theorem entropy_tensorisation_proof {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (Y : (Fin n → α) → ℝ) (hYm : Measurable Y)
    (a A : ℝ) (ha : 0 < a) (hY : ∀ X, a ≤ Y X ∧ Y X ≤ A) :
    entropyFunctional (Measure.pi fun _ : Fin n => ν) Y ≤
      ∑ i, ∫ X, entropyFunctional ν (fun y => Y (Function.update X i y))
        ∂(Measure.pi fun _ : Fin n => ν) :=
  of_tens_sum ν n Y hYm a A ha hY

end ThermalChaos.OneSidedProofs
