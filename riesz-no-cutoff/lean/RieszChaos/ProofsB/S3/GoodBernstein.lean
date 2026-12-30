module

public import RieszChaos.ProofsB.S3.Bernstein
public import RieszChaos.Setting.Prelude
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Row Bernstein inequalities with a random centre

Conditional Bernstein inequalities under a product measure: the rows of
the random array `X (Z i) (Z j)` are centred (conditionally on `Z i`),
bounded and have a bounded conditional variance.  These are the two
concentration inputs of `eq:good` (one scalar for `∑ H^l_{ik}`, one
vector for the integrated force).  They specialise
`CoulombCutoff.bernstein_signed` / `bernstein_signed_vector` to a
random centre by the Fubini argument of `bernstein_row_conditional`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal

namespace RieszChaos

/-- Scalar row Bernstein with a random centre: for a product measure
`μ^{⊗N}`, a measurable `X : Ω → Ω → ℝ` which is centred in the second
variable, bounded by `b`, and has conditional second moment at most `v`,
the row sum over `j ≠ i₀` deviates by more than
`√(2 (N-1) v t) + (2/3) b t` with probability at most `2 e^{-t}`. -/
theorem row_bernstein_scalar_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (i₀ : Fin N)
    (X : Ω → Ω → ℝ) (b v : ℝ) (hb : 0 < b) (hv : 0 ≤ v)
    (hXm : Measurable (Function.uncurry X))
    (hcent : ∀ z, ∫ z', X z z' ∂μ = 0)
    (hbound : ∀ z z', |X z z'| ≤ b)
    (hvar : ∀ z, ∫ z', (X z z') ^ 2 ∂μ ≤ v)
    (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => μ)).real
      {Z | Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) + 2 / 3 * b * t ≤
            |∑ j ∈ Finset.univ.erase i₀, X (Z i₀) (Z j)|}
      ≤ 2 * Real.exp (-t) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i₀.pos; omega⟩
  classical
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) i₀ with he
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i₀
  let S' : Set (Ω × (Fin n → Ω)) :=
    {p | Real.sqrt (2 * ((n : ℝ) * v) * t) + 2 / 3 * b * t ≤
      |∑ k : Fin n, X p.1 (p.2 k)|}
  have he_apply : ∀ W : Fin (n + 1) → Ω,
      e W = (W i₀, fun k => W (i₀.succAbove k)) := by
    intro W
    rw [he, MeasurableEquiv.piFinSuccAbove_apply]
    have hW : (Fin.insertNthEquiv (fun _ : Fin (n + 1) => Ω) i₀)
        (W i₀, fun k => W (i₀.succAbove k)) = W := by
      rw [Fin.insertNthEquiv_apply]
      funext j
      cases j using Fin.succAboveCases i₀ with
      | x => simp
      | p k => simp
    rw [Equiv.symm_apply_eq]
    exact hW.symm
  have hpre : {Z : Fin (n + 1) → Ω |
      Real.sqrt (2 * (((((n + 1) - 1 : ℕ)) : ℝ) * v) * t) + 2 / 3 * b * t ≤
        |∑ j ∈ Finset.univ.erase i₀, X (Z i₀) (Z j)|} = e ⁻¹' S' := by
    ext Z
    have hsum : ∑ j ∈ Finset.univ.erase i₀, X (Z i₀) (Z j) =
        ∑ k : Fin n, X (Z i₀) (Z (i₀.succAbove k)) := by
      have h1 := Fin.sum_univ_succAbove (fun j => X (Z i₀) (Z j)) i₀
      have h2 := Finset.add_sum_erase Finset.univ (fun j => X (Z i₀) (Z j))
        (Finset.mem_univ i₀)
      linarith
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S', he_apply Z, hsum,
      Nat.add_sub_cancel]
  have hSm : MeasurableSet S' := by
    apply measurableSet_le
    · fun_prop
    · have hsum_m : Measurable fun p : Ω × (Fin n → Ω) =>
          ∑ k : Fin n, X p.1 (p.2 k) :=
        Finset.measurable_sum _ fun k _ =>
          hXm.comp (by fun_prop : Measurable fun p : Ω × (Fin n → Ω) =>
            (p.1, p.2 k))
      simpa only [Real.norm_eq_abs] using hsum_m.norm
  have hinner : ∀ z : Ω,
      Measure.pi (fun _ : Fin n => μ) (Prod.mk z ⁻¹' S') ≤
        2 * ENNReal.ofReal (Real.exp (-t)) := by
    intro z
    have h := CoulombCutoff.bernstein_signed (Measure.pi (fun _ : Fin n => μ))
      (fun (k : Fin n) (ω : Fin n → Ω) => X z (ω k)) b ((n : ℝ) * v)
      hb (mul_nonneg (Nat.cast_nonneg n) hv)
      (fun k => hXm.comp (by fun_prop : Measurable fun ω : Fin n → Ω => (z, ω k)))
      (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => X z)
        (fun _ => (hXm.comp (by fun_prop : Measurable fun w : Ω => (z, w))).aemeasurable))
      (fun k => by
        have hg : Measurable (fun w : Ω => X z w) :=
          hXm.comp (by fun_prop : Measurable fun w : Ω => (z, w))
        have hmap := (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
        have hint0 := integral_map (measurePreserving_eval (fun _ : Fin n => μ) k).measurable.aemeasurable
          (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval k) (f := fun w => X z w)
          (by simpa [hmap] using hg.aestronglyMeasurable)
        have hint : ∫ ω, X z (ω k) ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, X z y ∂μ := by
          simpa [Function.eval, Function.comp_apply, hmap] using hint0.symm
        simpa using hint.trans (hcent z))
      (fun k => Filter.Eventually.of_forall fun ω => hbound z (ω k))
      (by
        have hsum2 : ∑ k : Fin n, ∫ ω, (X z (ω k)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
            = (n : ℝ) * ∫ z', (X z z') ^ 2 ∂μ := by
          have hsame : ∀ k : Fin n, ∫ ω, (X z (ω k)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
              = ∫ z', (X z z') ^ 2 ∂μ := by
            intro k
            have hg : Measurable (fun w : Ω => (X z w) ^ 2) :=
              (hXm.comp (by fun_prop : Measurable fun w : Ω => (z, w))).pow_const 2
            have hmap := (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
            have hint0 := integral_map (measurePreserving_eval (fun _ : Fin n => μ) k).measurable.aemeasurable
              (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval k)
              (f := fun w => (X z w) ^ 2)
              (by simpa [hmap] using hg.aestronglyMeasurable)
            have hint : ∫ ω, (X z (ω k)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
                = ∫ y, (X z y) ^ 2 ∂μ := by
              simpa [Function.eval, Function.comp_apply, hmap] using hint0.symm
            exact hint
          simp [hsame, Finset.sum_const, nsmul_eq_mul]
        rw [hsum2]
        exact mul_le_mul_of_nonneg_left (hvar z) (Nat.cast_nonneg n))
      t ht
    simpa [S', Set.mem_ofPred_eq] using h
  have hENN : (Measure.pi (fun _ : Fin (n + 1) => μ)) (e ⁻¹' S') ≤
      2 * ENNReal.ofReal (Real.exp (-t)) := by
    rw [hmp.measure_preimage_equiv, Measure.prod_apply hSm]
    calc ∫⁻ z, Measure.pi (fun _ : Fin n => μ) (Prod.mk z ⁻¹' S') ∂μ
        ≤ ∫⁻ _, 2 * ENNReal.ofReal (Real.exp (-t)) ∂μ := lintegral_mono hinner
      _ = 2 * ENNReal.ofReal (Real.exp (-t)) := by simp
  rw [Measure.real_def, hpre]
  have hfin : 2 * ENNReal.ofReal (Real.exp (-t)) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin hENN
  have hto : (2 * ENNReal.ofReal (Real.exp (-t))).toReal = 2 * Real.exp (-t) := by
    rw [ENNReal.toReal_mul]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simpa [hto] using hle

/-- Vector row Bernstein with a random centre: for `Pos`-valued
`X : Ω → Ω → Pos` whose three coordinates are centred in the second
variable, bounded by `b`, and with conditional mean-square at most `v`,
the row sum over `j ≠ i₀` has norm at least
`√3 (√(2 (N-1) v t) + (2/3) b t)` with probability at most `6 e^{-t}`. -/
theorem row_bernstein_vector_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (i₀ : Fin N)
    (X : Ω → Ω → Pos) (b v : ℝ) (hb : 0 < b) (hv : 0 ≤ v)
    (hXm : Measurable (Function.uncurry X))
    (hcent : ∀ z (j : Fin 3), ∫ z', (X z z') j ∂μ = 0)
    (hbound : ∀ z z' (j : Fin 3), |(X z z') j| ≤ b)
    (hvar : ∀ z, ∫ z', ‖X z z'‖ ^ 2 ∂μ ≤ v)
    (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin N => μ)).real
      {Z | Real.sqrt 3 *
            (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) + 2 / 3 * b * t) ≤
          ‖∑ j ∈ Finset.univ.erase i₀, X (Z i₀) (Z j)‖}
      ≤ 6 * Real.exp (-t) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i₀.pos; omega⟩
  classical
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) i₀ with he
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i₀
  let S' : Set (Ω × (Fin n → Ω)) :=
    {p | Real.sqrt 3 * (Real.sqrt (2 * ((n : ℝ) * v) * t) + 2 / 3 * b * t) ≤
      ‖∑ k : Fin n, X p.1 (p.2 k)‖}
  have he_apply : ∀ W : Fin (n + 1) → Ω,
      e W = (W i₀, fun k => W (i₀.succAbove k)) := by
    intro W
    rw [he, MeasurableEquiv.piFinSuccAbove_apply]
    have hW : (Fin.insertNthEquiv (fun _ : Fin (n + 1) => Ω) i₀)
        (W i₀, fun k => W (i₀.succAbove k)) = W := by
      rw [Fin.insertNthEquiv_apply]
      funext j
      cases j using Fin.succAboveCases i₀ with
      | x => simp
      | p k => simp
    rw [Equiv.symm_apply_eq]
    exact hW.symm
  have hpre : {Z : Fin (n + 1) → Ω |
      Real.sqrt 3 * (Real.sqrt (2 * (((((n + 1) - 1 : ℕ)) : ℝ) * v) * t) + 2 / 3 * b * t) ≤
        ‖∑ j ∈ Finset.univ.erase i₀, X (Z i₀) (Z j)‖} = e ⁻¹' S' := by
    ext Z
    have hsum : ∑ j ∈ Finset.univ.erase i₀, X (Z i₀) (Z j) =
        ∑ k : Fin n, X (Z i₀) (Z (i₀.succAbove k)) := by
      have h1 := Fin.sum_univ_succAbove (fun j => X (Z i₀) (Z j)) i₀
      have h2 := Finset.add_sum_erase Finset.univ (fun j => X (Z i₀) (Z j))
        (Finset.mem_univ i₀)
      refine add_left_cancel (a := X (Z i₀) (Z i₀)) ?_
      rw [h2, h1]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S', he_apply Z, hsum,
      Nat.add_sub_cancel]
  have hSm : MeasurableSet S' := by
    apply measurableSet_le
    · fun_prop
    · have hsum_m : Measurable fun p : Ω × (Fin n → Ω) =>
          ∑ k : Fin n, X p.1 (p.2 k) :=
        Finset.measurable_sum _ fun k _ =>
          hXm.comp (by fun_prop : Measurable fun p : Ω × (Fin n → Ω) =>
            (p.1, p.2 k))
      exact hsum_m.norm
  have hinner : ∀ z : Ω,
      Measure.pi (fun _ : Fin n => μ) (Prod.mk z ⁻¹' S') ≤
        6 * ENNReal.ofReal (Real.exp (-t)) := by
    intro z
    have h := CoulombCutoff.bernstein_signed_vector (Measure.pi (fun _ : Fin n => μ))
      (fun (k : Fin n) (ω : Fin n → Ω) => X z (ω k)) b ((n : ℝ) * v)
      hb (mul_nonneg (Nat.cast_nonneg n) hv)
      (fun k => hXm.comp (by fun_prop : Measurable fun ω : Fin n → Ω => (z, ω k)))
      (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => X z)
        (fun _ => (hXm.comp (by fun_prop : Measurable fun w : Ω => (z, w))).aemeasurable))
      (fun k (j : Fin 3) => by
        have hcoord : Measurable (fun w : Ω => (X z w) j) :=
          ((EuclideanSpace.proj j).continuous.measurable).comp
            (hXm.comp (by fun_prop : Measurable fun w : Ω => (z, w)))
        have hmap := (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
        have hint0 := integral_map (measurePreserving_eval (fun _ : Fin n => μ) k).measurable.aemeasurable
          (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval k)
          (f := fun w => (X z w) j)
          (by simpa [hmap] using hcoord.aestronglyMeasurable)
        have hint : ∫ ω, (X z (ω k)) j ∂(Measure.pi fun _ : Fin n => μ)
            = ∫ y, (X z y) j ∂μ := by
          simpa [Function.eval, Function.comp_apply, hmap] using hint0.symm
        simpa using hint.trans (hcent z j))
      (fun k (j : Fin 3) => Filter.Eventually.of_forall fun ω => hbound z (ω k) j)
      (by
        have hsum2 : ∑ k : Fin n, ∫ ω, ‖X z (ω k)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
            = (n : ℝ) * ∫ z', ‖X z z'‖ ^ 2 ∂μ := by
          have hsame : ∀ k : Fin n,
              ∫ ω, ‖X z (ω k)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
                = ∫ z', ‖X z z'‖ ^ 2 ∂μ := by
            intro k
            have hg : Measurable (fun w : Ω => ‖X z w‖ ^ 2) :=
              ((hXm.comp (by fun_prop : Measurable fun w : Ω => (z, w))).norm).pow_const 2
            have hmap := (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
            have hint0 := integral_map (measurePreserving_eval (fun _ : Fin n => μ) k).measurable.aemeasurable
              (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval k)
              (f := fun w => ‖X z w‖ ^ 2)
              (by simpa [hmap] using hg.aestronglyMeasurable)
            have hint : ∫ ω, ‖X z (ω k)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
                = ∫ y, ‖X z y‖ ^ 2 ∂μ := by
              simpa [Function.eval, Function.comp_apply, hmap] using hint0.symm
            exact hint
          simp [hsame, Finset.sum_const, nsmul_eq_mul]
        rw [hsum2]
        exact mul_le_mul_of_nonneg_left (hvar z) (Nat.cast_nonneg n))
      t ht
    simpa [S', Set.mem_ofPred_eq] using h
  have hENN : (Measure.pi (fun _ : Fin (n + 1) => μ)) (e ⁻¹' S') ≤
      6 * ENNReal.ofReal (Real.exp (-t)) := by
    rw [hmp.measure_preimage_equiv, Measure.prod_apply hSm]
    calc ∫⁻ z, Measure.pi (fun _ : Fin n => μ) (Prod.mk z ⁻¹' S') ∂μ
        ≤ ∫⁻ _, 6 * ENNReal.ofReal (Real.exp (-t)) ∂μ := lintegral_mono hinner
      _ = 6 * ENNReal.ofReal (Real.exp (-t)) := by simp
  rw [Measure.real_def, hpre]
  have hfin : 6 * ENNReal.ofReal (Real.exp (-t)) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin hENN
  have hto : (6 * ENNReal.ofReal (Real.exp (-t))).toReal = 6 * Real.exp (-t) := by
    rw [ENNReal.toReal_mul]
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simpa [hto] using hle

/-- Row Bernstein for nonnegative bounded variables with a random centre
(adapted from `CoulombCutoff.bernstein_row_conditional`): for
`h : Ω → Ω → ℝ` with values in `[0, b]`, under `μ^{⊗N}` the row sum over
`j ≠ i₀` exceeds `2 ((N-1) ∫ h (Z i₀) · dμ + t b)` with probability at
most `e^{-t}`. -/
theorem row_bernstein_nonneg_pi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (i₀ : Fin N) (h : Ω → Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hh : Measurable (Function.uncurry h)) (h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b)
    (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i₀) z' ∂μ + t * b) ≤
          ∑ j ∈ Finset.univ.erase i₀, h (Z i₀) (Z j)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i₀.pos; omega⟩
  classical
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) i₀ with he
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i₀
  set S' : Set (Ω × (Fin n → Ω)) := {p | 2 * (((n : ℕ) : ℝ) * ∫ z', h p.1 z' ∂μ + t * b) ≤
    ∑ k : Fin n, h p.1 (p.2 k)} with hS'
  have he_apply : ∀ W : Fin (n + 1) → Ω,
      e W = (W i₀, fun k => W (i₀.succAbove k)) := by
    intro W
    rw [he, MeasurableEquiv.piFinSuccAbove_apply]
    have hW : (Fin.insertNthEquiv (fun _ : Fin (n + 1) => Ω) i₀)
        (W i₀, fun k => W (i₀.succAbove k)) = W := by
      rw [Fin.insertNthEquiv_apply]
      funext j
      cases j using Fin.succAboveCases i₀ with
      | x => simp
      | p k => simp
    rw [Equiv.symm_apply_eq]
    exact hW.symm
  have hpre : {Z : Fin (n + 1) → Ω |
      2 * ((((n + 1 - 1 : ℕ)) : ℝ) * ∫ z', h (Z i₀) z' ∂μ + t * b) ≤
          ∑ j ∈ Finset.univ.erase i₀, h (Z i₀) (Z j)} = e ⁻¹' S' := by
    ext Z
    have hsum : ∑ j ∈ Finset.univ.erase i₀, h (Z i₀) (Z j) =
        ∑ k : Fin n, h (Z i₀) (Z (i₀.succAbove k)) := by
      have h1 := Fin.sum_univ_succAbove (fun j => h (Z i₀) (Z j)) i₀
      have h2 := Finset.add_sum_erase Finset.univ (fun j => h (Z i₀) (Z j))
        (Finset.mem_univ i₀)
      linarith
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS', he_apply Z, hsum,
      Nat.add_sub_cancel]
  have hSm : MeasurableSet S' := by
    apply measurableSet_le
    · have hm : Measurable fun z : Ω => ∫ z', h z z' ∂μ :=
        (StronglyMeasurable.integral_prod_right' (f := Function.uncurry h) (ν := μ)
          hh.stronglyMeasurable).measurable
      have : Measurable fun p : Ω × (Fin n → Ω) => ∫ z', h p.1 z' ∂μ :=
        hm.comp measurable_fst
      fun_prop
    · exact Finset.measurable_sum _ fun k _ =>
        hh.comp (by fun_prop : Measurable fun p : Ω × (Fin n → Ω) => (p.1, p.2 k))
  have hinner : ∀ z : Ω,
      Measure.pi (fun _ : Fin n => μ) (Prod.mk z ⁻¹' S') ≤
        ENNReal.ofReal (Real.exp (-t)) := by
    intro z
    have hb' := CoulombCutoff.bernstein_sum_le (Measure.pi (fun _ : Fin n => μ))
      (fun (k : Fin n) (ω : Fin n → Ω) => h z (ω k)) b hb
      (fun k => (hh.comp (by fun_prop : Measurable fun ω : Fin n → Ω => (z, ω k))))
      (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => h z)
        (fun _ => (hh.comp (by fun_prop : Measurable fun w : Ω => (z, w))).aemeasurable))
      (fun k => Filter.Eventually.of_forall fun ω => h0 z (ω k)) t ht
    have hint : ∀ k : Fin n, ∫ ω, h z (ω k) ∂(Measure.pi (fun _ : Fin n => μ)) =
        ∫ z', h z z' ∂μ := by
      intro k
      have hg : Measurable (h z) := hh.comp (by fun_prop : Measurable fun w : Ω => (z, w))
      have hmap := (measurePreserving_eval (fun _ : Fin n => μ) k).map_eq
      have hint0 := integral_map (measurePreserving_eval (fun _ : Fin n => μ) k).measurable.aemeasurable
        (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval k) (f := h z)
        (by simpa [hmap] using hg.aestronglyMeasurable)
      have hint : ∫ ω, h z (ω k) ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, h z y ∂μ := by
        simpa [Function.eval, Function.comp_apply, hmap] using hint0.symm
      exact hint
    simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hb'
    simpa [S', Set.mem_ofPred_eq] using hb'
  have hENN : (Measure.pi (fun _ : Fin (n + 1) => μ)) (e ⁻¹' S') ≤
      ENNReal.ofReal (Real.exp (-t)) := by
    rw [hmp.measure_preimage_equiv, Measure.prod_apply hSm]
    calc ∫⁻ z, Measure.pi (fun _ : Fin n => μ) (Prod.mk z ⁻¹' S') ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-t)) ∂μ := lintegral_mono hinner
      _ = ENNReal.ofReal (Real.exp (-t)) := by simp
  rw [hpre]
  exact hENN

end RieszChaos
