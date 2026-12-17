module

public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bernstein conditional on the centre of a row

Realises "Bernstein's inequality conditional on the centre of a row" (rev4 §3.1, R4.3.1; node
A.I6.2), used for R4.3.5 and R4.4.15. For `Z = (z₁,…,z_N)` i.i.d. `μ`, `i₀` fixed and
`0 ≤ h ≤ b`, the row sum `∑_{j ≠ i₀} h(z_{i₀}, z_j)` exceeds
`2 ((N-1) ∫ h(z_{i₀}, ·) dμ + t b)` with probability at most `e^{-t}`.
Differs from the paper: explicit constant `2`; the conditioning is a Fubini over `z_{i₀}`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory

/-- Row Bernstein (R4.3.1, A.I6.2): for `h : α → α → ℝ` with values in `[0, b]` and a fixed centre
index `i₀`, under `μ^{⊗N}`, the row sum exceeds `2 ((N-1) m(z_{i₀}) + t b)`, with
`m(z) = ∫ h(z, z') dμ(z')`, with probability at most `e^{-t}`. -/
theorem bernstein_row_conditional {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (i₀ : Fin N) (h : α → α → ℝ) (b : ℝ) (hb : 0 < b)
    (hh : Measurable (Function.uncurry h)) (h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b)
    (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i₀) z' ∂μ + t * b) ≤
          ∑ j ∈ Finset.univ.erase i₀, h (Z i₀) (Z j)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i₀.pos; omega⟩
  classical
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i₀ with he
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i₀
  set S' : Set (α × (Fin n → α)) := {p | 2 * (((n : ℕ) : ℝ) * ∫ z', h p.1 z' ∂μ + t * b) ≤
    ∑ k : Fin n, h p.1 (p.2 k)} with hS'
  have hpre : {Z : Fin (n + 1) → α | 2 * ((((n + 1 - 1 : ℕ)) : ℝ) * ∫ z', h (Z i₀) z' ∂μ + t * b) ≤
          ∑ j ∈ Finset.univ.erase i₀, h (Z i₀) (Z j)} = e ⁻¹' S' := by
    ext Z
    have hsum : ∑ j ∈ Finset.univ.erase i₀, h (Z i₀) (Z j) = ∑ k : Fin n, h (Z i₀) (Z (i₀.succAbove k)) := by
      have h1 := Fin.sum_univ_succAbove (fun j => h (Z i₀) (Z j)) i₀
      have h2 := Finset.add_sum_erase Finset.univ (fun j => h (Z i₀) (Z j)) (Finset.mem_univ i₀)
      linarith
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS', hsum, he, MeasurableEquiv.piFinSuccAbove_apply,
      Nat.add_sub_cancel]
    rfl
  have hSm : MeasurableSet S' := by
    apply measurableSet_le
    · have hm : Measurable fun z : α => ∫ z', h z z' ∂μ :=
        (StronglyMeasurable.integral_prod_right' (f := Function.uncurry h) (ν := μ)
          hh.stronglyMeasurable).measurable
      have : Measurable fun p : α × (Fin n → α) => ∫ z', h p.1 z' ∂μ := hm.comp measurable_fst
      fun_prop
    · exact Finset.measurable_sum _ fun k _ =>
        hh.comp (by fun_prop : Measurable fun p : α × (Fin n → α) => (p.1, p.2 k))
  rw [hpre, hmp.measure_preimage_equiv, Measure.prod_apply hSm]
  calc ∫⁻ z, Measure.pi (fun _ : Fin n => μ) (Prod.mk z ⁻¹' S') ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-t)) ∂μ := by
        apply lintegral_mono
        intro z
        have hb' := bernstein_sum_le (Measure.pi (fun _ : Fin n => μ))
          (fun (k : Fin n) (ω : Fin n → α) => h z (ω k)) b hb
          (fun k => (hh.comp (by fun_prop : Measurable fun ω : Fin n → α => (z, ω k))))
          (iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => h z)
            (fun _ => (hh.comp (by fun_prop : Measurable fun w : α => (z, w))).aemeasurable))
          (fun k => Filter.Eventually.of_forall fun ω => h0 z (ω k)) t ht
        have hint : ∀ k : Fin n, ∫ ω, h z (ω k) ∂(Measure.pi (fun _ : Fin n => μ)) = ∫ z', h z z' ∂μ := by
          intro k
          have hg : Measurable (h z) := hh.comp (by fun_prop : Measurable fun w : α => (z, w))
          have := integral_map (measurePreserving_eval (fun _ : Fin n => μ) k).measurable.aemeasurable
            (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval k) (f := h z)
            (by rw [(measurePreserving_eval (fun _ : Fin n => μ) k).map_eq]; exact hg.aestronglyMeasurable)
          rw [(measurePreserving_eval (fun _ : Fin n => μ) k).map_eq] at this
          simpa [Function.eval] using this.symm
        simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb'
        exact hb'
    _ = _ := by simp

end CoulombCutoff
