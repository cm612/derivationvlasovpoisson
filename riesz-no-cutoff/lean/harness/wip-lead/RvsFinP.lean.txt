module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

variable {Ω : Type} [MeasurableSpace Ω]

lemma pi_int_mul {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ}
    (hKm : Measurable (fun p : Ω × Ω => K p.1 p.2)) (hKb : ∃ C : ℝ, ∀ z z' : Ω, |K z z'| ≤ C)
    {N : ℕ} (i j k l : Fin N) :
    Integrable (fun Z : Fin N → Ω => K (Z i) (Z j) * K (Z k) (Z l))
      (Measure.pi fun _ : Fin N => μ) := by
  obtain ⟨C, hC⟩ := hKb
  have m1 : Measurable (fun Z : Fin N → Ω => K (Z i) (Z j)) :=
    Measurable.comp (g := fun p : Ω × Ω => K p.1 p.2) (f := fun Z : Fin N → Ω => (Z i, Z j)) hKm
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have m2 : Measurable (fun Z : Fin N → Ω => K (Z k) (Z l)) :=
    Measurable.comp (g := fun p : Ω × Ω => K p.1 p.2) (f := fun Z : Fin N → Ω => (Z k, Z l)) hKm
      ((measurable_pi_apply k).prodMk (measurable_pi_apply l))
  refine Integrable.of_bound (C := C * C) (m1.mul m2).aestronglyMeasurable
    (ae_of_all _ fun Z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Z i) (Z j))
  exact mul_le_mul (hC _ _) (hC _ _) (abs_nonneg _) h0

lemma pi_zero_unique {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ}
    (hKm : Measurable (fun p : Ω × Ω => K p.1 p.2)) (hKb : ∃ C : ℝ, ∀ z z' : Ω, |K z z'| ≤ C)
    {m : ℕ} {r s u v : Fin (m + 1)}
    (hrs : r ≠ s) (hru : r ≠ u) (hrv : r ≠ v)
    (hcentre : ∀ c : Ω, ∫ x : Ω, K x c ∂μ = 0) :
    ∫ Z : Fin (m + 1) → Ω, K (Z r) (Z s) * K (Z u) (Z v) ∂(Measure.pi fun _ : Fin (m + 1) => μ) = 0 := by
  let α : Fin (m + 1) → Type := fun _ => Ω
  let e := MeasurableEquiv.piFinSuccAbove α r
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) r
  obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (show s ≠ r from Ne.symm hrs)
  obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq (show u ≠ r from Ne.symm hru)
  obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq (show v ≠ r from Ne.symm hrv)
  let g : Ω × (Fin m → Ω) → ℝ := fun p => K p.1 (p.2 s') * K (p.2 u') (p.2 v')
  have hcomp : (fun Z : Fin (m + 1) → Ω => K (Z r) (Z s) * K (Z u) (Z v)) = fun Z => g (e Z) := by
    funext Z
    simp [g, e, Fin.removeNth_apply, hs', hu', hv']
  have hF_int := pi_int_mul hKm hKb (μ := μ) r s u v
  have hg_int : Integrable g (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def, hcomp, e] using hF_int
  rw [hcomp, hmp.integral_comp' g, integral_prod_symm g hg_int]
  have hinner : ∀ rest : Fin m → Ω, ∫ x : Ω, g (x, rest) ∂μ = 0 := by
    intro rest
    simp only [g]
    rw [integral_mul_const, hcentre (rest s'), zero_mul]
  simp_rw [hinner]
  simp

lemma pi_pair_sq {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → Ω → ℝ}
    (hKm : Measurable (fun p : Ω × Ω => K p.1 p.2)) (hKb : ∃ C : ℝ, ∀ z z' : Ω, |K z z'| ≤ C)
    {m : ℕ} {r s : Fin (m + 1)} (hrs : r ≠ s) :
    ∫ Z : Fin (m + 1) → Ω, (K (Z r) (Z s)) ^ 2 ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      ∫ x : Ω, ∫ y : Ω, K x y ^ 2 ∂μ ∂μ := by
  let α : Fin (m + 1) → Type := fun _ => Ω
  let e := MeasurableEquiv.piFinSuccAbove α r
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) r
  obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (show s ≠ r from Ne.symm hrs)
  let g : Ω × (Fin m → Ω) → ℝ := fun p => (K p.1 (p.2 s')) ^ 2
  have hcomp : (fun Z : Fin (m + 1) → Ω => (K (Z r) (Z s)) ^ 2) = fun Z => g (e Z) := by
    funext Z
    simp [g, e, Fin.removeNth_apply, hs']
  have hF_int : Integrable (fun Z : Fin (m + 1) → Ω => (K (Z r) (Z s)) ^ 2)
      (Measure.pi fun _ : Fin (m + 1) => μ) := by
    simpa [sq] using pi_int_mul hKm hKb (μ := μ) r s r s
  have hg_int : Integrable g (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def, hcomp, e] using hF_int
  rw [hcomp, hmp.integral_comp' g, integral_prod g hg_int]
  have hm_pos : 0 < m := by
    have := s'.isLt
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let β : Fin (n + 1) → Type := fun _ => Ω
  let e2 := MeasurableEquiv.piFinSuccAbove β s'
  have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) s'
  have hinner : ∀ x : Ω, ∫ rest : Fin (n + 1) → Ω, (K x (rest s')) ^ 2
      ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ y : Ω, (K x y) ^ 2 ∂μ := by
    intro x
    let h : Ω × (Fin n → Ω) → ℝ := fun q => (K x q.1) ^ 2
    have hcomp2 : (fun rest : Fin (n + 1) → Ω => (K x (rest s')) ^ 2) = fun rest => h (e2 rest) := by
      funext rest
      simp [h, e2]
    rw [hcomp2, hmp2.integral_comp' h]
    rw [integral_fun_fst (fun y : Ω => (K x y) ^ 2)]
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
      Measure.pi.instIsProbabilityMeasure _
    simp
  simp_rw [g, hinner]

end RieszChaos.ProofsB
