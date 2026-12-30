module

public import RieszChaos.ProofsB.Lead.CltMain2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

section Assembly

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ} {n : ℕ}

lemma clt_jensen_k (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (k : Fin (n + 1)) :
    ∫ Z, cltVk μ H k Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ ∫ Z, cltXk H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  have hX4 : Measurable (fun Z => cltXk H k Z ^ 4) := ((clt_xk_meas hm k).pow_const 4)
  have hX4b : ∀ Z, |cltXk H k Z ^ 4| ≤ L ^ 4 := fun Z => by
    have h4 : cltXk H k Z ^ 4 = |cltXk H k Z| ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h4, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (clt_xk_bdd hb hL0 k Z) 4
  have hcoord := clt_coord_eq (μ := μ) k (fun Z => cltXk H k Z ^ 4) hX4 (C := L ^ 4) (fun Z => hX4b Z)
  have hinner : Measurable (fun Z => ∫ x, cltXk H k (Function.update Z k x) ^ 4 ∂μ) := by
    have hF : Measurable (fun p : (Fin (n + 1) → X) × X =>
        cltXk H k (Function.update p.1 k p.2) ^ 4) :=
      (((clt_xk_meas hm k).comp measurable_update').pow_const 4)
    exact clt_meas_param hF
  have hinnerb : ∀ Z, |∫ x, cltXk H k (Function.update Z k x) ^ 4 ∂μ| ≤ L ^ 4 := fun Z =>
    clt_inner_bdd (fun x => hX4b _)
  have hVm : Measurable (fun Z => cltVk μ H k Z ^ 2) := ((clt_vk_meas hm k).pow_const 2)
  have hVb : ∀ Z, |cltVk μ H k Z ^ 2| ≤ L ^ 4 := fun Z => by
    rw [abs_pow]
    calc |cltVk μ H k Z| ^ 2 ≤ (L ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (clt_vk_bdd hb hL0 k Z) 2
      _ = L ^ 4 := by ring
  rw [hcoord]
  refine integral_mono (clt_integrable_bdd hVm hVb) ?_ ?_
  · exact clt_integrable_bdd hinner hinnerb
  · intro Z
    have hg : Measurable (fun x => cltXk H k (Function.update Z k x)) :=
      (clt_xk_meas hm k).comp (measurable_update (f := Z) (a := k))
    have hgb : ∀ x, |cltXk H k (Function.update Z k x)| ≤ L := fun x => clt_xk_bdd hb hL0 k _
    exact clt_jensen hg hgb

/-- Pointwise comparison of the stopped variance with its stopped sum. -/
lemma clt_Q_vs_Vt {Vt Q v : ℝ} (hv : 0 ≤ v) (hQ0 : 0 ≤ Q) (hQc : Q ≤ v / 2 + 1)
    (hVQ : Vt ≤ v / 2 + 1 → Q = Vt) (hVt : 0 ≤ Vt) :
    |Q - v / 2| ≤ |Vt - v / 2| + (v + 1) * (Vt - v / 2) ^ 2 := by
  by_cases h : Vt ≤ v / 2 + 1
  · rw [hVQ h]
    have : 0 ≤ (v + 1) * (Vt - v / 2) ^ 2 := by positivity
    linarith
  · push_neg at h
    have hsq : 1 ≤ (Vt - v / 2) ^ 2 := by
      have : 1 ≤ Vt - v / 2 := by linarith
      nlinarith
    have hQb : |Q - v / 2| ≤ v + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have : v + 1 ≤ (v + 1) * (Vt - v / 2) ^ 2 := by nlinarith
    have : 0 ≤ |Vt - v / 2| := abs_nonneg _
    linarith

lemma clt_wf_meas {c t : ℝ} {Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hXm : ∀ k, Measurable (Xf k)) (hVm : ∀ k, Measurable (Vk k)) (m : ℕ) :
    Measurable (cltWf c t Xf Vk m) := by
  have hSm : ∀ k, Measurable (cltS c Vk k) := fun k => clt_S_meas hVm k
  have hXpm : ∀ j, Measurable (cltXp c Xf Vk j) := fun j => (hSm j).mul (hXm j)
  have hVpm : ∀ j, Measurable (cltVp c Vk j) := fun j => (hSm j).mul (hVm j)
  unfold cltWf
  refine Measurable.mul ?_ ?_
  · exact Complex.measurable_exp.comp
      (Complex.measurable_ofReal.comp (measurable_const.mul (cltPS_meas _ hXpm m))
        |>.const_mul Complex.I)
  · exact Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_const.mul (cltPS_meas _ hVpm m)).div_const 2))

/-- Bound on the total conditional variance. -/
lemma clt_vt_bdd {L : ℝ} (hb : ∀ x y, |H x y| ≤ L) (hL0 : 0 ≤ L) (Z : Fin (n + 1) → X) :
    |∑ k : Fin (n + 1), cltVk μ H k Z| ≤ ((n : ℝ) + 1) * L ^ 2 := by
  calc |∑ k : Fin (n + 1), cltVk μ H k Z| ≤ ∑ k : Fin (n + 1), |cltVk μ H k Z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (n + 1), L ^ 2 :=
        Finset.sum_le_sum fun k _ => clt_vk_bdd hb hL0 k Z
    _ = ((n : ℝ) + 1) * L ^ 2 := by simp

end Assembly

end RieszChaos.ProofsB
