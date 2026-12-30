module

public import RieszChaos.ProofsB.Lead.CltMain5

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

/-- Bound of the error as a function of the three quantities. -/
noncomputable def cltG3 (t v a b c : ℝ) : ℝ :=
  2 * a + Real.exp (t ^ 2 * (v / 2 + 1) / 2) * (t ^ 2 / 2 * (Real.sqrt a + (v + 1) * a))
    + Real.exp (t ^ 2 * (v / 2 + 1) / 2) * Real.exp (t ^ 2 * (v / 2 + 1) / 2)
      * (t ^ 4 / 2 * b + 4 * |t| ^ 3 * c)

noncomputable def cltDn (μ : Measure X) (H : X → X → ℝ) (R v : ℝ) (n : ℕ) : ℝ :=
  2 * (R ^ 2 / ((n : ℝ) + 1) + 2 * cltG2 μ H)
    + 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * (∑ a : Fin (n + 1), cltW a a) * cltVN μ H - v / 2) ^ 2

noncomputable def cltSn (μ : Measure X) (H : X → X → ℝ) (L R v : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) + 1)⁻¹) * (v / 2 + Real.sqrt (cltDn μ H R v n))
    + Real.sqrt (((n : ℝ) + 1)⁻¹) * (L ^ 2 * R / ((n : ℝ) + 1) + 3 * R ^ 2) / 4

noncomputable def cltFn (L R : ℝ) (n : ℕ) : ℝ :=
  L ^ 2 * R / ((n : ℝ) + 1) ^ 2 + 3 * R ^ 2 / ((n : ℝ) + 1)

lemma clt_absmean_le {ν : Measure X} [IsProbabilityMeasure ν] {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ y, |g y| ≤ C) :
    ∫ y, |g y| ∂ν ≤ Real.sqrt (∫ y, g y ^ 2 ∂ν) := by
  calc ∫ y, |g y| ∂ν = Real.sqrt ((∫ y, |g y| ∂ν) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (clt_mean_abs_sq hg hb)

section Sums2

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ} {n : ℕ}

lemma clt_cltG_alt (hs : ∀ x y, H x y = H y x) (x y : X) :
    cltG μ H x y = ∫ w, H x w * H w y ∂μ := by
  unfold cltG
  congr 1
  funext w
  rw [hs w y]

lemma clt_cltVN_alt : cltVN μ H = ∫ x, ∫ y, H x y ^ 2 ∂μ ∂μ := by
  simp only [cltVN, cltG, sq]

lemma clt_X2_sum (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) :
    ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ Z, ∑ k : Fin (n + 1), cltVk μ H k Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have h1 : ∀ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ Z, cltVk μ H k Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
    intro k
    have hX := clt_xk_meas hm k
    have hXb : ∀ Z, |cltXk H k Z| ≤ L := fun Z => clt_xk_bdd hb hL0 k Z
    exact clt_coord_eq (μ := μ) k (fun Z => cltXk H k Z ^ 2) (hX.pow_const 2) (C := L ^ 2)
      (fun Z => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hXb Z) 2)
  have hVi : ∀ k : Fin (n + 1), Integrable (fun Z => cltVk μ H k Z)
      (Measure.pi fun _ : Fin (n + 1) => μ) :=
    fun k => clt_integrable_bdd (clt_vk_meas hm k) (C := L ^ 2)
      (fun Z => clt_vk_bdd hb hL0 k Z)
  calc ∑ k : Fin (n + 1), ∫ Z, cltXk H k Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∑ k : Fin (n + 1), ∫ Z, cltVk μ H k Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) :=
        Finset.sum_congr rfl fun k _ => h1 k
    _ = _ := (integral_finsetSum _ fun k _ => hVi k).symm

lemma clt_Vt_le (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (v : ℝ) :
    ∫ Z, ∑ k : Fin (n + 1), cltVk μ H k Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ v / 2 + Real.sqrt (∫ Z, ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) ^ 2
          ∂(Measure.pi fun _ : Fin (n + 1) => μ)) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  have hVt_m : Measurable (fun Z : Fin (n + 1) → X => ∑ k : Fin (n + 1), cltVk μ H k Z) :=
    Finset.measurable_sum _ fun k _ => clt_vk_meas hm k
  have hgm : Measurable (fun Z : Fin (n + 1) → X => (∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2) :=
    hVt_m.sub measurable_const
  have hgb : ∀ Z : Fin (n + 1) → X,
      |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| ≤ ((n : ℝ) + 1) * L ^ 2 + |v / 2| := fun Z => by
    have h1 := clt_vt_bdd (n := n) (μ := μ) hb hL0 Z
    calc |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2|
        ≤ |∑ k : Fin (n + 1), cltVk μ H k Z| + |v / 2| := abs_sub _ _
      _ ≤ _ := by linarith
  have hmean := clt_absmean_le (ν := P) hgm hgb
  have hVi : Integrable (fun Z : Fin (n + 1) → X => ∑ k : Fin (n + 1), cltVk μ H k Z) P :=
    clt_integrable_bdd hVt_m (C := ((n : ℝ) + 1) * L ^ 2) (fun Z => clt_vt_bdd (n := n) (μ := μ) hb hL0 Z)
  have hai : Integrable (fun Z : Fin (n + 1) → X =>
      |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2|) P :=
    clt_integrable_bdd (continuous_abs.measurable.comp hgm)
      (C := ((n : ℝ) + 1) * L ^ 2 + |v / 2|) (fun Z => by rw [abs_abs]; exact hgb Z)
  calc ∫ Z, ∑ k : Fin (n + 1), cltVk μ H k Z ∂P
      ≤ ∫ Z, (|(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| + v / 2) ∂P :=
        integral_mono hVi (hai.add (integrable_const _)) fun Z => by
          have := le_abs_self ((∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2)
          linarith
    _ = ∫ Z, |(∑ k : Fin (n + 1), cltVk μ H k Z) - v / 2| ∂P + v / 2 := by
        rw [integral_add hai (integrable_const _)]
        simp
    _ ≤ _ := by linarith

end Sums2

end RieszChaos.ProofsB
