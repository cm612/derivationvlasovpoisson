module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1Wrappers

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1Wrappers`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma productLaw_eq_pi'_gen {lawN : ℕ → ℝ → Phase → ℝ} (s : ℝ) (N : ℕ) :
    productLaw (lawN N) s N = Measure.pi (fun _ : Fin N => vlasovMeasure (lawN N) s) := rfl

lemma productLaw_star2_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)]
    {a0 a1 a2 : Fin N} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (w : Phase → ℝ≥0∞) (F H : Phase → Phase → ℝ≥0∞)
    (hw : Measurable w) (hF : Measurable (Function.uncurry F))
    (hH : Measurable (Function.uncurry H))
    {A B C : ℝ≥0∞}
    (hwint : ∫⁻ c : Phase, w c ∂(vlasovMeasure (lawN N) s) ≤ C)
    (hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure (lawN N) s) ≤ A)
    (hHB : ∀ c : Phase, ∫⁻ z : Phase, H z c ∂(vlasovMeasure (lawN N) s) ≤ B) :
    ∫⁻ Z : Config N, w (Z a0) * F (Z a1) (Z a0) * H (Z a2) (Z a0)
        ∂(productLaw (lawN N) s N) ≤ C * A * B := by
  let μ := vlasovMeasure (lawN N) s
  let g : Fin 3 → Fin N := ![a0, a1, a2]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let F3 : (Fin 3 → Phase) → ℝ≥0∞ := fun x =>
    w (x 0) * F (x 1) (x 0) * H (x 2) (x 0)
  have hF3 : Measurable F3 := by
    have h1 : Measurable (fun x : Fin 3 → Phase => w (x 0)) :=
      hw.comp (measurable_pi_apply 0)
    have h2 : Measurable (fun x : Fin 3 → Phase => F (x 1) (x 0)) :=
      measurable_uncurry_comp hF (measurable_pi_apply 1) (measurable_pi_apply 0)
    have h3 : Measurable (fun x : Fin 3 → Phase => H (x 2) (x 0)) :=
      measurable_uncurry_comp hH (measurable_pi_apply 2) (measurable_pi_apply 0)
    exact (h1.mul h2).mul h3
  calc ∫⁻ Z : Config N, w (Z a0) * F (Z a1) (Z a0) * H (Z a2) (Z a0)
        ∂(productLaw (lawN N) s N)
      = ∫⁻ x : Fin 3 → Phase, F3 x ∂(Measure.pi fun _ : Fin 3 => μ) := by
        rw [productLaw_eq_pi'_gen (lawN := lawN) s N]
        have h := inda_lintegral_marginal μ g hg F3 hF3
        refine Eq.trans ?_ h
        simp [F3, g, μ]
    _ ≤ C * A * B :=
        lintegral_pi3_star2_le μ w F H hw hF hH hwint hFA hHB

lemma productLaw_star3_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)]
    {a0 a1 a2 a3 : Fin N} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (w : Phase → ℝ≥0∞) (F H K : Phase → Phase → ℝ≥0∞)
    (hw : Measurable w) (hF : Measurable (Function.uncurry F))
    (hH : Measurable (Function.uncurry H))
    (hK : Measurable (Function.uncurry K))
    {A B D C : ℝ≥0∞}
    (hwint : ∫⁻ c : Phase, w c ∂(vlasovMeasure (lawN N) s) ≤ C)
    (hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure (lawN N) s) ≤ A)
    (hHB : ∀ c : Phase, ∫⁻ z : Phase, H z c ∂(vlasovMeasure (lawN N) s) ≤ B)
    (hKD : ∀ c : Phase, ∫⁻ z : Phase, K z c ∂(vlasovMeasure (lawN N) s) ≤ D) :
    ∫⁻ Z : Config N, w (Z a0) * F (Z a1) (Z a0) * H (Z a2) (Z a0) *
        K (Z a3) (Z a0) ∂(productLaw (lawN N) s N) ≤ C * A * B * D := by
  let μ := vlasovMeasure (lawN N) s
  let g : Fin 4 → Fin N := ![a0, a1, a2, a3]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let F4 : (Fin 4 → Phase) → ℝ≥0∞ := fun x =>
    w (x 0) * F (x 1) (x 0) * H (x 2) (x 0) * K (x 3) (x 0)
  have hF4 : Measurable F4 := by
    have h1 : Measurable (fun x : Fin 4 → Phase => w (x 0)) :=
      hw.comp (measurable_pi_apply 0)
    have h2 : Measurable (fun x : Fin 4 → Phase => F (x 1) (x 0)) :=
      measurable_uncurry_comp hF (measurable_pi_apply 1) (measurable_pi_apply 0)
    have h3 : Measurable (fun x : Fin 4 → Phase => H (x 2) (x 0)) :=
      measurable_uncurry_comp hH (measurable_pi_apply 2) (measurable_pi_apply 0)
    have h4 : Measurable (fun x : Fin 4 → Phase => K (x 3) (x 0)) :=
      measurable_uncurry_comp hK (measurable_pi_apply 3) (measurable_pi_apply 0)
    exact ((h1.mul h2).mul h3).mul h4
  calc ∫⁻ Z : Config N, w (Z a0) * F (Z a1) (Z a0) * H (Z a2) (Z a0) *
        K (Z a3) (Z a0) ∂(productLaw (lawN N) s N)
      = ∫⁻ x : Fin 4 → Phase, F4 x ∂(Measure.pi fun _ : Fin 4 => μ) := by
        rw [productLaw_eq_pi'_gen (lawN := lawN) s N]
        have h := inda_lintegral_marginal μ g hg F4 hF4
        refine Eq.trans ?_ h
        simp [F4, g, μ]
    _ ≤ C * A * B * D :=
        lintegral_pi4_star3_le μ w F H K hw hF hH hK hwint hFA hHB hKD

lemma productLaw_chain_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)]
    {a0 a1 a2 a3 : Fin N} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (F H K : Phase → Phase → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F))
    (hH : Measurable (Function.uncurry H))
    (hK : Measurable (Function.uncurry K))
    {A B C : ℝ≥0∞}
    (hFA : ∀ x0 : Phase, ∫⁻ x1 : Phase, F x0 x1 ∂(vlasovMeasure (lawN N) s) ≤ A)
    (hHB : ∀ x1 : Phase, ∫⁻ x2 : Phase, H x1 x2 ∂(vlasovMeasure (lawN N) s) ≤ B)
    (hKC : ∀ x2 : Phase, ∫⁻ x3 : Phase, K x2 x3 ∂(vlasovMeasure (lawN N) s) ≤ C) :
    ∫⁻ Z : Config N, F (Z a0) (Z a1) * H (Z a1) (Z a2) * K (Z a2) (Z a3)
        ∂(productLaw (lawN N) s N) ≤ A * B * C := by
  let μ := vlasovMeasure (lawN N) s
  let g : Fin 4 → Fin N := ![a0, a1, a2, a3]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let F4 : (Fin 4 → Phase) → ℝ≥0∞ := fun x =>
    F (x 0) (x 1) * H (x 1) (x 2) * K (x 2) (x 3)
  have hF4 : Measurable F4 := by
    have h1 : Measurable (fun x : Fin 4 → Phase => F (x 0) (x 1)) :=
      measurable_uncurry_comp hF (measurable_pi_apply 0) (measurable_pi_apply 1)
    have h2 : Measurable (fun x : Fin 4 → Phase => H (x 1) (x 2)) :=
      measurable_uncurry_comp hH (measurable_pi_apply 1) (measurable_pi_apply 2)
    have h3 : Measurable (fun x : Fin 4 → Phase => K (x 2) (x 3)) :=
      measurable_uncurry_comp hK (measurable_pi_apply 2) (measurable_pi_apply 3)
    exact (h1.mul h2).mul h3
  calc ∫⁻ Z : Config N, F (Z a0) (Z a1) * H (Z a1) (Z a2) * K (Z a2) (Z a3)
        ∂(productLaw (lawN N) s N)
      = ∫⁻ x : Fin 4 → Phase, F4 x ∂(Measure.pi fun _ : Fin 4 => μ) := by
        rw [productLaw_eq_pi'_gen (lawN := lawN) s N]
        have h := inda_lintegral_marginal μ g hg F4 hF4
        refine Eq.trans ?_ h
        simp [F4, g, μ]
    _ ≤ A * B * C := lintegral_pi4_chain_le μ F H K hF hH hK hFA hHB hKC

lemma productLaw_triangle_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)]
    {a0 a1 a2 : Fin N} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (G : Phase → Phase → ℝ≥0∞) (F : Phase → Phase → Phase → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G))
    (hF : Measurable (fun p : Phase × Phase × Phase => F p.1 p.2.1 p.2.2))
    {A B : ℝ≥0∞}
    (hGint : ∀ x0 : Phase, ∫⁻ x1 : Phase, G x1 x0 ∂(vlasovMeasure (lawN N) s) ≤ B)
    (hFint : ∀ x0 x1 : Phase, ∫⁻ x2 : Phase, F x2 x1 x0 ∂(vlasovMeasure (lawN N) s) ≤ A) :
    ∫⁻ Z : Config N, G (Z a1) (Z a0) * F (Z a2) (Z a1) (Z a0)
        ∂(productLaw (lawN N) s N) ≤ A * B := by
  let μ := vlasovMeasure (lawN N) s
  let g : Fin 3 → Fin N := ![a0, a1, a2]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let F3 : (Fin 3 → Phase) → ℝ≥0∞ := fun x =>
    G (x 1) (x 0) * F (x 2) (x 1) (x 0)
  have hF3 : Measurable F3 := by
    have h1 : Measurable (fun x : Fin 3 → Phase => G (x 1) (x 0)) :=
      measurable_uncurry_comp hG (measurable_pi_apply 1) (measurable_pi_apply 0)
    have h2 : Measurable (fun x : Fin 3 → Phase => F (x 2) (x 1) (x 0)) :=
      measurable_uncurry3_comp hF (measurable_pi_apply 2) (measurable_pi_apply 1)
        (measurable_pi_apply 0)
    exact h1.mul h2
  calc ∫⁻ Z : Config N, G (Z a1) (Z a0) * F (Z a2) (Z a1) (Z a0)
        ∂(productLaw (lawN N) s N)
      = ∫⁻ x : Fin 3 → Phase, F3 x ∂(Measure.pi fun _ : Fin 3 => μ) := by
        rw [productLaw_eq_pi'_gen (lawN := lawN) s N]
        have h := inda_lintegral_marginal μ g hg F3 hF3
        refine Eq.trans ?_ h
        simp [F3, g, μ]
    _ ≤ A * B := lintegral_pi3_triangle_le μ G F hG hF hGint hFint

lemma productLaw_left_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure (lawN N) s)]
    {a0 a1 : Fin N} (h01 : a0 ≠ a1)
    (F : Phase → Phase → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    {A : ℝ≥0∞}
    (hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure (lawN N) s) ≤ A) :
    ∫⁻ Z : Config N, F (Z a1) (Z a0) ∂(productLaw (lawN N) s N) ≤ A := by
  let μ := vlasovMeasure (lawN N) s
  let g : Fin 2 → Fin N := ![a0, a1]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let F2 : (Fin 2 → Phase) → ℝ≥0∞ := fun x => F (x 1) (x 0)
  have hF2 : Measurable F2 :=
    measurable_uncurry_comp hF (measurable_pi_apply 1) (measurable_pi_apply 0)
  calc ∫⁻ Z : Config N, F (Z a1) (Z a0) ∂(productLaw (lawN N) s N)
      = ∫⁻ x : Fin 2 → Phase, F2 x ∂(Measure.pi fun _ : Fin 2 => μ) := by
        rw [productLaw_eq_pi'_gen (lawN := lawN) s N]
        have h := inda_lintegral_marginal μ g hg F2 hF2
        refine Eq.trans ?_ h
        simp [F2, g, μ]
    _ ≤ A := lintegral_pi2_left_le μ F hF hFA

end RieszChaos.ProofsB.S10.R1
