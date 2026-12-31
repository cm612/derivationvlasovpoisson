module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedIntegral
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedBounds02

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedIntegral`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma m7rf_integral_fiberGoodSingle_le_pos_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ}
    (Z : Config N) (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec_s : ∀ z : Phase, lawD s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ))
    {l : ℝ} (hl : (row.d : ℝ) < l) (hl3 : l - (row.d : ℝ) < 3) :
    (∫ z : Phase, m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z
        ∂(oneParticleMeasure (lawD s))) ≤
      (8 * (20 * Cdec * dirichletI2) *
        ((2 : ℝ) ^ (3 - (l - (row.d : ℝ))) /
            (1 - (1 / 2 : ℝ) ^ (3 - (l - (row.d : ℝ)))) + 8 / 7)) *
        (signRstar row N) ^ (3 - (l - (row.d : ℝ))) := by
  have hI := m7rf_integral_fiberGoodSingle_le_gen (hf := hf) (row := row)
    (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
    hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := l) hl
  set β : ℝ := l - (row.d : ℝ) with hβdef
  have hβ0 : 0 < β := by rw [hβdef]; linarith
  have hβ3 : β < 3 := by rw [hβdef]; exact hl3
  have ha := signA_pos row hN
  have hRpos := signRstar_pos row hN
  have hLpos : 0 < 2 * signRstar row N := by positivity
  have hS := tsum_dyadic_rpow_mul_cube_le (a := signA row N)
    (L := 2 * signRstar row N) (β := β) ha hLpos hβ0 hβ3
  have h3β : 0 ≤ 3 - β := by linarith
  have hpowL : (2 * signRstar row N) ^ (3 - β) =
      (2 : ℝ) ^ (3 - β) * (signRstar row N) ^ (3 - β) := by
    rw [Real.mul_rpow (by norm_num) hRpos.le]
  have hpowR : (signA row N) ^ (3 - β) ≤ (signRstar row N) ^ (3 - β) :=
    Real.rpow_le_rpow ha.le (signA_le_signRstar hrow hN) h3β
  have hSbound : (∑' m : ℕ,
        (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-β) *
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
      ((2 : ℝ) ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
        (signRstar row N) ^ (3 - β) := by
    calc (∑' m : ℕ,
          (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-β) *
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)
        ≤ (2 * signRstar row N) ^ (3 - β) /
              (1 - (1 / 2 : ℝ) ^ (3 - β)) +
            (8 / 7 : ℝ) * (signA row N) ^ (3 - β) := hS
      _ = ((2 : ℝ) ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β))) *
              (signRstar row N) ^ (3 - β) +
            (8 / 7 : ℝ) * (signA row N) ^ (3 - β) := by rw [hpowL]; ring
      _ ≤ ((2 : ℝ) ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β))) *
              (signRstar row N) ^ (3 - β) +
            (8 / 7 : ℝ) * (signRstar row N) ^ (3 - β) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpowR (by norm_num))
      _ = ((2 : ℝ) ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (signRstar row N) ^ (3 - β) := by ring
  have hK3nn : 0 ≤ 8 * (20 * Cdec * dirichletI2) := by
    have hK3 : 0 ≤ 20 * Cdec * dirichletI2 :=
      mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg
    positivity
  have hstep := mul_le_mul_of_nonneg_left hSbound hK3nn
  calc (∫ z : Phase, m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z
        ∂(oneParticleMeasure (lawD s)))
      ≤ 8 * (20 * Cdec * dirichletI2) *
          (∑' m : ℕ,
            (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-β) *
              ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) := hI
    _ ≤ 8 * (20 * Cdec * dirichletI2) *
          (((2 : ℝ) ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (signRstar row N) ^ (3 - β)) := hstep
    _ = (8 * (20 * Cdec * dirichletI2) *
          ((2 : ℝ) ^ (3 - (l - (row.d : ℝ))) /
              (1 - (1 / 2 : ℝ) ^ (3 - (l - (row.d : ℝ)))) + 8 / 7)) *
          (signRstar row N) ^ (3 - (l - (row.d : ℝ))) := by
        rw [hβdef]; ring

lemma m7rf_integral_fiberGoodSingle_three_zero_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ}
    (Z : Config N) (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec_s : ∀ z : Phase, lawD s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ))
    (hd : (row.d : ℝ) = 0) :
    (∫ z : Phase, m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z
        ∂(oneParticleMeasure (lawD s))) ≤
      8 * (20 * Cdec * dirichletI2) * 4 *
        (1 + Real.log ((2 * signRstar row N) / signA row N)) := by
  have hI := m7rf_integral_fiberGoodSingle_le_gen (hf := hf) (row := row)
    (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
    hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := (3 : ℝ)) (by linarith)
  have ha := signA_pos row hN
  have hRpos := signRstar_pos row hN
  have hLpos : 0 < 2 * signRstar row N := by positivity
  have haL : signA row N ≤ 2 * signRstar row N := by
    have := signA_le_signRstar hrow hN; linarith
  have hS := tsum_dyadic_rpow_mul_cube_three_le (a := signA row N)
    (L := 2 * signRstar row N) ha hLpos haL
  have hS3 : (∑' m : ℕ,
      (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^
          (-(3 - (row.d : ℝ))) *
        ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
      4 * (1 + Real.log ((2 * signRstar row N) / signA row N)) := by
    simpa [hd] using hS
  have hK3nn : 0 ≤ 8 * (20 * Cdec * dirichletI2) := by
    have hK3 : 0 ≤ 20 * Cdec * dirichletI2 :=
      mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg
    positivity
  calc (∫ z : Phase, m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z
        ∂(oneParticleMeasure (lawD s)))
      ≤ 8 * (20 * Cdec * dirichletI2) *
          (∑' m : ℕ,
            (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^
                (-(3 - (row.d : ℝ))) *
              ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) := hI
    _ ≤ 8 * (20 * Cdec * dirichletI2) *
          (4 * (1 + Real.log ((2 * signRstar row N) / signA row N))) :=
        mul_le_mul_of_nonneg_left hS3 hK3nn
    _ = 8 * (20 * Cdec * dirichletI2) * 4 *
          (1 + Real.log ((2 * signRstar row N) / signA row N)) := by ring

end RieszChaos.ProofsB.S11
