module

public import RieszChaos.ProofsB.Cut.ForestExceptional
public import RieszChaos.ProofsB.Cut.TriTailSplit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def cut_forest_pair_power (r : ScalesRow) (q : ℕ) : ℝ :=
  (r.Rstar : ℝ) * (2 + 2 * (r.d : ℝ)) + q * ((r.m : ℝ) + 2 * (r.b : ℝ))

theorem cut_forest_pair_power_eq (r : ScalesRow) {N : ℕ} (hn : 1 ≤ N) (q : ℕ) :
    (N:ℝ)^(-cut_forest_pair_power r q) =
    signRstar r N ^ (2 + 2 * (r.d:ℝ)) * signM r N ^ q := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  unfold cut_forest_pair_power signM signRstar signm signB lengthScale
  rw [← Real.rpow_mul hN.le,← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN,
    ← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN]
  congr 1
  push_cast
  ring

theorem cut_forest_pair_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x y f : Ω → ℝ) (hx : Measurable x) (hb : ∀ z, f z ≤ |x z| * |y z|)
    {B : ℝ} (hB : 0 ≤ B)
    (h1 : (∫⁻ z, ENNReal.ofReal ((x z)^2) ∂μ) ≤ ENNReal.ofReal B)
    (h2 : (∫⁻ z, ENNReal.ofReal ((y z)^2) ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal (B + B) := by
  rw [ENNReal.ofReal_add hB hB]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← lintegral_add_left (hx.pow_const (2:ℕ)).ennreal_ofReal]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (hb z).trans ?_
  nlinarith [sq_nonneg (|x z| - |y z|),sq_abs (x z),sq_abs (y z)]

end RieszChaos.ProofsB
