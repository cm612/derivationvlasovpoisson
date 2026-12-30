module

public import RieszChaos.ProofsB.Cut.CutRepeatShellCount
public import RieszChaos.ProofsB.Cut.RepShellCap

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

/-- The model's entire force annulus is contained in the logarithmic
collection of descending dyadic shells. -/
theorem cut_repeat_shell_scale (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signRstar row N ≤ (N : ℝ) * signA row N := by
  have hx : -(row.Rstar : ℝ) ≤ 1 + -(row.a : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := zero_lt_one.trans_le h1
  unfold signRstar signA lengthScale
  calc
    _ ≤ (N : ℝ) ^ (1 + -(row.a : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 hx
    _ = _ := by rw [Real.rpow_add hpos, Real.rpow_one]

/-- The time-integrated full multiplier is dominated by the sum of its
nonnegative integrated shells. Overlap of shell boundaries is allowed. -/
theorem cut_repeat_shell_cover {N : ℕ} {a R h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (hRa : R ≤ (N : ℝ) * a) (Y F : ℝ → ℝ)
    (hnn : ∀ u, 0 ≤ F u)
    (hsupp : ∀ u ∈ Ioc 0 h, F u ≠ 0 → a ≤ Y u ∧ Y u ≤ 2 * R)
    (hF : IntervalIntegrable F volume 0 h) :
    let I := Finset.range (Nat.log 2 N + 2)
    let r := fun k : ℕ => R / (2 : ℝ) ^ k
    let Fk := fun k u => if r k ≤ Y u ∧ Y u ≤ 2 * r k then F u else 0
    (∀ k ∈ I, IntervalIntegrable (Fk k) volume 0 h) →
    0 ≤ (∫ u in (0 : ℝ)..h, F u) ∧
    (∫ u in (0 : ℝ)..h, F u) ≤ ∑ k ∈ I, ∫ u in (0 : ℝ)..h, Fk k u := by
  intro I r Fk hk
  refine ⟨intervalIntegral.integral_nonneg hh (fun u _ => hnn u), ?_⟩
  rw [← intervalIntegral.integral_finsetSum hk, intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_of_le hh]
  apply setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1 hF)
    (integrable_finsetSum I fun k hk' => (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1 (hk k hk'))
    measurableSet_Ioc
  intro u hu
  have hnonneg (k : ℕ) : 0 ≤ Fk k u := by
    dsimp only [Fk]
    split <;> simp [hnn u]
  by_cases hzero : F u = 0
  · rw [hzero]
    exact Finset.sum_nonneg fun k _ => hnonneg k
  obtain ⟨lo, hi⟩ := hsupp u hu hzero
  obtain ⟨k, hkI, hk₁, hk₂⟩ := cut_repeat_dyadic_cover ha lo hi hRa
  calc
    F u = Fk k u := (ite_eq_left ⟨hk₁, hk₂⟩).symm
    _ ≤ _ := Finset.single_le_sum (fun k _ => hnonneg k) hkI

end RieszChaos.ProofsB
