module

public import RieszChaos.ProofsB.VarSup.OverlapData

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

private theorem varSup_overlap_phase_continuous {g : Phase → Pos} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ z w, ‖g z - g w‖ ≤ L * phaseDist z w) : Continuous g := by
  have hdist (z w : Phase) : phaseDist z w ≤ 2 * ‖z - w‖ := by
    let u := z - w
    change Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) ≤ 2 * ‖u‖
    rw [← Real.sqrt_sq (show 0 ≤ 2 * ‖u‖ by positivity)]
    apply Real.sqrt_le_sqrt
    have h₁ : ‖u.1‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h₂ : ‖u.2‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg u.1) h₁ 2,
      pow_le_pow_left₀ (norm_nonneg u.2) h₂ 2]
  have hLip : LipschitzWith ⟨2 * L, by positivity⟩ g := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun z w => ?_
    calc
      _ ≤ L * phaseDist z w := hg z w
      _ ≤ L * (2 * ‖z - w‖) := mul_le_mul_of_nonneg_left (hdist z w) hL
      _ = _ := by
        change L * (2 * ‖z - w‖) = (2 * L) * ‖z - w‖
        ring
  exact hLip.continuous

/-- The normalized one-particle term is measurable and uniformly bounded
over times and configurations, independently of the particle count. -/
theorem varSup_overlap_self {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ r ∈ Icc (0 : ℝ) T,
      Measurable (varSupSelfField (N := N) f r) ∧ ∀ Z : Config N, |varSupSelfField f r Z| ≤ C := by
  obtain ⟨Bψ, hBψ, hbψ⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨BE, hBE, hbE⟩ := hf.field_boundedLipschitz.bounded
  obtain ⟨Lψ, hLψ, hlψ⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨LE, hLE, hlE⟩ := hf.field_boundedLipschitz.lipschitz
  refine ⟨Bψ * BE, mul_nonneg hBψ hBE, fun N hN r hr => ?_⟩
  have hr' : r ∈ profileTimeInterval T := ⟨hr.1, by linarith [hr.2]⟩
  let a (z : Phase) := inner ℝ (velocityScore f r z) (rieszField 2 f r (position z))
  have hψ : Continuous (velocityScore f r) :=
    varSup_overlap_phase_continuous hLψ (hlψ r hr')
  have hE : Continuous (fun z : Phase => rieszField 2 f r (position z)) :=
    varSup_overlap_phase_continuous hLE (hlE r hr')
  have ha : Continuous a := hψ.inner hE
  have hab (z : Phase) : |a z| ≤ Bψ * BE :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hbψ r hr' z) (hbE r hr' z) (norm_nonneg _) hBψ)
  constructor
  · unfold varSupSelfField
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ha.measurable.comp (measurable_pi_apply i))
  · intro Z
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc
      |varSupSelfField f r Z| = (N : ℝ)⁻¹ * |∑ i : Fin N, a (Z i)| := by
        unfold varSupSelfField
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |a (Z i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (Bψ * BE) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hab (Z i)) (by positivity)
      _ = Bψ * BE := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hN', one_mul]

end RieszChaos.ProofsB
