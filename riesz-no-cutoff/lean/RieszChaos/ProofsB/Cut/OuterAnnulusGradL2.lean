module

public import RieszChaos.ProofsB.Cut.OuterAnnulusGradIntegral
public import RieszChaos.ProofsB.ShgL2Core

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal Interval

/-- The same two-visit second moment controls the first-mark gradient
of the full annulus primitive. -/
theorem cut_outer_annulus_grad_l2 {α T d : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hα₂ : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) (hd : 0 < d) (had : d ≤ 2 - α) :
    ∃ H : ℝ, 0 < H ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H →
        s ∈ Icc (0 : ℝ) T → ∀ x : Phase,
        (∫⁻ y, ENNReal.ofReal (cut_outer_annulus_grad T h α χ a r f Φ s x y ^ 2)
          ∂vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h ^ 3 * r ^ (2 * (-1 + d))) := by
  have ha0 : 0 < α := zero_lt_one.trans hα.one_lt
  obtain ⟨H₀,hH₀,K,hK,hgrad⟩ := cut_outer_annulus_grad_integral hf hα hα₂ hχ hΦ
  obtain ⟨Cv, hCv, u₀, hu₀, hu₁, hvis⟩ := shl_visit_bound2 hf hΦ
  obtain ⟨C1, hC1, hrad⟩ := shl_one_radius_bound hf hΦ
  let C : ℝ := 20 * (K * (2 : ℝ) ^ α + K) * (1 + (C1 + Cv))
  refine ⟨min H₀ u₀, lt_min hH₀ hu₀, C, by dsimp [C]; positivity, ?_⟩
  intro a r h s ha har hra hrh hh hs x
  have hr : 0 < r := ha.trans_le har
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hhu := hh.trans (min_le_right H₀ u₀)
  have hh1 := hhu.trans hu₁
  let K' : ℝ := K * (2 * h / r)
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hexp₁ : r ^ (-1 - α) = r⁻¹ * r ^ (-α) := by
    rw [show -1 - α = -(1 : ℝ) + -α by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_one]
  have hexp₂ : r ^ (2 - α) = r⁻¹ * r ^ (3 - α) := by
    rw [show 2 - α = -(1 : ℝ) + (3 - α) by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_one]
  have ha2 : 1 ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) ha0.le
  have hF : ∀ u ∈ Ioc (0 : ℝ) h, ∀ x w : Phase,
      |varSupGradBound α K r Φ s x w u| ≤
        K' * (2 : ℝ) ^ α * r ^ (-α) *
          (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K' * r ^ (3 - α) := by
    intro u hu z w
    rw [abs_of_nonneg (varSup_grad_nonneg hK hr Φ s z w hu.1.le),
      varSupGradBound, ← shgVis_eq hf.hT hs hh1 (Ioc_subset_Icc_self hu) z, hexp₁, hexp₂]
    let I := (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ)) w
    change K * (r + u) * (r⁻¹ * r ^ (-α) * I + r⁻¹ * r ^ (3 - α)) ≤
      K' * (2 : ℝ) ^ α * r ^ (-α) * I + K' * r ^ (3 - α)
    have hI : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
    calc
      _ ≤ K * (2 * h) * (r⁻¹ * r ^ (-α) * I + r⁻¹ * r ^ (3 - α)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hK) (by positivity)
      _ = K' * r ^ (-α) * I + K' * r ^ (3 - α) := by
        dsimp [K']
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := by
        have hlead : K' ≤ K' * (2 : ℝ) ^ α := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ha2 hK'
        exact add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlead (Real.rpow_nonneg hr.le _)) hI) le_rfl
  have hcore := shg_L2_core ha0 hf.hT hf hΦ hK' hC1 hCv hrad hvis hu₁ hd.le had
    hs hr (hrh.trans hh1) hh0 hh1 hhu
    (fun u z w => varSupGradBound α K r Φ s z w u) hF x
  have hscale : 10 * (K' * (2 : ℝ) ^ α + K') * (1 + (C1 + Cv)) = C * (h / r) := by
    dsimp [K', C]
    simp only [div_eq_mul_inv]
    ring
  have hpow : r ^ (2 * (-1 + d)) = (r⁻¹)^2 * r ^ (2 * d) := by
    rw [show 2 * (-1 + d) = -((2 : ℕ) : ℝ) + 2*d by push_cast; ring,
      Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, varSupGradBound α K r Φ s x y u) ^ 2)
        ∂vlasovMeasure f s := by
      apply lintegral_mono
      intro y
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (hgrad a r h s ha har hra hrh (hh.trans (min_le_left H₀ u₀)) hs x y) 2)
    _ ≤ _ := by
      rw [hscale] at hcore
      convert hcore using 2
      rw [hpow, div_eq_mul_inv]
      ring

end RieszChaos.ProofsB
