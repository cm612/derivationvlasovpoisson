module

public import RieszChaos.ProofsB.VarSup.ProcessGrad
public import RieszChaos.ProofsB.ShgL2Core

/-! # Uniform square bound for the M3 spatial envelope (TeX 860–878) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open RieszChaos

/-- The spatial derivative lacks the factor r+u in the velocity bound. -/
noncomputable def mthree_spatial_bound (α C r : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) (u : ℝ) : ℝ :=
  C * (r ^ (-1-α) *
    ({z : Phase | ‖position (Φ (s+u) s x) - position (Φ (s+u) s z)‖ ≤ 2*r} :
      Set Phase).indicator (fun _ => (1:ℝ)) y + r ^ (2-α))

theorem mthree_spatial_l2 {α T K : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (_hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) (hK : 0 ≤ K) :
    ∃ H : ℝ, 0 < H ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 0 ≤ d → d ≤ 2 - α →
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H → s ∈ Icc (0 : ℝ) T → ∀ x : Phase,
        (∫⁻ y, ENNReal.ofReal ((∫ u in (0:ℝ)..h, mthree_spatial_bound α K r Φ s x y u) ^ 2)
            ∂vlasovMeasure f s) ≤ ENNReal.ofReal (C ^ 2 * h * r ^ (2 * (-1 + d))) := by
  have ha0 : 0 < α := zero_lt_one.trans hα.one_lt
  obtain ⟨Cv, hCv, u₀, hu₀, hu₁, hvis⟩ := shl_visit_bound2 hf hΦ
  obtain ⟨C1, hC1, hrad⟩ := shl_one_radius_bound hf hΦ
  let C : ℝ := 10 * (K * (2 : ℝ) ^ α + K) * (1 + (C1 + Cv))
  refine ⟨u₀, hu₀, C, by dsimp [C]; positivity, ?_⟩
  intro d hd had r h s hr hrh hhu hs x
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hh1 := hhu.trans hu₁
  let K' : ℝ := K * r⁻¹
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hexp₁ : r ^ (-1 - α) = r⁻¹ * r ^ (-α) := by
    rw [show -1 - α = -(1 : ℝ) + -α by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_one]
  have hexp₂ : r ^ (2 - α) = r⁻¹ * r ^ (3 - α) := by
    rw [show 2 - α = -(1 : ℝ) + (3 - α) by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_one]
  have ha2 : 1 ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) ha0.le
  have hF : ∀ u ∈ Ioc (0 : ℝ) h, ∀ x w : Phase,
      |mthree_spatial_bound α K r Φ s x w u| ≤
        K' * (2 : ℝ) ^ α * r ^ (-α) *
          (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K' * r ^ (3 - α) := by
    intro u hu z w
    rw [mthree_spatial_bound, ← shgVis_eq hf.hT hs hh1 (Ioc_subset_Icc_self hu) z, hexp₁, hexp₂]
    let I := (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ)) w
    change |K * (r⁻¹ * r ^ (-α) * I + r⁻¹ * r ^ (3 - α))| ≤
      K' * (2 : ℝ) ^ α * r ^ (-α) * I + K' * r ^ (3 - α)
    have hI : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = K' * r ^ (-α) * I + K' * r ^ (3 - α) := by dsimp [K']; ring
      _ ≤ _ := by
        have hlead : K' ≤ K' * (2 : ℝ) ^ α := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ha2 hK'
        exact add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlead (Real.rpow_nonneg hr.le _)) hI) le_rfl
  have hcore := shg_L2_core ha0 hf.hT hf hΦ hK' hC1 hCv hrad hvis hu₁ hd had
    hs hr (hrh.trans hh1) hh0 hh1 hhu
    (fun u z w => mthree_spatial_bound α K r Φ s z w u) hF x
  have hscale : 10 * (K' * (2 : ℝ) ^ α + K') * (1 + (C1 + Cv)) = C * r⁻¹ := by
    dsimp [K', C]
    ring
  have hpow : r ^ (2 * (-1 + d)) = (r⁻¹)^2 * r ^ (2 * d) := by
    rw [show 2 * (-1 + d) = -((2 : ℕ) : ℝ) + 2*d by push_cast; ring,
      Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
  rw [hscale] at hcore
  convert hcore using 2
  rw [hpow]
  ring

end RieszChaos.ProofsB
