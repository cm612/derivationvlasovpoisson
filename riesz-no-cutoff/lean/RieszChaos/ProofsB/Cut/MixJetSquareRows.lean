module

public import RieszChaos.ProofsB.Cut.MixJetSquareCore
public import RieszChaos.ProofsB.M3.RowSquare

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Topology RieszChaos
open scoped ENNReal

set_option maxHeartbeats 500000 in
theorem cut_mix_grad_square (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t)) :
    ∃ H : ℝ, 0 < H ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ K, 0 ≤ K → ∀ d : ℝ, 0 ≤ d → d ≤ 2 - D.α →
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H → s ∈ Icc (0 : ℝ) D.T → ∀ x : Phase,
        (∫⁻ y, ENNReal.ofReal ((∫ u in (0:ℝ)..h, varSupGradBound D.α K r D.flow.Φ s x y u) ^ 2)
            ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal ((C*K) ^ 2 * h ^ 3 * r ^ (2 * (-1 + d))) := by
  have ha0 : 0 < D.α := zero_lt_one.trans D.hα.one_lt
  obtain ⟨Cv, hCv, u₀, hu₀, hu₁, hvis⟩ := cut_mix_two_radius D hm hpush
  obtain ⟨C1, hC1, hrad⟩ := cut_mix_one_radius D hm hpush
  let C : ℝ := 20 * ((2 : ℝ) ^ D.α + 1) * (1 + (C1 + Cv))
  refine ⟨u₀, hu₀, C, by dsimp [C]; positivity, ?_⟩
  intro N hN K hK d hd had r h s hr hrh hhu hs x
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hh1 := hhu.trans hu₁
  let K' : ℝ := K * (2 * h / r)
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hexp₁ : r ^ (-1 - D.α) = r⁻¹ * r ^ (-D.α) := by
    rw [show -1 - D.α = -(1 : ℝ) + -D.α by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_one]
  have hexp₂ : r ^ (2 - D.α) = r⁻¹ * r ^ (3 - D.α) := by
    rw [show 2 - D.α = -(1 : ℝ) + (3 - D.α) by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le, Real.rpow_one]
  have ha2 : 1 ≤ (2 : ℝ) ^ D.α := Real.one_le_rpow (by norm_num) ha0.le
  have hF : ∀ u ∈ Ioc (0 : ℝ) h, ∀ x w : Phase,
      |varSupGradBound D.α K r D.flow.Φ s x w u| ≤
        K' * (2 : ℝ) ^ D.α * r ^ (-D.α) *
          (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K' * r ^ (3 - D.α) := by
    intro u hu z w
    rw [abs_of_nonneg (varSup_grad_nonneg hK hr D.flow.Φ s z w hu.1.le),
      varSupGradBound, ← shgVis_eq D.hT hs hh1 (Ioc_subset_Icc_self hu) z, hexp₁, hexp₂]
    let I := (shgVis D.T D.flow.Φ s r z u).indicator (fun _ => (1 : ℝ)) w
    change K * (r + u) * (r⁻¹ * r ^ (-D.α) * I + r⁻¹ * r ^ (3 - D.α)) ≤
      K' * (2 : ℝ) ^ D.α * r ^ (-D.α) * I + K' * r ^ (3 - D.α)
    have hI : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
    calc
      _ ≤ K * (2 * h) * (r⁻¹ * r ^ (-D.α) * I + r⁻¹ * r ^ (3 - D.α)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hK) (by positivity)
      _ = K' * r ^ (-D.α) * I + K' * r ^ (3 - D.α) := by
        dsimp [K']
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := by
        have hlead : K' ≤ K' * (2 : ℝ) ^ D.α := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ha2 hK'
        exact add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlead (Real.rpow_nonneg hr.le _)) hI) le_rfl
  have hcore := cut_mix_square_core D hN hpush hK' hC1 hCv (hrad N hN) (hvis N hN) hu₁ hd had
    hs hr (hrh.trans hh1) hh0 hh1 hhu
    (fun u z w => varSupGradBound D.α K r D.flow.Φ s z w u) hF x
  have hscale : 10 * (K' * (2 : ℝ) ^ D.α + K') * (1 + (C1 + Cv)) = (C*K) * (h / r) := by
    dsimp [K', C]
    simp only [div_eq_mul_inv]
    ring
  have hpow : r ^ (2 * (-1 + d)) = (r⁻¹)^2 * r ^ (2 * d) := by
    rw [show 2 * (-1 + d) = -((2 : ℕ) : ℝ) + 2*d by push_cast; ring,
      Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
  rw [hscale] at hcore
  convert hcore using 2
  rw [hpow, div_eq_mul_inv]
  ring

end RieszChaos.ProofsB
