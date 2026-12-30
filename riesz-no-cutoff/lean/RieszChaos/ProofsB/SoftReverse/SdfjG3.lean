module

public import RieszChaos.ProofsB.SoftReverse.SdfjFin

/-! # GOAL 3: `sdfj_J2`, the second moment of `F_t` (prefix `sdfj_`)

`|F_t| ≤ c0 (A_t + t)` gives `F_t² ≤ 2 c0² (A_t² + t²)`, and `∫ A_t² ≤ K t (1 + log(1/d))` by `sdfj_cross`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

theorem sdfj_J2 (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∫ p, (sdfj_F (sdyW χ d g Φ) t p) ^ 2 ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
        ≤ C' * t * (1 + Real.log (1 / d)) := by
  obtain ⟨c0, hc0, hF⟩ := sdfj_F_bound C
  obtain ⟨Kc, hKc, hcr⟩ := sdfj_cross C
  refine ⟨2 * c0 ^ 2 * (Kc + 1), by positivity, ?_⟩
  intro d T χ g Φ hD t ht htT
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hT1 : T ≤ 1 := sdt_T_le_one hD
  have ht1 : t ≤ 1 := htT.trans hT1
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg (one_le_one_div hd hd1)
  have hAt := sdfj_A_bdd hD.frame hd ht htT
  have hFm := sdfj_meas_F (sdyW χ d g Φ) (sdk_W_jointCont hD) ht htT
  have hFb : sdfj_Bdd (sdfj_F (sdyW χ d g Φ) t) :=
    sdfj_Bdd_of_le hFm (g := fun p => c0 * sdfj_Q d Φ t p)
      (fun p => le_trans (hF d T χ g Φ hD t ht htT p) (le_abs_self (c0 * sdfj_Q d Φ t p)))
      (sdfj_Bdd_smul c0 (sdfj_Bdd_add hAt (sdfj_Bdd_const t)))
  have hsq : ∀ p, sdfj_F (sdyW χ d g Φ) t p ^ 2
      ≤ 2 * c0 ^ 2 * (sdfj_A d Φ t p * sdfj_A d Φ t p + t ^ 2) := by
    intro p
    have h := hF d T χ g Φ hD t ht htT p
    have h0 : 0 ≤ |sdfj_F (sdyW χ d g Φ) t p| := abs_nonneg _
    have h2 : |sdfj_F (sdyW χ d g Φ) t p| ^ 2 ≤ (c0 * (sdfj_A d Φ t p + t)) ^ 2 :=
      pow_le_pow_left₀ h0 h 2
    rw [sq_abs] at h2
    have h3 : (sdfj_A d Φ t p + t) ^ 2 ≤ 2 * (sdfj_A d Φ t p * sdfj_A d Φ t p + t ^ 2) := by
      nlinarith [sq_nonneg (sdfj_A d Φ t p - t)]
    have h4 : (c0 * (sdfj_A d Φ t p + t)) ^ 2 ≤ 2 * c0 ^ 2 * (sdfj_A d Φ t p * sdfj_A d Φ t p + t ^ 2) := by
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg c0)
      calc (c0 * (sdfj_A d Φ t p + t)) ^ 2 = c0 ^ 2 * (sdfj_A d Φ t p + t) ^ 2 := by ring
        _ ≤ c0 ^ 2 * (2 * (sdfj_A d Φ t p * sdfj_A d Φ t p + t ^ 2)) := this
        _ = 2 * c0 ^ 2 * (sdfj_A d Φ t p * sdfj_A d Φ t p + t ^ 2) := by ring
    exact h2.trans h4
  have hint : Integrable (fun p => sdfj_F (sdyW χ d g Φ) t p ^ 2)
      ((vlasovMeasure g 0).prod (vlasovMeasure g 0)) := by
    simpa only [sq] using sdfj_integrable (sdfj_Bdd_mul hFb hFb)
  have hAA : sdfj_Bdd (fun p => sdfj_A d Φ t p * sdfj_A d Φ t p) := sdfj_Bdd_mul hAt hAt
  have hrhs := sdfj_Bdd_smul (2 * c0 ^ 2) (sdfj_Bdd_add hAA (sdfj_Bdd_const (t ^ 2)))
  have hmono := integral_mono hint (sdfj_integrable hrhs) (fun p => hsq p)
  have hsplit : ∫ p, 2 * c0 ^ 2 * (sdfj_A d Φ t p * sdfj_A d Φ t p + t ^ 2)
      ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
      = 2 * c0 ^ 2 * (∫ p, sdfj_A d Φ t p * sdfj_A d Φ t p
          ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) + t ^ 2) := by
    rw [integral_const_mul, sdfj_int_add hAA (sdfj_Bdd_const (t ^ 2))]
    simp
  have hx := (hcr d T χ g Φ hD t t ht le_rfl htT).1
  have hfin : ∫ p, sdfj_A d Φ t p * sdfj_A d Φ t p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
      + t ^ 2 ≤ (Kc + 1) * t * (1 + Real.log (1 / d)) := by
    have h1 : t ^ 2 ≤ t := by nlinarith
    have h2 : t ≤ t * (1 + Real.log (1 / d)) := by nlinarith
    nlinarith
  calc ∫ p, sdfj_F (sdyW χ d g Φ) t p ^ 2 ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
      ≤ ∫ p, 2 * c0 ^ 2 * (sdfj_A d Φ t p * sdfj_A d Φ t p + t ^ 2)
          ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) := hmono
    _ = 2 * c0 ^ 2 * (∫ p, sdfj_A d Φ t p * sdfj_A d Φ t p
          ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) + t ^ 2) := hsplit
    _ ≤ 2 * c0 ^ 2 * ((Kc + 1) * t * (1 + Real.log (1 / d))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 2 * c0 ^ 2 * (Kc + 1) * t * (1 + Real.log (1 / d)) := by ring

end RieszChaos.ProofsB
