module

public import ChaosF.Section7.Proofs.SignedTwoBall
public import ChaosF.Section7.Proofs.ArrRepeatInterval

/-! # Integrating the probability of two visits by the same mark -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S7
open scoped ENNReal

theorem arr_repeat_kernel {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s α a b θ : ℝ} (hs : s ∈ paddedWindow T pad)
    (hα : α ≤ a) (hab : a ≤ b) (hb : b ≤ θ) (hw : Icc α θ ⊆ paddedWindow T pad)
    (hsmall : Cf * (θ-α)^2 ≤ 1/4) (x y : Phase) (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    (∫⁻ t in Icc a b, ∫⁻ u in Icc α θ, RepulsiveChaos.markLaw f s
      {z | ‖(φ t s z).1-(φ t s x).1‖ ≤ r ∧ ‖(φ u s z).1-(φ u s y).1‖ ≤ R}) ≤
      ENNReal.ofReal ((b-a)*8*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)*
        (min r R)^3*max r R) := by
  let μ := RepulsiveChaos.markLaw f s
  let A (t u : ℝ) : Set Phase :=
    {z | ‖(φ t s z).1-(φ t s x).1‖ ≤ r ∧ ‖(φ u s z).1-(φ u s y).1‖ ≤ R}
  let C := coarseMassK Cf cf + 4096*Cf*RepulsiveChaos.spatialBallConstant^2
  let M := max r R
  let m := min r R
  let K := 8*C*m^3*M^3
  have hC : 0 ≤ C := by
    unfold C
    exact add_nonneg (coarseMassK_nonneg Cf cf hf.C_pos.le)
      (mul_nonneg (mul_nonneg (by norm_num) hf.C_pos.le) (sq_nonneg _))
  have hm : 0 < m := lt_min hr hR
  have hM : 0 < M := hr.trans_le (le_max_left _ _)
  have hK : 0 ≤ K := by unfold K; positivity
  have hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw f s := by simp [μ]
  have hsub : Icc a b ⊆ Icc α θ := Icc_subset_Icc hα hb
  have hsml (t u : ℝ) (ht : t ∈ Icc α θ) (hu : u ∈ Icc α θ) (htu : t ≤ u) :
      Cf * (u - t)^2 ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr htu) ?_ 2) hf.C_pos.le).trans hsmall
    linarith only [ht.1, hu.2]
  have hpoint (t : ℝ) (ht : t ∈ Icc α θ) (u : ℝ) (hu : u ∈ Icc α θ) :
      μ (A t u) ≤ ENNReal.ofReal (K * (M + |u-t|)^(-3:ℝ)) := by
    rcases le_total t u with htu | hut
    · have hh := signed_two_ball_kernel hf hφ hs (hw ht) (hw hu) htu
        (hsml t u ht hu htu) μ 1 zero_le_one hμ (φ t s x).1 (φ u s y).1 r R hr hR
      simpa only [abs_of_nonneg (sub_nonneg.mpr htu), K, C, M, m, mul_one] using hh
    · have hh := signed_two_ball_kernel hf hφ hs (hw hu) (hw ht) hut
        (hsml u t hu ht hut) μ 1 zero_le_one hμ (φ u s y).1 (φ t s x).1 R r hR hr
      have hswap : A t u = {z | ‖(φ u s z).1-(φ u s y).1‖ ≤ R ∧
          ‖(φ t s z).1-(φ t s x).1‖ ≤ r} := by
        ext z
        exact and_comm
      rw [hswap, abs_of_nonpos (sub_nonpos.mpr hut), neg_sub]
      simpa only [K, C, M, m, mul_one, min_comm R r, max_comm R r] using hh
  have hint (t : ℝ) (ht : t ∈ Icc a b) :
      (∫⁻ u in Icc α θ, μ (A t u)) ≤ ENNReal.ofReal (K / M^2) :=
    arr_repeat_interval M K α θ t hM hK (hsub ht) (fun u => μ (A t u)) (hpoint t (hsub ht))
  change (∫⁻ t in Icc a b, ∫⁻ u in Icc α θ, μ (A t u)) ≤ _
  calc
    _ ≤ ∫⁻ _t in Icc a b, ENNReal.ofReal (K / M^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hint t ht
    _ = ENNReal.ofReal (K / M^2) * ENNReal.ofReal (b-a) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (div_nonneg hK (sq_nonneg M))]
      congr 1
      change K / M^2 * (b-a) = (b-a)*8*C*m^3*M
      unfold K
      field_simp [hM.ne']

end ChaosF.Proofs
