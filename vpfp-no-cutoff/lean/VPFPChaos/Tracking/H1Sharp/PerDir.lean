module

public import VPFPChaos.Tracking.H1Sharp.Pt
public import VPFPChaos.Tracking.H1Sharp.Hess

/-!
# H1Sharp: the per-direction static estimate with the sharp weight error

One direction `P` of one label: `∫ Φ (σ D²G(P,P) - DJ(P))` with `Φ = (m+2) G^{m+1} w`
is bounded by the sharp bracket `σ (ℓ²/c - (m/c) Λ) + ℓ²/(2c)` (with `ℓ = ∂_P log w`,
`Λ = ∂²_P log w`, `c = m+2`) and the flux constant `c(m+1)/(2σ) + c/2`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set Function
open scoped NNReal ENNReal
open VPFPChaos.Hierarchy

namespace VPFPChaos.Tracking.H1Sharp

variable {k : ℕ}

/-- Integrability of the sharp direction bracket `G^{m+2} w (σ(ℓ²/c - (m/c)Λ) + ℓ²/(2c))`. -/
theorem trkH1s_tgt_int {G w : (Fin k → Phase) → ℝ} {σ : ℝ}
    (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z) {m : ℕ} (P : Fin k → Phase) :
    Integrable (fun z => G z ^ (m + 2) * w z * (σ * ((((w z)⁻¹ * fderiv ℝ w z P) ^ 2) / ((m + 2 : ℕ) : ℝ)
            - (m : ℝ) / ((m + 2 : ℕ) : ℝ)
              * fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P)
          + ((w z)⁻¹ * fderiv ℝ w z P) ^ 2 / (2 * ((m + 2 : ℕ) : ℝ)))) := by
  have hGc : Continuous G := hG.continuous
  have hwc : Continuous w := hw.continuous
  have hwi : Continuous (fun z => (w z)⁻¹) := hwc.inv₀ (fun z => (hw0 z).ne')
  have hDw : Continuous (fun z => fderiv ℝ w z P) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hD2w : Continuous (fun z => fderiv ℝ (fderiv ℝ w) z P P) :=
    continuous_fderiv_fderiv_apply hw P P
  have hℓ : Continuous (fun z => (w z)⁻¹ * fderiv ℝ w z P) := hwi.mul hDw
  have hΛeq : ∀ z, fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P
      = fderiv ℝ (fderiv ℝ w) z P P / w z - ((w z)⁻¹ * fderiv ℝ w z P) ^ 2 := by
    intro z
    have h := trkH1s_hess_log hw hw0 z P
    have hz : w z ≠ 0 := (hw0 z).ne'
    rw [h]
    field_simp
    ring
  have hΛc : Continuous (fun z => fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P) := by
    have e : (fun z => fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P)
        = fun z => fderiv ℝ (fderiv ℝ w) z P P / w z - ((w z)⁻¹ * fderiv ℝ w z P) ^ 2 :=
      funext hΛeq
    rw [e]
    exact (hD2w.div hwc fun z => (hw0 z).ne').sub (hℓ.pow 2)
  have hK : IsCompact (tsupport G) := hGs.isCompact
  have hv0 : ∀ j, 0 < j → ∀ z, z ∉ tsupport G → G z ^ j = 0 := fun j hj z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz]
    exact zero_pow (by omega)
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hK ?_)
  · exact ((hGc.pow (m + 2)).mul hwc).mul ((continuous_const.mul (((hℓ.pow 2).div_const _).sub
      ((continuous_const.div_const _).mul hΛc))).add ((hℓ.pow 2).div_const _))
  · intro z hz
    have h2 := hv0 (m + 2) (by omega) z hz
    simp only [h2, zero_mul]

/-- One-direction sharp estimate. -/
theorem trkH1s_perDir {G w J : (Fin k → Phase) → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G) (hG0 : ∀ z, 0 ≤ G z)
    (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z) (hJ : ContDiff ℝ 1 J)
    {m : ℕ} (hm : 0 < m) (P : Fin k → Phase) :
    ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z)
        * (σ * fderiv ℝ (fun y => fderiv ℝ G y P) z P - fderiv ℝ J z P)
      ≤ ∫ z, (G z ^ (m + 2) * w z * (σ * ((((w z)⁻¹ * fderiv ℝ w z P) ^ 2) / ((m + 2 : ℕ) : ℝ)
            - (m : ℝ) / ((m + 2 : ℕ) : ℝ)
              * fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P)
          + ((w z)⁻¹ * fderiv ℝ w z P) ^ 2 / (2 * ((m + 2 : ℕ) : ℝ)))
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
          * (G z ^ m * w z * J z ^ 2)) := by
  have hGc : Continuous G := hG.continuous
  have hwc : Continuous w := hw.continuous
  have hJc : Continuous J := hJ.continuous
  have hwi : Continuous (fun z => (w z)⁻¹) := hwc.inv₀ (fun z => (hw0 z).ne')
  have hDG : Continuous (fun z => fderiv ℝ G z P) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDw : Continuous (fun z => fderiv ℝ w z P) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDJ : Continuous (fun z => fderiv ℝ J z P) :=
    (hJ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hD2G : Continuous (fun z => fderiv ℝ (fun y => fderiv ℝ G y P) z P) :=
    ((contDiff_fderiv_apply_const hG P).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hD2w : Continuous (fun z => fderiv ℝ (fderiv ℝ w) z P P) :=
    continuous_fderiv_fderiv_apply hw P P
  have hℓ : Continuous (fun z => (w z)⁻¹ * fderiv ℝ w z P) := hwi.mul hDw
  have hΛeq : ∀ z, fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P
      = fderiv ℝ (fderiv ℝ w) z P P / w z - ((w z)⁻¹ * fderiv ℝ w z P) ^ 2 := by
    intro z
    have h := trkH1s_hess_log hw hw0 z P
    have hz : w z ≠ 0 := (hw0 z).ne'
    rw [h]
    field_simp
    ring
  have hΛc : Continuous (fun z => fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P) := by
    have e : (fun z => fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P)
        = fun z => fderiv ℝ (fderiv ℝ w) z P P / w z - ((w z)⁻¹ * fderiv ℝ w z P) ^ 2 :=
      funext hΛeq
    rw [e]
    exact (hD2w.div hwc fun z => (hw0 z).ne').sub (hℓ.pow 2)
  have hK : IsCompact (tsupport G) := hGs.isCompact
  have hv0 : ∀ j, 0 < j → ∀ z, z ∉ tsupport G → G z ^ j = 0 := fun j hj z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz]
    exact zero_pow (by omega)
  have hint : ∀ f : (Fin k → Phase) → ℝ, Continuous f → (∀ z, z ∉ tsupport G → f z = 0) →
      Integrable f := fun f hf hf0 =>
    Continuous.integrable_of_hasCompactSupport hf (HasCompactSupport.intro hK hf0)
  have v0 : ∀ z, z ∉ tsupport G → G z ^ m = 0 := fun z hz => hv0 m hm z hz
  have v1 : ∀ z, z ∉ tsupport G → G z ^ (m + 1) = 0 := fun z hz => hv0 (m + 1) (by omega) z hz
  have v2 : ∀ z, z ∉ tsupport G → G z ^ (m + 2) = 0 := fun z hz => hv0 (m + 2) (by omega) z hz
  -- integrability of the pieces
  have iΦD2 : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z
      * fderiv ℝ (fun y => fderiv ℝ G y P) z P) :=
    hint _ (((continuous_const.mul (hGc.pow (m + 1))).mul hwc).mul hD2G)
      (fun z hz => by simp only [v1 z hz, mul_zero, zero_mul])
  have iΦDJ : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ J z P) :=
    hint _ (((continuous_const.mul (hGc.pow (m + 1))).mul hwc).mul hDJ)
      (fun z hz => by simp only [v1 z hz, mul_zero, zero_mul])
  have iX : Integrable (fun z => G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P
      - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P ^ 2)) :=
    hint _ (((hGc.pow (m + 2)).mul hD2w).sub
        (continuous_const.mul (((hGc.pow m).mul hwc).mul (hDG.pow 2))))
      (fun z hz => by simp only [v2 z hz, v0 z hz, mul_zero, zero_mul, sub_zero, zero_add])
  have iY : Integrable (fun z => -(((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z)
      - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z)) :=
    hint _ (((((continuous_const.mul (hGc.pow (m + 1))).mul hDw).mul hJc).neg).sub
        (continuous_const.mul ((((hGc.pow m).mul hwc).mul hDG).mul hJc)))
      (fun z hz => by simp only [v0 z hz, v1 z hz, mul_zero, zero_mul, neg_zero, zero_sub, sub_zero, zero_add])
  have iTG : Integrable (fun z => G z ^ (m + 2) * w z * (σ * ((((w z)⁻¹ * fderiv ℝ w z P) ^ 2)
        / ((m + 2 : ℕ) : ℝ) - (m : ℝ) / ((m + 2 : ℕ) : ℝ)
          * fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P)
        + ((w z)⁻¹ * fderiv ℝ w z P) ^ 2 / (2 * ((m + 2 : ℕ) : ℝ)))
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
          * (G z ^ m * w z * J z ^ 2)) :=
    hint _ (((((hGc.pow (m + 2)).mul hwc).mul
        ((continuous_const.mul ((hℓ.pow 2).div_const _ |>.sub
          ((continuous_const.div_const _).mul hΛc))).add ((hℓ.pow 2).div_const _)))).add
        (continuous_const.mul (((hGc.pow m).mul hwc).mul (hJc.pow 2))))
      (fun z hz => by simp only [v2 z hz, v0 z hz, mul_zero, zero_mul, zero_add])
  have iA : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * fderiv ℝ G z P) :=
    hint _ (((continuous_const.mul (hGc.pow (m + 1))).mul hDw).mul hDG)
      (fun z hz => by simp only [v1 z hz, mul_zero, zero_mul])
  have iB : Integrable (fun z => G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P) :=
    hint _ ((hGc.pow (m + 2)).mul hD2w) (fun z hz => by simp only [v2 z hz, mul_zero, zero_mul])
  have iT : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * fderiv ℝ G z P
      + G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P) := iA.add iB
  -- the total derivative term integrates to zero
  have hT0 : ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * fderiv ℝ G z P
      + G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P) = 0 := by
    have hib := ibp_cs (f := fun z => G z ^ (m + 2)) (g := fun z => fderiv ℝ w z P)
      (contDiff_pow_one hG (m + 2)) (contDiff_fderiv_apply_const hw P)
      (hasCompactSupport_pow hGs (m + 2) (by omega)) P
    have e1 : ∀ x, fderiv ℝ (fun z => fderiv ℝ w z P) x P = fderiv ℝ (fderiv ℝ w) x P P :=
      fun x => fderiv_apply_const w hw x P P
    have e2 : ∀ x, fderiv ℝ (fun z => G z ^ (m + 2)) x P
        = ((m + 2 : ℕ) : ℝ) * G x ^ (m + 1) * fderiv ℝ G x P := by
      intro x
      rw [fderiv_pow_apply G x P (hG.differentiable (by norm_num) x) (m + 2)]
      simp only [show m + 2 - 1 = m + 1 from by omega]
    simp only [e1, e2] at hib
    have hc : ∫ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * fderiv ℝ G z P
        = ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ G z P) * fderiv ℝ w z P :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [integral_add iA iB, hib, hc]
    ring
  have hLHS : ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z)
        * (σ * fderiv ℝ (fun y => fderiv ℝ G y P) z P - fderiv ℝ J z P)
      = σ * (∫ z, (G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P
          - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P ^ 2)))
        - (∫ z, (-(((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z)
          - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z))) := by
    have e : (fun z => (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z)
          * (σ * fderiv ℝ (fun y => fderiv ℝ G y P) z P - fderiv ℝ J z P))
        = fun z => σ * (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ (fun y => fderiv ℝ G y P) z P)
          - ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ J z P := funext fun z => by ring
    rw [e, integral_sub (iΦD2.const_mul σ) iΦDJ, integral_const_mul, int_Phi_DDG hG hGs hw m P,
      int_Phi_DJ hG hGs hw hJ m P]
  rw [hLHS, ← integral_const_mul, ← integral_sub (iX.const_mul σ) iY]
  refine le_trans (integral_mono ((iX.const_mul σ).sub iY)
    (iTG.add (iT.const_mul (2 * σ * ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)))) fun z => ?_) ?_
  · simp only [Pi.add_apply]
    have hu : fderiv ℝ w z P = w z * ((w z)⁻¹ * fderiv ℝ w z P) := by
      rw [← mul_assoc, mul_inv_cancel₀ (hw0 z).ne', one_mul]
    have hc : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    have hb : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have key := trkH1s_pt (m : ℝ) (((m + 2 : ℕ) : ℝ)) (((m + 1 : ℕ) : ℝ)) σ (G z) (G z ^ m) (w z)
      ((w z)⁻¹ * fderiv ℝ w z P)
      (fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P) (fderiv ℝ G z P) (J z)
      (fderiv ℝ w z P) (fderiv ℝ (fderiv ℝ w) z P P) (G z ^ (m + 1)) (G z ^ (m + 2))
      (Nat.cast_nonneg m) hc hb hσ (hG0 z) (pow_nonneg (hG0 z) m) (hw0 z) hu
      (trkH1s_hess_log hw hw0 z P) (by ring) (by ring)
    linarith [key]
  · simp only [Pi.add_apply]
    rw [integral_add iTG (iT.const_mul (2 * σ * ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))), integral_const_mul, hT0]
    simp

end VPFPChaos.Tracking.H1Sharp
