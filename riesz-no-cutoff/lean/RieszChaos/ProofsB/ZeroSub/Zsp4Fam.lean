module

public import RieszChaos.ProofsB.ZeroSub.Zsp4Unif

/-! # zsp_4, uniform family bounds (B3)

Pointwise: the decay (exponent 16) and the score bound (exponent 1/16) give
`G (x,v) ≤ A c²` and `‖ψ‖² G ≤ K² A^(7/8) c`, with `c = (1+‖x‖)^(-4) (1+‖v‖)^(-4)`.
No Bochner integrals are used: the lintegral bounds follow from `lintegral_mono`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- The product weight `(1+‖x‖)^(-4) (1+‖v‖)^(-4)`. -/
noncomputable abbrev zsp4c (x v : Pos) : ℝ := (1 + ‖x‖) ^ (-(4 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ))

theorem zsp4c_pos (x v : Pos) : 0 < zsp4c x v := by
  unfold zsp4c; positivity

theorem zsp4c_le_one (x v : Pos) : zsp4c x v ≤ 1 := by
  have ha : (1 + ‖x‖) ^ (-(4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hb : (1 + ‖v‖) ^ (-(4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg v]) (by norm_num)
  have ha0 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := by positivity
  have hb0 : 0 ≤ (1 + ‖v‖) ^ (-(4 : ℝ)) := by positivity
  unfold zsp4c
  nlinarith [mul_le_mul ha hb hb0 zero_le_one]

theorem zsp4_ab_le (x v : Pos) :
    (1 + ‖x‖) * (1 + ‖v‖) ≤ (1 + ‖((x, v) : Phase)‖) ^ 2 := by
  have ha := norm_nonneg x
  have hb := norm_nonneg v
  have h1 : ‖x‖ ≤ max ‖x‖ ‖v‖ := le_max_left _ _
  have h2 : ‖v‖ ≤ max ‖x‖ ‖v‖ := le_max_right _ _
  have hm : ‖((x, v) : Phase)‖ = max ‖x‖ ‖v‖ := by rw [Prod.norm_def]
  rw [hm]
  nlinarith [mul_le_mul h1 h2 hb (le_trans ha h1)]

/-- The decay bound in the product form `G ≤ A c²`. -/
theorem zsp4_pt_F {G : Phase → ℝ} {A : ℝ} (hG0 : ∀ z, 0 ≤ G z)
    (hdec : ∀ z : Phase, (1 + ‖z‖) ^ (16 : ℕ) * G z ≤ A) (x v : Pos) :
    G (x, v) ≤ A * (zsp4c x v * zsp4c x v) := by
  have ha1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hb1 : (1 : ℝ) ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hab := zsp4_ab_le x v
  have hP0 : (0 : ℝ) < (1 + ‖x‖) * (1 + ‖v‖) := by positivity
  have h8 : ((1 + ‖x‖) * (1 + ‖v‖)) ^ 8 ≤ (1 + ‖((x, v) : Phase)‖) ^ 16 := by
    calc ((1 + ‖x‖) * (1 + ‖v‖)) ^ 8 ≤ ((1 + ‖((x, v) : Phase)‖) ^ 2) ^ 8 :=
          pow_le_pow_left₀ hP0.le hab 8
      _ = (1 + ‖((x, v) : Phase)‖) ^ 16 := by rw [← pow_mul]
  have key : G (x, v) * ((1 + ‖x‖) * (1 + ‖v‖)) ^ 8 ≤ A := by
    calc G (x, v) * ((1 + ‖x‖) * (1 + ‖v‖)) ^ 8
        ≤ G (x, v) * (1 + ‖((x, v) : Phase)‖) ^ 16 := mul_le_mul_of_nonneg_left h8 (hG0 _)
      _ = (1 + ‖((x, v) : Phase)‖) ^ 16 * G (x, v) := by ring
      _ ≤ A := hdec _
  have hc : zsp4c x v = (((1 + ‖x‖) * (1 + ‖v‖)) ^ 4)⁻¹ := by
    unfold zsp4c
    rw [← Real.mul_rpow (by linarith [norm_nonneg x]) (by linarith [norm_nonneg v]),
      Real.rpow_neg hP0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hc, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc G (x, v) * (((1 + ‖x‖) * (1 + ‖v‖)) ^ 4 * ((1 + ‖x‖) * (1 + ‖v‖)) ^ 4)
      = G (x, v) * ((1 + ‖x‖) * (1 + ‖v‖)) ^ 8 := by ring
    _ ≤ A := key

/-- The pointwise bound for the score weight: `‖ψ‖² G ≤ K² A^(7/8) c`. -/
theorem zsp4_rp78 {G M : ℝ} (hG : 0 ≤ G) (hGM : G ≤ M) :
    (G ^ (-(1 / 16 : ℝ))) ^ 2 * G ≤ M ^ (7 / 8 : ℝ) := by
  rcases hG.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact Real.rpow_nonneg (by linarith) _
  · have e1 : (G ^ (-(1 / 16 : ℝ))) ^ 2 = G ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG]
      norm_num
    have e2 : G ^ (7 / 8 : ℝ) = G ^ (-(1 / 8 : ℝ)) * G := by
      rw [show (7 / 8 : ℝ) = -(1 / 8) + 1 by norm_num, Real.rpow_add hpos, Real.rpow_one]
    rw [e1, ← e2]
    exact Real.rpow_le_rpow hpos.le hGM (by norm_num)

theorem zsp4_rp_final {A c : ℝ} (hA : 0 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (A * c ^ (2 : ℕ)) ^ (7 / 8 : ℝ) ≤ A ^ (7 / 8 : ℝ) * c := by
  rw [Real.mul_rpow hA (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
  have h := Real.rpow_le_rpow_of_exponent_ge hc0 hc1
    (show (1 : ℝ) ≤ ((2 : ℕ) : ℝ) * (7 / 8) by norm_num)
  rw [Real.rpow_one] at h
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hA _)

theorem zsp4_pt_psi {G : Phase → ℝ} {ψ : Phase → Pos} {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hG0 : ∀ z, 0 ≤ G z) (hdec : ∀ z : Phase, (1 + ‖z‖) ^ (16 : ℕ) * G z ≤ A)
    (hψ : ∀ z, ‖ψ z‖ ≤ K * G z ^ (-(1 / 16 : ℝ))) (x v : Pos) :
    ‖ψ (x, v)‖ ^ 2 * G (x, v) ≤ K ^ 2 * (A ^ (7 / 8 : ℝ) * zsp4c x v) := by
  have hGM := zsp4_pt_F hG0 hdec x v
  have hψsq : ‖ψ (x, v)‖ ^ 2 ≤ K ^ 2 * (G (x, v) ^ (-(1 / 16 : ℝ))) ^ 2 := by
    calc ‖ψ (x, v)‖ ^ 2 ≤ (K * G (x, v) ^ (-(1 / 16 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hψ (x, v)) 2
      _ = K ^ 2 * (G (x, v) ^ (-(1 / 16 : ℝ))) ^ 2 := by ring
  have hGM' : G (x, v) ≤ A * zsp4c x v ^ 2 := by rw [sq]; exact hGM
  have h78 := zsp4_rp78 (hG0 (x, v)) hGM'
  have hfin := zsp4_rp_final hA (zsp4c_pos x v) (zsp4c_le_one x v)
  calc ‖ψ (x, v)‖ ^ 2 * G (x, v) ≤ K ^ 2 * (G (x, v) ^ (-(1 / 16 : ℝ))) ^ 2 * G (x, v) :=
        mul_le_mul_of_nonneg_right hψsq (hG0 _)
    _ = K ^ 2 * ((G (x, v) ^ (-(1 / 16 : ℝ))) ^ 2 * G (x, v)) := by ring
    _ ≤ K ^ 2 * (A ^ (7 / 8 : ℝ) * zsp4c x v) :=
        mul_le_mul_of_nonneg_left (h78.trans hfin) (sq_nonneg _)

/-- Uniform lintegral bounds for one time slice of the family (B3). -/
theorem zsp4_fam_unif (T : ℝ) {F : ℕ → ℝ → Phase → ℝ}
    (hdec : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ (16 : ℕ) * F N t z ≤ A)
    (hnn : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ F N t z)
    (hsc : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore (F N) t z‖ ≤ K * F N t z ^ (-(1 / 16 : ℝ))) :
    ∃ Cρ CΨ : ℝ≥0∞, Cρ < ⊤ ∧ CΨ < ⊤ ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (F N t (x, v)) ∂(volume : Measure Pos) ≤
        Cρ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) ∧
      (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (‖velocityScore (F N) t (x, v)‖ ^ 2 * F N t (x, v))
        ∂(volume : Measure Pos) ≤ CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) := by
  obtain ⟨A, hA0, hA⟩ := hdec
  obtain ⟨K, hK0, hK⟩ := hsc
  refine ⟨ENNReal.ofReal A * zsp4Ib, ENNReal.ofReal (K ^ 2 * A ^ (7 / 8 : ℝ)) * zsp4Ib,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top zsp4Ib_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top zsp4Ib_lt_top, fun N hN t ht => ⟨fun x => ?_, fun x => ?_⟩⟩
  · -- density
    have hpt : ∀ v : Pos, ENNReal.ofReal (F N t (x, v)) ≤
        (ENNReal.ofReal A * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) := fun v => by
      rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (mul_nonneg hA0 (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      have h := zsp4_pt_F (hnn N hN t ht) (hA N hN t ht) x v
      have hc := zsp4c_le_one x v
      have hc0 := zsp4c_pos x v
      have h2 : A * (zsp4c x v * zsp4c x v) ≤ A * zsp4c x v :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc0.le hc) hA0
      unfold zsp4c at h2
      calc F N t (x, v) ≤ A * (zsp4c x v * zsp4c x v) := h
        _ ≤ A * zsp4c x v := h2
        _ = A * (1 + ‖x‖) ^ (-(4 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ)) := by unfold zsp4c; ring
    calc ∫⁻ v, ENNReal.ofReal (F N t (x, v)) ∂(volume : Measure Pos)
        ≤ ∫⁻ v, (ENNReal.ofReal A * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) *
            ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
          lintegral_mono hpt
      _ = (ENNReal.ofReal A * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) * zsp4Ib :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal A * zsp4Ib * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ))) := by ring
  · -- score
    have hpt : ∀ v : Pos, ENNReal.ofReal (‖velocityScore (F N) t (x, v)‖ ^ 2 * F N t (x, v)) ≤
        (ENNReal.ofReal (K ^ 2 * A ^ (7 / 8 : ℝ)) * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) := fun v => by
      rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg K) (Real.rpow_nonneg hA0 _)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg K) (Real.rpow_nonneg hA0 _))
          (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      have h := zsp4_pt_psi (ψ := velocityScore (F N) t) hA0 hK0 (hnn N hN t ht)
        (hA N hN t ht) (hK N hN t ht) x v
      unfold zsp4c at h
      calc _ ≤ K ^ 2 * (A ^ (7 / 8 : ℝ) * ((1 + ‖x‖) ^ (-(4 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ)))) :=
            h
        _ = K ^ 2 * A ^ (7 / 8 : ℝ) * (1 + ‖x‖) ^ (-(4 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ)) := by ring
    calc ∫⁻ v, ENNReal.ofReal (‖velocityScore (F N) t (x, v)‖ ^ 2 * F N t (x, v))
          ∂(volume : Measure Pos)
        ≤ ∫⁻ v, (ENNReal.ofReal (K ^ 2 * A ^ (7 / 8 : ℝ)) *
            ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) *
            ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
          lintegral_mono hpt
      _ = (ENNReal.ofReal (K ^ 2 * A ^ (7 / 8 : ℝ)) *
            ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) * zsp4Ib :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (K ^ 2 * A ^ (7 / 8 : ℝ)) * zsp4Ib *
            ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ))) := by ring

end RieszChaos.ProofsB
