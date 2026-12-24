module

public import ChaosF.Section2.VirialDefs
public import RepulsiveChaos.Step.Virial.Proofs

/-! # Part F, Section 2: the transport bound with a general force constant `Cb` (node F-V1)

Port of `RepulsiveChaos.virialPair_lower` and `RepulsiveChaos.virial_array_rate` (Part D) to the force bound
`F_ij <= Cb s^2 eps/(eps+r_ij)^2`.  The constant of the lower bound is `vr_c Cb = 1/(16(1+Cb))`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open RepulsiveChaos

/-- The constant of the transport bound. -/
noncomputable def vr_c (Cb : ℝ) : ℝ := 1 / (16 * (1 + Cb))

lemma vr_c_pos {Cb : ℝ} (hCb : 0 < Cb) : 0 < vr_c Cb := by
  unfold vr_c; positivity

lemma vr_c_le {Cb : ℝ} (hCb : 0 < Cb) : vr_c Cb ≤ 1 / 16 ∧ 4 * Cb * vr_c Cb ≤ 1 := by
  unfold vr_c
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [mul_one_div, div_le_one (by positivity)]; nlinarith

lemma vr_pair_lower (Cb η ε U s F : ℝ) (X W : Pos)
    (hCb : 0 < Cb) (hη : 0 < η) (hε : 0 < ε) (hs : 0 < s) (hU : s ≤ U)
    (hF : 0 ≤ F) (hR : η ≤ ‖X‖)
    (hcap : F ≤ Cb*s^2*ε/(ε+‖X‖)^2) :
    vr_c Cb*F*(1+‖W‖/s) ≤
      ∑ j : Fin 3, (virialPhiD η ε (X j)*W j*virialPsi U (W j) +
        ((F/‖X‖)*(X j))*(virialPhi η ε (X j)*virialPsiD U (W j))) := by
  have hU0 := hs.trans_le hU
  have hR0 := hη.trans_le hR
  have hW0 : 0 ≤ ‖W‖ := norm_nonneg _
  have hvc := vr_c_le hCb
  have hvc0 := vr_c_pos hCb
  let A := fun j : Fin 3 => virialPhiD η ε (X j)*W j*virialPsi U (W j)
  let B := fun j : Fin 3 => ((F/‖X‖)*(X j))*(virialPhi η ε (X j)*virialPsiD U (W j))
  have hnormX : (∑ j : Fin 3, (X j)^2) = ‖X‖^2 := (EuclideanSpace.real_norm_sq_eq X).symm
  have hnormW : (∑ j : Fin 3, (W j)^2) = ‖W‖^2 := (EuclideanSpace.real_norm_sq_eq W).symm
  have hXD : ∀ j, ε/(ε+‖X‖)^2 ≤ virialPhiD η ε (X j) := by
    intro j; dsimp [virialPhiD,virialSatDeriv]
    have h := div_le_div_of_nonneg_left hε.le
      (show 0 < (ε+|X j|)^2 by positivity)
      (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (coord_abs_le_norm X j) ε) 2)
    linarith [show 0 ≤ η/(η+|X j|)^2 by positivity]
  have htransport : ∀ j, (ε/(ε+‖X‖)^2)*(U/(U+‖W‖))*(W j)^2 ≤ A j := by
    intro j
    have h := div_le_div_of_nonneg_left hU0.le
      (show 0 < U+|W j| by positivity) (add_le_add_right (coord_abs_le_norm W j) U)
    have hh := mul_le_mul (hXD j) h (by positivity)
      (show 0 ≤ virialPhiD η ε (X j) by
        dsimp [virialPhiD,virialSatDeriv]; positivity)
    have hh2 := mul_le_mul_of_nonneg_right hh (sq_nonneg (W j))
    convert hh2 using 1
    dsimp [A,virialPsi,virialSat]
    ring
  have hA : (ε/(ε+‖X‖)^2)*(U/(U+‖W‖))*‖W‖^2 ≤ ∑ j, A j := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3)))=>htransport j)
    rw [← Finset.mul_sum,hnormW] at h
    exact h
  have hPhiX : ∀ j, (X j)^2/(2*‖X‖) ≤ X j*virialPhi η ε (X j) := by
    intro j; dsimp [virialPhi,virialSat]
    have h1 := div_le_div_of_nonneg_left (sq_nonneg (X j)) (show 0 < η+|X j| by positivity)
      (show η+|X j| ≤ 2*‖X‖ by linarith [coord_abs_le_norm X j])
    have h2 : 0 ≤ (X j)^2/(ε+|X j|) := by positivity
    calc (X j)^2/(2*‖X‖) ≤ (X j)^2/(η+|X j|) := h1
      _ ≤ (X j)^2/(η+|X j|)+(X j)^2/(ε+|X j|) := le_add_of_nonneg_right h2
      _ = _ := by ring
  have hB0 : ∀ j, 0 ≤ B j := by
    intro j
    have h1 : 0 ≤ X j*virialPhi η ε (X j) :=
      (show 0 ≤ (X j)^2/(2*‖X‖) by positivity).trans (hPhiX j)
    dsimp [B]
    rw [show F/‖X‖*X j*(virialPhi η ε (X j)*virialPsiD U (W j)) =
      (F/‖X‖)*(X j*virialPhi η ε (X j))*virialPsiD U (W j) by ring]
    exact mul_nonneg (mul_nonneg (div_nonneg hF hR0.le) h1) (virialPsiD_bounds hU0 _).1
  change _ ≤ ∑ j, (A j+B j)
  rw [Finset.sum_add_distrib]
  by_cases hslow : ‖W‖ ≤ s
  · have hB : F/8 ≤ ∑ j, B j := by
      have hPt : ∀ j, (F/(8*‖X‖^2))*(X j)^2 ≤ B j := by
        intro j
        have hp := virialPsiD_slow hU0 (W j) ((coord_abs_le_norm W j).trans (hslow.trans hU))
        have hx := hPhiX j
        have hh := mul_le_mul hx hp (by norm_num) (show 0 ≤ X j*virialPhi η ε (X j) from
          (show 0 ≤ (X j)^2/(2*‖X‖) by positivity).trans hx)
        have hmul := mul_le_mul_of_nonneg_left hh (div_nonneg hF hR0.le)
        convert hmul using 1 <;> dsimp [B] <;> field_simp <;> ring
      have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hPt j)
      rw [← Finset.mul_sum,hnormX] at h
      have he : F/(8*‖X‖^2)*‖X‖^2 = F/8 := by field_simp
      rwa [he] at h
    have hload : 1+‖W‖/s ≤ 2 := by linarith [(div_le_one hs).mpr hslow]
    have hsmall : vr_c Cb*F*(1+‖W‖/s) ≤ F/8 := by
      have h1 : vr_c Cb*F*(1+‖W‖/s) ≤ (1/16)*F*(1+‖W‖/s) := by
        have hx : 0 ≤ F*(1+‖W‖/s) := by positivity
        nlinarith
      have h2 : (1/16:ℝ)*F*(1+‖W‖/s) ≤ (1/16)*F*2 := by
        have hx : 0 ≤ (1/16:ℝ)*F := by positivity
        exact mul_le_mul_of_nonneg_left hload hx
      linarith
    have hA0 : 0 ≤ ∑ j,A j := (show 0 ≤ (ε/(ε+‖X‖)^2)*(U/(U+‖W‖))*‖W‖^2 by positivity).trans hA
    linarith
  · have hspeed : s ≤ ‖W‖ := (lt_of_not_ge hslow).le
    have hUhalf : s/2 ≤ U/(U+‖W‖)*‖W‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hspeed hU0.le,mul_le_mul_of_nonneg_right hU hW0]
    have hA1 : ε/(ε+‖X‖)^2*(s/2)*‖W‖ ≤ ∑ j,A j := by
      refine le_trans ?_ hA
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUhalf
        (show 0 ≤ ε/(ε+‖X‖)^2 by positivity)) hW0
      nlinarith
    -- the force bound against the transport term: `F |W| <= 2 Cb s * (transport)`
    have hFW : F*‖W‖ ≤ 2*Cb*s*(ε/(ε+‖X‖)^2*(s/2)*‖W‖) := by
      have hh := mul_le_mul_of_nonneg_right hcap hW0
      calc F*‖W‖ ≤ Cb*s^2*ε/(ε+‖X‖)^2*‖W‖ := hh
        _ = 2*Cb*s*(ε/(ε+‖X‖)^2*(s/2)*‖W‖) := by ring
    have hT0 : 0 ≤ ε/(ε+‖X‖)^2*(s/2)*‖W‖ := by positivity
    have hFx : F*(‖W‖/s) ≤ 2*Cb*(ε/(ε+‖X‖)^2*(s/2)*‖W‖) := by
      rw [← mul_div_assoc, div_le_iff₀ hs]
      nlinarith [hFW]
    have hload : (1:ℝ) ≤ ‖W‖/s := (le_div_iff₀ hs).mpr (by simpa using hspeed)
    have hgoal : vr_c Cb*F*(1+‖W‖/s) ≤ ε/(ε+‖X‖)^2*(s/2)*‖W‖ := by
      have h2 : F*(1+‖W‖/s) ≤ 2*(F*(‖W‖/s)) := by
        nlinarith [mul_nonneg hF (sub_nonneg.mpr hload)]
      have h3 : vr_c Cb*F*(1+‖W‖/s) ≤ 2*vr_c Cb*(F*(‖W‖/s)) := by
        calc vr_c Cb*F*(1+‖W‖/s) = vr_c Cb*(F*(1+‖W‖/s)) := by ring
          _ ≤ vr_c Cb*(2*(F*(‖W‖/s))) := mul_le_mul_of_nonneg_left h2 hvc0.le
          _ = 2*vr_c Cb*(F*(‖W‖/s)) := by ring
      have h4 : 2*vr_c Cb*(F*(‖W‖/s)) ≤ 2*vr_c Cb*(2*Cb*(ε/(ε+‖X‖)^2*(s/2)*‖W‖)) :=
        mul_le_mul_of_nonneg_left hFx (by positivity)
      have h5 : 2*vr_c Cb*(2*Cb*(ε/(ε+‖X‖)^2*(s/2)*‖W‖)) =
          (4*Cb*vr_c Cb)*(ε/(ε+‖X‖)^2*(s/2)*‖W‖) := by ring
      have h6 : (4*Cb*vr_c Cb)*(ε/(ε+‖X‖)^2*(s/2)*‖W‖) ≤ 1*(ε/(ε+‖X‖)^2*(s/2)*‖W‖) :=
        mul_le_mul_of_nonneg_right hvc.2 hT0
      linarith
    have hBsum : 0 ≤ ∑ j,B j := Finset.sum_nonneg (fun j _ => hB0 j)
    linarith

end ChaosF.Proofs
