module

public import RieszChaos.ProofsB.Cut.MixJetDriftZero
public import RieszChaos.ProofsB.Cut.MixJetMassRows
public import RieszChaos.ProofsB.Cut.MixJetSquareRows
public import RieszChaos.ProofsB.M3.DriftRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 680000 in
theorem cut_mix_drift_envelope_rows (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval V.T, ∀ t ∈ profileTimeInterval V.T,
      MeasurePreserving (V.flow.Φ t s) (vlasovMeasure (V.F N) s) (vlasovMeasure (V.F N) t)) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ N, 1 ≤ N → ∀ C, 0 ≤ C → ∀ d : ℝ, 0 ≤ d → d ≤ 2 - V.α → ∀ r h s : ℝ,
        0 < r → r ≤ h → h ≤ H → s ∈ Icc (0 : ℝ) V.T → ∀ x : Phase,
        let E := mthree_drift_envelope V.α C r h V.flow.Φ s
        let μ := vlasovMeasure (V.F N) s
        (∫⁻ y, ENNReal.ofReal (E x y ^ 2) ∂μ) ≤
          ENNReal.ofReal ((K*C) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
        (∫⁻ y, ENNReal.ofReal (((2 * (h / r)) * E x y) ^ 2) ∂μ) ≤
          ENNReal.ofReal ((K*C) ^ 2 * (h / r) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
        (∫⁻ y, ENNReal.ofReal ((2 * (h / r)) * E y x) ∂μ) ≤
          ENNReal.ofReal ((K*C) * (h / r) * h * r ^ d) := by
  obtain ⟨A₁,hA₁,hmass⟩ := cut_mix_grad_mass V hm hpush
  obtain ⟨H,hH,A₂,hA₂,hsquare⟩ := cut_mix_grad_square V hm hpush
  obtain ⟨A₀,hA₀,hzero⟩ := cut_mix_grad_zero_row V hm hpush
  let K := 2*(A₁+A₀+2*(A₂+A₀))
  refine ⟨min H 1,lt_min hH zero_lt_one,min_le_right _ _,K,by dsimp [K]; positivity,?_⟩
  intro N hN C hC d hd had r h s hr hrh hhH hs x
  let Cm := A₁*C
  let Cs := A₂*C
  let Cz := A₀*C
  have hCm : 0 ≤ Cm := by positivity
  have hCs : 0 ≤ Cs := by positivity
  have hCz : 0 ≤ Cz := by positivity
  let L := Cm+Cz
  let Q := 2*(Cs+Cz)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hh : 0 < h := hr.trans_le hrh
  have hh1 : h ≤ 1 := hhH.trans (min_le_right _ _)
  have hs' : s ∈ profileTimeInterval V.T := ⟨hs.1, by linarith [hs.2]⟩
  let μ := vlasovMeasure (V.F N) s
  let J y := ∫ u in (0 : ℝ)..h, varSupGradBound V.α C r V.flow.Φ s x y u
  let Z y := varSupGradBound V.α C r V.flow.Φ s x y 0
  let U y := mthree_drift_envelope V.α C r h V.flow.Φ s x y
  let R := r ^ (2 * (-1 + d))
  have hJ y : 0 ≤ J y := mthree_drift_time_nonneg hC hr hh.le V.flow.Φ x y
  have hZ y : 0 ≤ Z y := varSup_grad_nonneg hC hr V.flow.Φ s x y le_rfl
  have hZm : Measurable Z := mthree_drift_zero_measurable V.frame hs' x
  have hU y : U y = h⁻¹ * J y + Z y := rfl
  have hJm := hmass N hN C d r h s hC had hr hrh hh1 hs x
  have hJs := hsquare N hN C hC d hd had r h s hr hrh (hhH.trans (min_le_left _ _)) hs x
  obtain ⟨hZ1, hZ2⟩ := hzero N hN C hC d had r s hr (hrh.trans hh1) hs x
  have hp1 : r ^ (1 + d) = r * r ^ d := by rw [Real.rpow_add hr, Real.rpow_one]
  have hp2 : r ^ (-1 + 2 * d) = r * R := by
    rw [show -1 + 2 * d = 1 + 2 * (-1 + d) by ring, Real.rpow_add hr, Real.rpow_one]
  have hmassA : (∫⁻ y, ENNReal.ofReal (h⁻¹ * J y) ∂μ) ≤
      ENNReal.ofReal (Cm * h * r ^ d) := by
    have hb := mthree_drift_lintegral_scale (inv_nonneg.mpr hh.le) hJm
    convert hb using 2
    · rfl
    · dsimp [Cm]
      field_simp
      <;> ring
  have hmassZ : (∫⁻ y, ENNReal.ofReal (Z y) ∂μ) ≤ ENNReal.ofReal (Cz * h * r ^ d) := by
    refine hZ1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hp1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrh hCz) (by positivity)
  have hmassU : (∫⁻ y, ENNReal.ofReal (U y) ∂μ) ≤ ENNReal.ofReal (L * h * r ^ d) := by
    simp_rw [hU]
    refine (mthree_drift_lintegral_add (fun y => mul_nonneg (inv_nonneg.mpr hh.le) (hJ y))
      hZ hZm (by positivity) (by positivity) hmassA hmassZ).trans_eq ?_
    congr 1
    dsimp [L]
    ring
  have hsqA : (∫⁻ y, ENNReal.ofReal ((2 * h⁻¹ ^ 2) * J y ^ 2) ∂μ) ≤
      ENNReal.ofReal ((2 * Cs ^ 2) * h * R) := by
    have hb := mthree_drift_lintegral_scale (by positivity : 0 ≤ 2 * h⁻¹ ^ 2) hJs
    convert hb using 2
    dsimp [R, Cs]
    field_simp
    <;> ring
  have hsqZ : (∫⁻ y, ENNReal.ofReal (2 * Z y ^ 2) ∂μ) ≤ ENNReal.ofReal ((2 * Cz ^ 2) * h * R) := by
    refine (mthree_drift_lintegral_scale (by norm_num : 0 ≤ (2 : ℝ)) hZ2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hp2]
    calc
      _ = (2 * Cz ^ 2) * r * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrh (by positivity)) (by dsimp [R]; positivity)
  have hsqU : (∫⁻ y, ENNReal.ofReal (U y ^ 2) ∂μ) ≤ ENNReal.ofReal (Q ^ 2 * h * R) := by
    have hzsq : Measurable (fun y => 2 * Z y ^ 2) := by fun_prop
    refine (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (show U y ^ 2 ≤
      (2 * h⁻¹ ^ 2) * J y ^ 2 + 2 * Z y ^ 2 by
        rw [hU]
        nlinarith only [sq_nonneg (h⁻¹ * J y - Z y)]))).trans ?_
    refine (mthree_drift_lintegral_add (fun _ => by positivity) (fun _ => by positivity)
      hzsq (by dsimp [R]; positivity) (by dsimp [R]; positivity) hsqA hsqZ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [R]; positivity)
    apply mul_le_mul_of_nonneg_right _ hh.le
    dsimp [Q]
    nlinarith only [sq_nonneg Cs, sq_nonneg Cz, mul_nonneg hCs hCz]
  have hKQ : 2 * Q ≤ K*C := by dsimp [K,Q,Cs,Cz]; nlinarith
  have hKL : 2 * L ≤ K*C := by dsimp [K,L,Cm,Cz]; nlinarith
  have hQK : Q ≤ K*C := by linarith
  refine ⟨hsqU.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hQ hQK 2) hh.le) (by dsimp [R]; positivity)
  · change (∫⁻ y, ENNReal.ofReal (((2 * (h / r)) * U y) ^ 2) ∂μ) ≤ _
    simp_rw [fun y : Phase => mul_pow (2 * (h / r)) (U y) 2]
    refine (mthree_drift_lintegral_scale (sq_nonneg (2 * (h / r))) hsqU).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (2 * Q) ^ 2 * (h / r) ^ 2 * h * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKQ 2) (sq_nonneg _)) hh.le)
        (by dsimp [R]; positivity)
  · simp_rw [mthree_drift_envelope_symm V.α C r h V.flow.Φ s _ x]
    change (∫⁻ y, ENNReal.ofReal ((2 * (h / r)) * U y) ∂μ) ≤ _
    refine (mthree_drift_lintegral_scale (by positivity) hmassU).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (2 * L) * (h / r) * h * r ^ d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKL (by positivity)) hh.le) (by positivity)

end RieszChaos.ProofsB
