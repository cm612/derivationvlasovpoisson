module

public import RieszChaos.ProofsB.SignCore.SgeDetClose
public import RieszChaos.ProofsB.SignCore.SgeDetContract
public import RieszChaos.ProofsB.SignCore.SgeDetInputs
public import RieszChaos.ProofsB.SignCore.SgeDetLocal
public import RieszChaos.ProofsB.SignCore.SgeDetTail

/-! # Uniform determinant approximation at a one-row good configuration -/

@[expose] public section

open Set Filter
open scoped Topology

namespace RieszChaos.ProofsB

private theorem sge_det_initial_radius_le_two (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    2 * (signB row N / signBPrime row N) * predictionTarget row N 0 ≤ 2 := by
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := zero_lt_one.trans_le hN'
  have he : (row.bPrime : ℝ) - (row.b : ℝ) + (-predictionA0 row + predictionKappa) ≤ 0 := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA0, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  have hr : signB row N / signBPrime row N =
      (N : ℝ) ^ ((row.bPrime : ℝ) - (row.b : ℝ)) := by
    unfold signB signBPrime lengthScale
    rw [← Real.rpow_sub hpos]
    congr 1
    ring
  rw [hr]
  simp only [predictionTarget, ↓reduceIte]
  rw [mul_assoc, ← Real.rpow_add hpos]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hN' he)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_one _)

set_option maxHeartbeats 790000 in
theorem sge_det_good_limit {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (hf : SgcPath α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hQ₂ : ∀ N : ℕ, 1 ≤ N → ∃ Q : PredictionScaledForceDerivInput α χ row N (signB row N) 2,
      Q.C 2 ≤ C₂) :
    ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 1 ≤ n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      ∀ q ∈ Icc 0 (signH row N), ∃ J : Phase →L[ℝ] Phase,
        (clmMatrix J).det = 1 ∧ ‖J‖ ≤ D ∧
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j j Z n) q)
            (scalePhase (signBPrime row N) (signH row N) (Z j)) - J‖ ≤
          (C * (N : ℝ) ^ (-(predictionDelta row))) ^ n := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  let C₁ := forceOrderOneMajorant α χ hχ row
  have hC₁ : 0 ≤ C₁ := forceOrderOneMajorant_nonneg hα hχ row hd
  obtain ⟨D, hD, hJbound⟩ := sge_det_iterate_bound hf flow hα hχ hrow hd
  let C₀ := 9 * (C₂ * D + C₁)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let K := max 2 (2 * D)
  let C := max 1 (2 * K) * C₀
  have hLzero : Tendsto (fun N : ℕ => C₀ * (N : ℝ) ^ (-(predictionDelta row))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_delta_zero row hrow).const_mul C₀
  refine ⟨D, C, hD, by dsimp [C]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hLzero.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    sge_det_close_sgc_all flow hα hf hχ hrow hdα,
    cut_repeat_eventually_local_smallness_bundle row hrow (M := C₁) (C := 1) zero_le_one]
    with N hN hhalf hclose hsmall
  intro s hs n hn i j Z hij hgood q hq
  let b := signBPrime row N
  let h := signH row N
  let z := scalePhase b h (Z j)
  let E₀ := 2 * (signB row N / b) * predictionTarget row N 0
  let E₁ := 2 * predictionTarget row N 1
  let R := predictionTarget row N 0
  let L := C₀ * (N : ℝ) ^ (-(predictionDelta row))
  let Q₁ := orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN
  obtain ⟨Q₂, hQ₂'⟩ := hQ₂ N hN
  have hQ₁ : Q₁.C 1 = C₁ := (orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN).1
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  have hl : 0 < signB row N := signB_pos' row hN
  have hbl : b ≤ signB row N := (signBPrime_le_signB_le_signH row hrow hN).1
  have hlh : signB row N ≤ h := (signBPrime_le_signB_le_signH row hrow hN).2
  have hR : 0 ≤ R := (predictionTarget_pos row hrow hN 0).le
  have hE₀ : 0 ≤ E₀ := mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hl.le hb.le)) hR
  have hRrate : R ≤ (N : ℝ) ^ (-(predictionDelta row)) :=
    predictionTarget_zero_le_rpow_delta row hrow hN
  have hL : 0 ≤ L := mul_nonneg hC₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hL1 : L < 1 := hhalf.trans_lt (by norm_num)
  have hcoeff : 9 * (Q₂.C 2 * (b / signB row N) * D + Q₁.C 1) * R ≤ L := by
    have hdiv : b / signB row N ≤ 1 := (div_le_one hl).mpr hbl
    have h₂ := mul_le_mul hQ₂' hdiv (div_nonneg hb.le hl.le) hC₂
    have h₂' : Q₂.C 2 * (b / signB row N) * D ≤ C₂ * D := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right h₂ hD
    rw [hQ₁]
    calc
      _ ≤ C₀ * R := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add h₂' (le_refl C₁)) (by norm_num)) hR
      _ ≤ L := mul_le_mul_of_nonneg_left hRrate hC₀
  have hcontract : 9 * Q₁.C 1 * R ≤ 1 / 2 := by
    have h₂ := mul_nonneg (mul_nonneg (Q₂.C_nonneg 2) (div_nonneg hb.le hl.le)) hD
    have hle := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₂ : Q₁.C 1 ≤ _) (by norm_num : (0:ℝ) ≤ 9)) hR
    exact hle.trans (hcoeff.trans hhalf)
  have hε : b * (E₀ + E₁) * (predictionP row + 1) ≤ signB row N / 2 := by
    have hh := hsmall.2.2.2.2.2.2.2
    exact (by simpa only [E₀, E₁, b, one_mul] using hh :
      b * (E₀ + E₁) * (predictionP row + 1) ≤ signB row N / 4).trans (by linarith [hl.le])
  obtain ⟨H, hJcont⟩ := sge_det_step_inputs_all hα hχ hf flow hrow hd hdα hN hs hf.hT.le
    n i j j Z (Or.inr rfl)
  have hScont := continuousOn_scaledPath_testedFamily flow.characteristic hχ hrow hN hs hf.hT.le
    n i j j Z
  have hBcont := continuousOn_backgroundPath_final flow.characteristic hχ hrow hN hs hf.hT.le
    n i j Z
  have hclose := hclose s hs n (by omega) i j Z hij hgood
  have hPclose t q hq := (hclose.1 j (Or.inr rfl) t).1 q hq
  have hBclose k q hq := hclose.2.2.1 k q hq
  have hun (k : Fin N) :
      unscalePhase (signBPrime row N) (signH row N)
        (scalePhase (signBPrime row N) (signH row N) (Z k)) = Z k :=
    unscalePhase_scalePhase hb.ne' hh.ne' _
  have hJ := hJbound hN hs n i j j Z (Or.inr rfl) Q₁ H hScont hJcont hBcont z hR hcontract
    (by simpa only [z, b, h, hun] using sge_det_good_row flow hN hgood hij) (by
      intro t k hk
      apply majorantComparable_of_scaledRelative_close hd hrow hN hl hlh hε
      intro q hq
      have h₀ := norm_sub_le
        (scalePhase b h (testedPath α χ row flow.Φ n s N i j j t q Z -
          independentPath flow.Φ s q (Z j)))
        (scalePhase b h (backgroundPath α χ row flow.Φ n s N i j n k q Z -
          independentPath flow.Φ s q (Z k)))
      simp only [scalePhase_sub] at h₀
      simp only [scaledRelativePath, scaledPath, z, b, h, hun, testedFamily, Function.update_eq_self]
      refine (le_of_eq (congrArg norm (by abel))).trans (h₀.trans ?_)
      simpa only [scalePhase_sub] using add_le_add (hPclose t q hq) (hBclose k q hq))
  have hGeom := sge_det_contract flow hχ hrow hd hN hs hf.hT.le hgood n i j hij Q₁ Q₂
    H hJcont hD hE₀ hJ hPclose hBclose hε hL hcoeff
  have hK : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
  have hEK : max E₀ (2 * D) ≤ K := max_le_max (sge_det_initial_radius_le_two row hrow hN) le_rfl
  have hzero (t : ℕ) : fderiv ℝ (scaledPath b h
      (testedFamily α χ row flow.Φ n s N i j j Z t) 0) z = ContinuousLinearMap.id ℝ Phase := by
    have heq : scaledPath b h (testedFamily α χ row flow.Φ n s N i j j Z t) 0 = id := by
      funext x
      exact scaledPath_testedFamily_zero_eq flow.characteristic
        ⟨hs.1, by linarith [hs.2]⟩ hN n i j j Z t x
    simp [heq]
  obtain ⟨J, hlim⟩ := sge_det_limit_at_mark hχ hN hrow hd flow.Φ n s i j j Z
    (Or.inr rfl) Q₁ H hScont hJcont hBcont z hzero hD hK hK hL hL1 hJ
    (fun t q hq => by
      have hGeom' := ((hGeom t).1 q hq).trans (mul_le_mul_of_nonneg_right hEK (pow_nonneg hL t))
      simpa only [scaledPath, z, b, h, hun, testedFamily, Function.update_eq_self, scalePhase_sub] using hGeom')
    (fun t q hq => ((hGeom t).2 q hq).trans (mul_le_mul_of_nonneg_right hEK (pow_nonneg hL t)))
  exact ⟨J q, (hlim q hq).1, (hlim q hq).2.1,
    (hlim q hq).2.2.trans (sge_det_tail hn hK hL hhalf (le_refl L))⟩

#print axioms sge_det_initial_radius_le_two
#print axioms sge_det_good_limit

end RieszChaos.ProofsB
