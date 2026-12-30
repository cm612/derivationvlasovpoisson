module

public import RieszChaos.ProofsB.VarSup.PicardUniform
public import RieszChaos.ProofsB.VarSup.ActiveFamily

@[expose] public section

open Set MeasureTheory

namespace RieszChaos.ProofsB.VarSupPicard

set_option maxHeartbeats 150000 in
/-- The uniform Picard estimates give the physical bounds used on the chosen observation window. -/
theorem Estimates.physical {α τ R K U A c T : ℝ} {d : VarSupDirections}
    {W : ℕ → ℕ → ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (h : Estimates α τ d.L R K U A c 6 W fin f φ)
    (ht : T ∈ Ioc 0 (τ / d.L)) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hW : ∀ j k, 0 ≤ W j k) (hosc : U * (1 + τ * d.L) ≤ d.L * (d.θ / 4)) :
    VarSupPhysical α (T - 1) (K * d.L) (W 0 8) R (2 * d.L) c (A + 1) d f := by
  have hL : 0 < d.L := zero_lt_one.trans_le d.hL
  have hTime : profileTimeInterval (T - 1) = Icc 0 T := by
    unfold profileTimeInterval
    rw [sub_add_cancel]
  have h0 : (0 : ℝ) ∈ profileTimeInterval (T - 1) := by
    rw [hTime]
    exact ⟨le_rfl, ht.1.le⟩
  have hSub : profileTimeInterval (T - 1) ⊆ Icc 0 (τ / d.L) := by
    rw [hTime]
    exact Icc_subset_Icc_right ht.2
  have hProb : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_oneParticleMeasure_of_density
      ⟨h.pos 0, (h.classical T ht).integrable 0 h0, h.mass 0⟩
  let model (z : Phase) := (d.L * Real.cos (d.L * z.2 0)) • d.e
  have hRaw (s : ℝ) (hs : s ∈ profileTimeInterval (T - 1)) (z : Phase) :
      ‖velocityScore f s z - model z‖ ≤ d.L * (d.θ / 4) := by
    have hErr := (h.osc s (hSub hs) z).trans hosc
    simpa only [model, velocity, d.he₁] using hErr
  have hNorm (z : Phase) : ‖model z‖ ≤ d.L := by
    dsimp only [model]
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hL.le, Real.norm_eq_abs, d.he, mul_one]
    exact mul_le_of_le_one_right hL.le (Real.abs_cos_le_one _)
  refine {
    ctrl := {
      prob := hProb
      pos := fun s _ => h.pos s
      scorec := h.scorec.continuousOn
      fieldc := h.fieldc.continuousOn
      lip := ?_
      decay := ?_
      field := fun s _ z => h.field s (position z)
      score := ?_ }
    classical := h.classical T ht
    mass := fun s _ => h.mass s
    smooth := fun s _ => (h.smooth s).of_le (by norm_num)
    weighted := ?_
    frame := ⟨φ, h.frame T ht⟩
    low := fun s hs => h.low s (hSub hs)
    high := ?_
    osc := ?_ }
  · intro s _ z w
    have hDist : ‖position z - position w‖ ≤ phaseDist z w := by
      unfold phaseDist phaseNorm phaseNormSq
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2
        (le_add_of_nonneg_right (sq_nonneg ‖(z - w).2‖))
    have hKL : 0 ≤ K * d.L := mul_nonneg hK hL.le
    have hLip := (h.lip s).dist_le_mul (position z) (position w)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hKL] at hLip
    exact hLip.trans (mul_le_mul_of_nonneg_left hDist hKL)
  · intro s _ z
    simpa only [norm_iteratedFDeriv_zero] using h.decay 0 (by omega) 8 s z
  · intro s hs z
    have hTri := norm_sub_norm_le (velocityScore f s z) (model z)
    have hdθ : d.θ / 4 ≤ 1 := by linarith [d.hsmall]
    have hScaled := mul_le_mul_of_nonneg_left hdθ hL.le
    linarith only [hTri, hRaw s hs z, hNorm z, hScaled]
  · refine ⟨W 1 8, hW 1 8, fun s _ z => ?_⟩
    have hDecay := h.decay 1 (by omega) 8 s z
    rw [norm_iteratedFDeriv_one] at hDecay
    have hBracket := japaneseBracket_pos z
    rw [Real.rpow_neg hBracket.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hBracket _)).mpr (by simpa only [mul_comm] using hDecay)
  · intro z
    have hOne : 1 ≤ japaneseBracket z := (le_max_left _ _).trans (jb_norm_comparison z).1
    have hWeight : PhaseWeight z ≤ 1 := by
      unfold PhaseWeight
      exact (inv_le_one₀ (pow_pos (japaneseBracket_pos z) _)).2 (one_le_pow₀ hOne)
    exact (Real.le_norm_self _).trans ((h.weight 0 (hSub h0) z).trans
      ((mul_le_of_le_one_right hA hWeight).trans (by linarith)))
  · intro s hs z
    have hScaled : d.L⁻¹ • model z = Real.cos (d.L * z.2 0) • d.e := by
      dsimp only [model]
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    rw [← hScaled, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
      ← div_eq_inv_mul]
    exact (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hRaw s hs z)

end RieszChaos.ProofsB.VarSupPicard
