module

public import RieszChaos.ProofsB.VarSup.SmoothData
public import RieszChaos.ProofsB.VarSup.ScoreRestrict
public import RieszChaos.ProofsB.VarSup.ScoreDirection

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 250000 in
/-- Cancelling the normalization between two phase points identifies the
score up to a constant, which the zero score mean determines. -/
theorem varSup_tilt_score {ell : ℕ} {g : ParameterSpace ell → Phase → ℝ} {a D L : ℝ}
    (ha : 0 < a) (hD : 0 ≤ D) (hj : VarSupLogJets g (2*a) D)
    (hp : ∀ η ∈ doubledParameterBox (2*a) ell, IsPositiveProbabilityDensity (g η))
    (hz : ∀ η ∈ doubledParameterBox a ell, ∀ i,
      Integrable (fun w => g η w * fisherScore g a η w i) ∧
        (∫ w, g η w * fisherScore g a η w i) = 0)
    (b : Phase → ℝ) (k : Fin ell → Phase → ℝ)
    (he : ∀ η ∈ doubledParameterBox (2*a) ell,
      g η = varSupDatum L (fun z => b z + ∑ i, η i * k i z))
    (η : ParameterSpace ell) (hη : η ∈ doubledParameterBox a ell) (i : Fin ell) (z : Phase) :
    fisherScore g a η z i = k i z - ∫ w, k i w * g η w := by
  classical
  have ha' : a < 2*a := by linarith
  let v : ParameterSpace ell := EuclideanSpace.single i (1 : ℝ)
  obtain ⟨r, hr, hline⟩ := varSup_parameter_line ha ha' hη v
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hη' : η ∈ doubledParameterBox (2*a) ell :=
    varSup_smaller_box_interior ha' ell hη |> interior_subset
  let G (s : ℝ) (w : Phase) := Real.log (g (η + s • v) w)
  let score (w : Phase) := fisherScore g a η w i
  have hder (w : Phase) : HasDerivAt (fun s => G s w) (score w) 0 := by
    rw [show score w = fderiv ℝ (fun ξ => Real.log (g ξ w)) η v from
      varSup_fisher_score_ordinary ha ha' hj hη w i]
    simpa [G] using
      (varSup_log_direction (by linarith : 0 < 2*a) hD hj η v hr hline w).1 0 h0
  let B (s : ℝ) (w : Phase) := b w + ∑ j, (η + s • v) j * k j w
  let T (s : ℝ) (w : Phase) := -japaneseBracket w + Real.sin (L * (velocity w) 0) + B s w
  let M (s : ℝ) := ∫ w, varSupTilt L (B s) w
  have hG (s : ℝ) (hs : s ∈ Icc (-r) r) (w : Phase) :
      G s w = T s w - Real.log (M s) := by
    have hmem := interior_subset (hline s hs)
    have hn : M s ≠ 0 := by
      intro hzero
      have hpos := (hp (η + s • v) hmem).positive (0 : Phase)
      rw [he _ hmem] at hpos
      change 0 < varSupTilt L (B s) 0 / M s at hpos
      simp [hzero] at hpos
    change Real.log (g (η + s • v) w) = _
    rw [he _ hmem]
    change Real.log (Real.exp (T s w) / M s) = _
    rw [Real.log_div (Real.exp_ne_zero _) hn, Real.log_exp]
  have hT (s : ℝ) (w : Phase) : T s w = T 0 w + s * k i w := by
    have hsum : ∑ j, (η + s • v) j * k j w = (∑ j, η j * k j w) + s * k i w := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp [v, PiLp.single_apply]
    simp only [T, B, hsum, zero_smul, add_zero]
    ring
  have hscore (w : Phase) : score w - score 0 = k i w - k i 0 := by
    have hd : HasDerivAt (fun s => T 0 w - T 0 0 + s * (k i w - k i 0)) (k i w - k i 0) 0 := by
      simpa only [id_eq, one_mul] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (k i w - k i 0)).const_add (T 0 w - T 0 0))
    have hnear : ∀ᶠ s : ℝ in 𝓝 0, s ∈ Icc (-r) r :=
      Icc_mem_nhds (by linarith) hr
    have hEq : (fun s => G s w - G s 0) =ᶠ[𝓝 0]
        (fun s => T 0 w - T 0 0 + s * (k i w - k i 0)) := hnear.mono fun s hs => by
      change G s w - G s 0 = T 0 w - T 0 0 + s * (k i w - k i 0)
      rw [hG s hs w, hG s hs 0, hT s w, hT s 0]
      ring
    exact ((hder w).sub (hder 0)).unique (hd.congr_of_eventuallyEq hEq)
  let C := k i 0 - score 0
  have heq (w : Phase) : k i w * g η w = g η w * score w + C * g η w := by
    have h := hscore w
    have hk : k i w = score w + C := by dsimp [C]; linarith
    rw [hk]
    ring
  have hg := (hp η hη').integrable
  obtain ⟨hint, hmean⟩ := hz η hη i
  have hcentred : (∫ w, k i w * g η w) = C := by
    calc
      (∫ w, k i w * g η w) = ∫ w, g η w * score w + C * g η w := by
        exact integral_congr_ae (Eventually.of_forall heq)
      _ = C := by
        rw [integral_add hint (hg.const_mul C), integral_const_mul,
          (hp η hη').integral_eq_one, show (∫ w, g η w * score w) = 0 from hmean,
          mul_one, zero_add]
  rw [hcentred]
  have h := hscore z
  change score z = k i z - C
  dsimp [C]
  linarith

end RieszChaos.ProofsB
