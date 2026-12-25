module
public import RepulsiveChaos.Fast.Metric.Admissible
public import RepulsiveChaos.Stress.Chord.Gap
public import RepulsiveChaos.Stress.Chord.Weights

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- M4.2: logarithmically many dyadic scales. -/
theorem metricScaleCount_le (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ p : StressParams, p.D = D → N₀ ≤ p.N →
      (metricScaleCount (metricRadius p) (metricKappa p) : ℝ) ≤ C * logScale p.N := by
  refine ⟨(Real.log 5 / Real.log 2 + 3) / Real.log 2 + (14*D+16)/Real.log 2, by positivity, 2, ?_⟩
  intro p hp hN
  have hN' : (2:ℝ) ≤ p.N := by exact_mod_cast hN
  have hpos : 0 < (p.N:ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log (p.N:ℝ) := Real.strictMonoOn_log.monotoneOn (by norm_num) hpos hN'
  have hll : Real.log (p.N:ℝ) ≤ logScale p.N := by
    unfold logScale
    exact Real.strictMonoOn_log.monotoneOn hpos (show 0 < 2*(p.N:ℝ) by positivity) (by linarith)
  have hl : Real.log (5*metricRadius p / metricKappa p) = Real.log 5 + (14*D+16) * Real.log (p.N:ℝ) := by
    unfold metricRadius metricKappa
    rw [hp, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow hpos, Real.log_rpow hpos]
    ring
  unfold metricScaleCount
  rw [hl, Nat.cast_add, Nat.cast_ofNat]
  have hn : 0 ≤ (Real.log 5 + (14*D+16)*Real.log (p.N:ℝ))/Real.log 2 := by positivity
  have hc := Nat.ceil_lt_add_one hn
  have h1 : Real.log 2 ≤ logScale p.N := hlN.trans hll
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (Real.log 5 / Real.log 2 + 3) / Real.log 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hll (show 0 ≤ (14*D+16)/Real.log 2 by positivity)
  calc
    _ ≤ (Real.log 5 + (14*D+16)*Real.log (p.N:ℝ))/Real.log 2 + 3 := by linarith
    _ = ((Real.log 5 / Real.log 2 + 3) / Real.log 2)*Real.log 2 + ((14*D+16)/Real.log 2)*Real.log (p.N:ℝ) := by field_simp; ring
    _ ≤ _ := by rw [add_mul]; linarith

/-- M4.3: admissibility of the softmax family. -/
theorem softmax_frameTests_valid {d : ℕ} (p : StressParams) {n : ℕ} (a : StressPaths n)
    (P : CoordinateProj d) (H R u : ℝ) (hR : 0 < R) (hu : 0 < u) (c : FrameTests d)
    (hc : ∀ b ∈ c.frames, ConvexLip (c.test b)) :
    (⟨c.frames, fun b => softmaxTest (c.test b) (frameCenter a P H b) R u⟩ : FrameTests d).Valid := by
  intro b hb
  have hd : 1 ≤ d+1 := by omega
  obtain ⟨hconv,hess⟩ := softmax_convexLip_hessian hd (hc b hb) (frameCenter a P H b) hR hu
  exact ⟨hconv,softmax_contDiff hd (hc b hb) (frameCenter a P H b) hR hu,u⁻¹,inv_nonneg.mpr hu.le,hess⟩

/-- M4.4: homogeneity in the direction. -/
theorem metricEnergy_smul {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R κ : ℝ) (z h : Space d)
    (r : ℝ) : metricEnergy φ center R κ z (r • h) = r ^ 2 * metricEnergy φ center R κ z h := by
  unfold metricEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold quad
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem marked_frameZ_difference {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (i j : Fin n) :
    frameZ a P H τ b i - frameZ a P H τ b j = scaledR a H τ i j • frameP a P H τ i j := by
  rw [StressChord.frameZ_sub_eq]
  change StressChord.chordProjST P (relX a (τ/H) i j) =
    relR a (τ/H) i j • StressChord.chordProjST P ((relR a (τ/H) i j)⁻¹ • relX a (τ/H) i j)
  rw [← map_smul, smul_smul]
  by_cases hr : relR a (τ/H) i j = 0
  · have hx : relX a (τ/H) i j = 0 := norm_eq_zero.mp hr
    simp [hx]
  · rw [mul_inv_cancel₀ hr, one_smul]

/-- M4.5: exact marked pair identity, including collision and diagonal. -/
theorem marked_pair_identity {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d + 1) → ℝ) (i j : Fin n) :
    markedWeight p a H τ i j * metricChord p a P H τ b φ i j =
      if i = j ∨ 3 < ‖scaledW a H τ i j‖ then 0 else
        scaledStress p a H τ i j *
          ∫ u in Icc 0 1, metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p)
            (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j) := by
  have he : metricChord p a P H τ b φ i j = (scaledR a H τ i j)^2 *
          ∫ u in Icc 0 1, metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p)
            (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j) := by
    unfold metricChord
    simp_rw [marked_frameZ_difference a P H τ b i j, metricEnergy_smul]
    rw [integral_const_mul]
  rw [he]
  by_cases hij : i = j
  · subst j
    simp [markedWeight, scaledR, relR, relX]
  · by_cases hw : ‖scaledW a H τ i j‖ ≤ 3
    · simp only [hij, false_or, not_lt.mpr hw, if_false, markedWeight, hw, if_true, scaledStress]
      by_cases hr : scaledR a H τ i j = 0
      · simp [hr]
      · field_simp
    · simp [markedWeight, hij, hw, lt_of_not_ge hw]

/-- M4.6: endpoint weights compared with the entire short chord. -/
theorem velocityWeight_chord_ge (V V' b : Pos) (hVV : ‖V - V'‖ ≤ 3) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    velocityWeight (V - b) ≤ Real.exp 3 * velocityWeight (chord u V V' - b) ∧
    velocityWeight (V' - b) ≤ Real.exp 3 * velocityWeight (chord u V V' - b) := by
  have hz (X : Pos) (hx : ‖X - chord u V V'‖ ≤ 3) :
      velocityWeight (X - b) ≤ Real.exp 3 * velocityWeight (chord u V V' - b) := by
    have he : chord u V V' - b + (X - chord u V V') = X - b := by abel
    rw [← he]
    exact (StressChord.velocityWeight_harnack _ _).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (velocityWeight_nonneg _))
  exact ⟨hz V ((StressChord.chord_dist_left u hu V V').trans hVV),
    hz V' ((StressChord.chord_dist_right u hu V V').trans hVV)⟩

/-- M4.7: the cutoff is one on short relative velocities. -/
theorem stressPsi_eq_one {w : Pos} (hw : ‖w‖ ≤ 10) : stressPsi w = 1 :=
  StressChord.psi_eq_one_of_le hw

end RepulsiveChaos
