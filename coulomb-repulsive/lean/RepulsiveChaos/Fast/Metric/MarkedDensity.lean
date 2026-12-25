module
public import RepulsiveChaos.Fast.Metric.MarkedAlgebra
public import RepulsiveChaos.Fast.Metric.MarkedDegenerate
public import RepulsiveChaos.Stress.Pressure.MixCore

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem marked_quad_smul {m : ℕ} (φ : Space m → ℝ) (z h : Space m) (r : ℝ) :
    quad φ z (r • h) = r^2*quad φ z h := by
  unfold quad
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem marked_chord_flip {m : ℕ} (u : ℝ) (x y : Space m) :
    chord u y x = chord (1-u) x y := by unfold chord; module

theorem marked_integral_flip (f : ℝ → ℝ) :
    (∫ u in Icc (0:ℝ) 1, f (1-u)) = ∫ u in Icc (0:ℝ) 1, f u := by
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simpa using intervalIntegral.integral_comp_sub_left f (a:=0) (b:=1) 1

theorem markedWeight_symm {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    markedWeight p a H τ i j = markedWeight p a H τ j i := by
  unfold markedWeight scaledW scaledForce scaledR
  by_cases hij : i = j
  · subst j; rfl
  · simp [hij, Ne.symm hij, norm_sub_rev (scaledV a H τ i) (scaledV a H τ j), pressure_relR_symm a (τ/H) i j]

theorem metricChord_symm {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (i j : Fin n) :
    metricChord p a P H τ b φ i j = metricChord p a P H τ b φ j i := by
  unfold metricChord
  conv_rhs =>
    arg 2
    ext u
    rw [marked_chord_flip, show frameZ a P H τ b j - frameZ a P H τ b i = (-1:ℝ) • (frameZ a P H τ b i - frameZ a P H τ b j) by module,
      metricEnergy_smul]
    norm_num
  exact (marked_integral_flip _).symm

theorem marked_sum_offdiag {n : ℕ} (f : Fin n → Fin n → ℝ) (hdiag : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i) := by
  classical
  have hIoi (i : Fin n) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by ext j; simp
  have hIio (i : Fin n) : Finset.Iio i = Finset.univ.filter (fun j => j < i) := by ext j; simp
  have hsplit (i : Fin n) : (∑ j, f i j) = (∑ j ∈ Finset.Ioi i, f i j) + ∑ j ∈ Finset.Iio i, f i j := by
    simp only [hIoi,hIio, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h|h|h
    · simp [h, not_lt_of_ge h.le]
    · subst j; simp [hdiag]
    · simp [h,not_lt_of_ge h.le]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  simp only [hIoi,hIio, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- A single unordered marked pair can be charged to its pressure integrals, once per endpoint. -/
theorem marked_pair_charge {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ)
    (hR : 0 ≤ metricRadius p) (hκ : 0 ≤ metricKappa p) (hlam : 0 ≤ p.lam)
    (i j : Fin n) (hij : i ≠ j) :
    (frameChi a H τ b i + frameChi a H τ b j) *
      (markedWeight p a H τ i j * metricChord p a P H τ b φ i j) ≤
    2 * Real.exp 3 * ∑ k ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)),
      pressureTerm p a P H τ b (softmaxTest φ (frameCenter a P H b) (metricRadius p)
        ((2:ℝ)^k * metricKappa p)) i j := by
  let L := Finset.range (metricScaleCount (metricRadius p) (metricKappa p))
  let F (k : ℕ) := softmaxTest φ (frameCenter a P H b) (metricRadius p) ((2:ℝ)^k*metricKappa p)
  have hadm (k : ℕ) : AdmissibleTest (F k) := by
    have hd : 1 ≤ d+1 := by omega
    have hu : 0 ≤ (2:ℝ)^k*metricKappa p := by positivity
    exact softmax_admissible_nonneg hd hφ (frameCenter a P H b) hR hu
  have hs := scaledStress_nonneg hlam a H τ i j
  rw [marked_pair_identity]
  by_cases hw : ‖scaledW a H τ i j‖ ≤ 3
  · simp only [hij,false_or,not_lt.mpr hw,if_false]
    have hp : stressPsi (scaledW a H τ i j) = 1 := stressPsi_eq_one (hw.trans (by norm_num))
    let Z (u : ℝ) := chord u (frameZ a P H τ b i) (frameZ a P H τ b j)
    let V (u : ℝ) := velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b)
    let Q (k : ℕ) (u : ℝ) := quad (F k) (Z u) (frameP a P H τ i j)
    have hQc (k : ℕ) : Continuous (Q k) := by
      change Continuous ((fun q : Space (d+1) × Space (d+1) => quad (F k) q.1 q.2) ∘ (fun u => (Z u, frameP a P H τ i j)))
      apply (quad_continuous (hadm k).2.1).comp
      unfold Z chord
      fun_prop
    have hVc : Continuous V := by
      unfold V
      apply velocityWeight_continuous.comp
      unfold chord
      fun_prop
    have hQnn (k : ℕ) (u : ℝ) : 0 ≤ Q k u := quad_nonneg_of_convex (hadm k).1.1 (hadm k).2.1 _ _
    have hint (k : ℕ) :
      (frameChi a H τ b i + frameChi a H τ b j) * (∫ u in Icc (0:ℝ) 1, Q k u) ≤
        (2 * Real.exp 3) * (∫ u in Icc (0:ℝ) 1, V u * Q k u) := by
      rw [← integral_const_mul, ← integral_const_mul]
      apply setIntegral_mono_on
      · exact (continuous_const.mul (hQc k)).integrableOn_Icc
      · exact (continuous_const.mul (hVc.mul (hQc k))).integrableOn_Icc
      · exact measurableSet_Icc
      intro u hu
      obtain ⟨hi,hj⟩ := velocityWeight_chord_ge (scaledV a H τ i) (scaledV a H τ j) (frameVec b) hw hu
      have hsum : frameChi a H τ b i + frameChi a H τ b j ≤ 2*Real.exp 3 * V u := by
        dsimp [frameChi,V]
        linarith
      calc
        _ ≤ (2*Real.exp 3*V u)* Q k u := mul_le_mul_of_nonneg_right hsum (hQnn k u)
        _ = _ := by ring
    change (frameChi a H τ b i + frameChi a H τ b j) *
      (scaledStress p a H τ i j * (∫ u in Icc (0:ℝ) 1, ∑ k ∈ L, Q k u)) ≤
      2*Real.exp 3 * ∑ k ∈ L, pressureTerm p a P H τ b (F k) i j
    rw [integral_finsetSum _ (fun k _ => (hQc k).integrableOn_Icc)]
    simp only [pressureTerm,hp,one_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc
      _ = scaledStress p a H τ i j * ((frameChi a H τ b i + frameChi a H τ b j) * ∫ u in Icc (0:ℝ) 1, Q k u) := by ring
      _ ≤ scaledStress p a H τ i j * (2 * Real.exp 3 * ∫ u in Icc (0:ℝ) 1, V u * Q k u) :=
        mul_le_mul_of_nonneg_left (hint k) hs
      _ = _ := by change scaledStress p a H τ i j * (2 * Real.exp 3 * ∫ u in Icc (0:ℝ) 1, V u * Q k u) = 2 * Real.exp 3 * (scaledStress p a H τ i j * ∫ u in Icc (0:ℝ) 1, V u * Q k u); ring
  · simp only [hij,false_or,lt_of_not_ge hw,if_true,mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => pressure_nonneg hlam a P H τ b (hadm k).1.1 (hadm k).2.1 i j)


/-- The framewise marked action is bounded by the sum over scale tests. -/
theorem marked_frame_density_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ)
    (hR : 0 ≤ metricRadius p) (hκ : 0 ≤ metricKappa p) (hlam : 0 ≤ p.lam) :
    ∑ i, frameChi a H τ b i *
      (metricKinetic p a P H τ b φ i + ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) ≤
    2 * Real.exp 3 * ∑ k ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)),
      actionDensity p a P H τ b (softmaxTest φ (frameCenter a P H b) (metricRadius p)
        ((2:ℝ)^k * metricKappa p)) := by
  let L := Finset.range (metricScaleCount (metricRadius p) (metricKappa p))
  let F (k : ℕ) := softmaxTest φ (frameCenter a P H b) (metricRadius p) ((2:ℝ)^k*metricKappa p)
  let K (k : ℕ) (i : Fin n) := kineticTerm a P H τ b (F k) i
  let W (i j : Fin n) := markedWeight p a H τ i j * metricChord p a P H τ b φ i j
  let χ (i : Fin n) := frameChi a H τ b i
  have hk : (∑ i, χ i * metricKinetic p a P H τ b φ i) = ∑ k ∈ L, ∑ i, K k i := by
    unfold metricKinetic metricEnergy K kineticTerm F χ L
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hdiag (i : Fin n) : χ i * W i i = 0 := by
    dsimp [W]
    rw [marked_pair_identity]
    simp
  have hW (i j : Fin n) : W j i = W i j := by
    dsimp [W]
    rw [markedWeight_symm p a H τ j i, metricChord_symm p a P H τ b φ j i]
  have hpair :
      (∑ i, ∑ j, χ i * W i j) ≤
        2*Real.exp 3 * ∑ k ∈ L, ∑ i, ∑ j ∈ Finset.Ioi i, pressureTerm p a P H τ b (F k) i j := by
    rw [marked_sum_offdiag _ hdiag]
    have he : (∑ i, ∑ j ∈ Finset.Ioi i, (χ i * W i j + χ j * W j i)) =
        ∑ i, ∑ j ∈ Finset.Ioi i, (χ i + χ j) * W i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hW, add_mul]
    rw [he]
    have hsw : (∑ k ∈ L, ∑ i, ∑ j ∈ Finset.Ioi i, pressureTerm p a P H τ b (F k) i j) =
        ∑ i, ∑ j ∈ Finset.Ioi i, ∑ k ∈ L, pressureTerm p a P H τ b (F k) i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [hsw]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j hj
    simpa only [Finset.mul_sum] using marked_pair_charge p a P H τ b φ hφ hR hκ hlam i j (ne_of_lt (Finset.mem_Ioi.mp hj))
  have hKnn : 0 ≤ ∑ k ∈ L, ∑ i, K k i := by
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro i _
    have hd : 1 ≤ d+1 := by omega
    have hu : 0 ≤ (2:ℝ)^k*metricKappa p := by positivity
    have h := softmax_admissible_nonneg hd hφ (frameCenter a P H b) hR hu
    exact kinetic_nonneg p a P H τ b h.1.1 h.2.1 i
  have he3 : 1 ≤ 2 * Real.exp 3 := by
    have := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 3)
    linarith
  change (∑ i, χ i * (metricKinetic p a P H τ b φ i + ∑ j, W i j)) ≤
    2*Real.exp 3 * ∑ k ∈ L, actionDensity p a P H τ b (F k)
  have hleft : (∑ i, χ i * (metricKinetic p a P H τ b φ i + ∑ j, W i j)) =
      (∑ k ∈ L, ∑ i, K k i) + (∑ i, ∑ j, χ i * W i j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hk]
  rw [hleft]
  unfold actionDensity
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add (le_mul_of_one_le_left hKnn he3) hpair

/-- M4.8: exact blueprint interface, including degenerate parameters. -/
theorem marked_density_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (c : FrameTests d) (hc : ∀ b ∈ c.frames, ConvexLip (c.test b)) (hlam : 0 ≤ p.lam)
    (hH : 0 < H) :
    ∑ b ∈ c.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (c.test b) i +
          ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b (c.test b) i j) ≤
      2 * Real.exp 3 * ∑ j ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)),
        ∑ b ∈ c.frames, actionDensity p a P H τ b
          (softmaxTest (c.test b) (frameCenter a P H b) (metricRadius p)
            ((2 : ℝ) ^ j * metricKappa p)) := by
  have hR : 0 ≤ metricRadius p := by unfold metricRadius; positivity
  have hκ : 0 ≤ metricKappa p := by unfold metricKappa; positivity
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun b hb => marked_frame_density_le p a P H τ b (c.test b) (hc b hb) hR hκ hlam

/-- The metric integrands are nonnegative independently of any bound on the flow. -/
theorem marked_density_nonneg {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (c : FrameTests d) (hc : ∀ b ∈ c.frames, ConvexLip (c.test b)) (hlam : 0 ≤ p.lam) :
    0 ≤ ∑ b ∈ c.frames, ∑ i, frameChi a H τ b i *
      (metricKinetic p a P H τ b (c.test b) i + ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b (c.test b) i j) := by
  have hR : 0 ≤ metricRadius p := by unfold metricRadius; positivity
  have hκ : 0 ≤ metricKappa p := by unfold metricKappa; positivity
  apply Finset.sum_nonneg
  intro b hb
  have hE (z h : Space (d+1)) : 0 ≤ metricEnergy (c.test b) (frameCenter a P H b) (metricRadius p) (metricKappa p) z h := by
    unfold metricEnergy
    apply Finset.sum_nonneg
    intro k _
    have hd : 1 ≤ d+1 := by omega
    have hu : 0 ≤ (2:ℝ)^k*metricKappa p := by positivity
    have ha := softmax_admissible_nonneg hd (hc b hb) (frameCenter a P H b) hR hu
    exact quad_nonneg_of_convex ha.1.1 ha.2.1 z h
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (velocityWeight_nonneg _)
  apply add_nonneg (hE _ _)
  apply Finset.sum_nonneg
  intro j _
  rw [marked_pair_identity]
  split
  · exact le_rfl
  · exact mul_nonneg (scaledStress_nonneg hlam a H τ i j) (setIntegral_nonneg measurableSet_Icc (fun _ _ => hE _ _))

end RepulsiveChaos
