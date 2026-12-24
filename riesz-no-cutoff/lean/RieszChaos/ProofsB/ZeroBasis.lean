module

public import RieszChaos.Variants.ZeroDensityDefs
public import RieszChaos.Main.CentredSigma

/-!
# Countable centred basis for a flat profile

Closes `RieszChaos.exists_countableCentredBasis_zero`: under a flat profile,
`f 0` is continuous, nonnegative and has integral one, hence is positive near
some phase point.  The measure `vlasovMeasure f 0` therefore gives positive
finite mass to every sufficiently small ball in a positivity neighbourhood.
Two countable families of pairwise disjoint such balls produce an infinite
orthonormal sequence in `centredL2` (subtracting a scalar multiple of the
second indicator to enforce zero mean), which is extended to a countable
Hilbert basis using separability of `L²`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

lemma flatProfile_continuous_f_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) : Continuous (f 0) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hf.hT]⟩
  have hcont : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    hf.classical.contDiffOn.continuousOn
  have hmap : Continuous (fun z : Phase => ((0 : ℝ), z)) :=
    continuous_const.prodMk continuous_id
  exact hcont.comp_continuous hmap (fun z => ⟨h0, Set.mem_univ z⟩)

lemma flatProfile_exists_pos_f_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) : ∃ z₀ : Phase, 0 < f 0 z₀ := by
  by_contra h
  push Not at h
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hf.hT]⟩
  have hzero : f 0 = 0 := by
    funext z
    exact le_antisymm (h z) (hf.nonnegative 0 h0 z)
  have hmass := hf.initial_mass_one
  simp [hzero] at hmass

lemma flatProfile_exists_pos_ball {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
    ∃ (z₀ : Phase) (ε R : ℝ), 0 < ε ∧ 0 < R ∧
      ∀ z ∈ Metric.ball z₀ R, ε ≤ f 0 z := by
  obtain ⟨z₀, hz₀⟩ := flatProfile_exists_pos_f_zero hf
  have hcont := flatProfile_continuous_f_zero hf
  have hopen : IsOpen {z : Phase | f 0 z₀ / 2 < f 0 z} :=
    isOpen_lt continuous_const hcont
  have hzmem : z₀ ∈ {z : Phase | f 0 z₀ / 2 < f 0 z} := by
    simp only [Set.mem_setOf_eq]
    linarith
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hopen z₀ hzmem
  refine ⟨z₀, f 0 z₀ / 2, R, by linarith, hR, ?_⟩
  intro z hz
  exact le_of_lt (hsub hz)

lemma flatProfile_vlasovMeasure_ball_pos_of_subset
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {z₀ : Phase} {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hsub : ∀ z ∈ Metric.ball z₀ R, ε ≤ f 0 z)
    {c : Phase} {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball c δ ⊆ Metric.ball z₀ R) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    0 < vlasovMeasure f 0 (Metric.ball c δ) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f 0 z)) :=
    ENNReal.measurable_ofReal.comp (flatProfile_continuous_f_zero hf).measurable
  have hsupp : Metric.ball c δ ⊆
      Function.support (fun z : Phase => ENNReal.ofReal (f 0 z)) := by
    intro z hz
    have hzf : ε ≤ f 0 z := hsub z (hball hz)
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hε hzf))
  rw [vlasovMeasure, withDensity_apply _ (Metric.isOpen_ball.measurableSet)]
  rw [MeasureTheory.setLIntegral_pos_iff hmeas]
  rw [Set.inter_eq_right.mpr hsupp]
  exact Metric.measure_ball_pos volume c hδ

/-- The unit vector of the phase space used to place disjoint balls on a line. -/
noncomputable def phaseUnit : Phase :=
  ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ)), (0 : Pos))

lemma norm_phaseUnit : ‖phaseUnit‖ = 1 := by
  simp [phaseUnit]

/-- Centers of a geometric family of balls inside a ball around `z₀`. -/
noncomputable def flatBallCenter (z₀ : Phase) (R : ℝ) (k : ℕ) : Phase :=
  z₀ + ((R / 2) * (1 / 2 : ℝ) ^ k) • phaseUnit

/-- Radii of the same geometric family. -/
noncomputable def flatBallRadius (R : ℝ) (k : ℕ) : ℝ :=
  (R / 16) * (1 / 2 : ℝ) ^ k

lemma flatBallRadius_pos {R : ℝ} (hR : 0 < R) (k : ℕ) :
    0 < flatBallRadius R k := by
  unfold flatBallRadius
  positivity

lemma flatBallCenter_sub {z₀ : Phase} {R : ℝ} (k m : ℕ) :
    flatBallCenter z₀ R k - flatBallCenter z₀ R m =
      ((R / 2) * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m)) • phaseUnit := by
  unfold flatBallCenter
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  congr 1
  ring

lemma flatBallCenter_dist_z₀ {z₀ : Phase} {R : ℝ} (hR : 0 < R) (k : ℕ) :
    dist (flatBallCenter z₀ R k) z₀ = (R / 2) * (1 / 2 : ℝ) ^ k := by
  rw [dist_eq_norm, flatBallCenter, add_sub_cancel_left, norm_smul,
    norm_phaseUnit, mul_one, Real.norm_eq_abs]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  exact abs_of_nonneg (mul_nonneg (by linarith) hpow)

lemma flatBall_ball_subset {z₀ : Phase} {R : ℝ} (hR : 0 < R) (k : ℕ) :
    Metric.ball (flatBallCenter z₀ R k) (flatBallRadius R k) ⊆
      Metric.ball z₀ R := by
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  have hc := flatBallCenter_dist_z₀ (z₀ := z₀) hR k
  have hρ : flatBallRadius R k = (R / 16) * (1 / 2 : ℝ) ^ k := rfl
  have hpow1 : (1 / 2 : ℝ) ^ k ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc dist z z₀ ≤ dist z (flatBallCenter z₀ R k) +
        dist (flatBallCenter z₀ R k) z₀ := dist_triangle _ _ _
    _ < flatBallRadius R k + (R / 2) * (1 / 2 : ℝ) ^ k := by
        rw [hc]; linarith
    _ = (R / 16 + R / 2) * (1 / 2 : ℝ) ^ k := by rw [hρ]; ring
    _ ≤ (R / 16 + R / 2) * 1 := by gcongr
    _ < R := by linarith

lemma flatBall_disjoint {z₀ : Phase} {R : ℝ} (hR : 0 < R) {k m : ℕ} (hkm : k ≠ m) :
    Disjoint (Metric.ball (flatBallCenter z₀ R k) (flatBallRadius R k))
      (Metric.ball (flatBallCenter z₀ R m) (flatBallRadius R m)) := by
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have hpowk : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hm_le_pow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ k := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
    have hm_le_half : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ k * (1 / 2) := by
      have hstep : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      have hsp : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := by
        rw [pow_succ]
      have hm1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
      rwa [hsp] at hm1
    have hdiff_nonneg : 0 ≤ (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m := by linarith
    have hdiff_ge : (R / 4) * (1 / 2 : ℝ) ^ k ≤
        (R / 2) * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m) := by
      have h1 : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m ≥
          (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ k * (1 / 2) := by linarith
      have h2 : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ k * (1 / 2) =
          (1 / 2) * (1 / 2 : ℝ) ^ k := by ring
      have hR2 : 0 < R / 2 := by linarith
      nlinarith [hpowk, hR, h1]
    have hdist : dist (flatBallCenter z₀ R k) (flatBallCenter z₀ R m) =
        (R / 2) * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m) := by
      rw [dist_eq_norm, flatBallCenter_sub, norm_smul, norm_phaseUnit, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hdiff_nonneg)]
    have hsum_le : flatBallRadius R k + flatBallRadius R m ≤
        (3 * R / 32) * (1 / 2 : ℝ) ^ k := by
      unfold flatBallRadius
      have h0k : 0 ≤ (1 / 2 : ℝ) ^ k := hpowk.le
      have h0m : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      nlinarith [hm_le_pow, h0k, h0m, hR]
    have hsep : flatBallRadius R k + flatBallRadius R m <
        dist (flatBallCenter z₀ R k) (flatBallCenter z₀ R m) := by
      rw [hdist]
      have h3 : (3 * R / 32) * (1 / 2 : ℝ) ^ k < (R / 4) * (1 / 2 : ℝ) ^ k := by
        nlinarith [hR, hpowk]
      linarith
    rw [Set.disjoint_left]
    intro z hzk hzm
    rw [Metric.mem_ball] at hzk hzm
    have hzk' : dist (flatBallCenter z₀ R k) z < flatBallRadius R k := by
      rwa [dist_comm]
    have htri := dist_triangle (flatBallCenter z₀ R k) z (flatBallCenter z₀ R m)
    linarith
  · exact (flatBall_disjoint (z₀ := z₀) (R := R) hR (k := m) (m := k) (ne_of_lt hgt)).symm

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open scoped Topology

lemma flatProfile_exists_orthonormal_seq {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    ∃ e : ℕ → centredL2 (vlasovMeasure f 0), Orthonormal ℝ e := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  obtain ⟨z₀, ε, R, hε, hR, hsub⟩ := flatProfile_exists_pos_ball hf
  let μ := vlasovMeasure f 0
  let B : ℕ → Set Phase := fun n =>
    Metric.ball (flatBallCenter z₀ R (2 * n)) (flatBallRadius R (2 * n))
  let C : ℕ → Set Phase := fun n =>
    Metric.ball (flatBallCenter z₀ R (2 * n + 1)) (flatBallRadius R (2 * n + 1))
  have hBmeas : ∀ n, MeasurableSet (B n) := fun _ => Metric.isOpen_ball.measurableSet
  have hCmeas : ∀ n, MeasurableSet (C n) := fun _ => Metric.isOpen_ball.measurableSet
  have hBfin : ∀ n, μ (B n) ≠ ∞ := fun n => measure_ne_top μ (B n)
  have hCfin : ∀ n, μ (C n) ≠ ∞ := fun n => measure_ne_top μ (C n)
  have hBpos : ∀ n, 0 < μ (B n) := by
    intro n
    exact flatProfile_vlasovMeasure_ball_pos_of_subset hf hε hR hsub
      (flatBallRadius_pos hR (2 * n)) (flatBall_ball_subset hR (2 * n))
  have hCpos : ∀ n, 0 < μ (C n) := by
    intro n
    exact flatProfile_vlasovMeasure_ball_pos_of_subset hf hε hR hsub
      (flatBallRadius_pos hR (2 * n + 1)) (flatBall_ball_subset hR (2 * n + 1))
  have hBrealpos : ∀ n, 0 < μ.real (B n) := by
    intro n
    rw [Measure.real]
    exact ENNReal.toReal_pos (ne_of_gt (hBpos n)) (hBfin n)
  have hCrealpos : ∀ n, 0 < μ.real (C n) := by
    intro n
    rw [Measure.real]
    exact ENNReal.toReal_pos (ne_of_gt (hCpos n)) (hCfin n)
  let a : ℕ → ℝ := fun n => μ.real (B n) / μ.real (C n)
  let bLp : ℕ → Lp ℝ 2 μ := fun n => indicatorConstLp 2 (hBmeas n) (hBfin n) (1 : ℝ)
  let cLp : ℕ → Lp ℝ 2 μ := fun n => indicatorConstLp 2 (hCmeas n) (hCfin n) (1 : ℝ)
  let gLp : ℕ → Lp ℝ 2 μ := fun n => bLp n - a n • cLp n
  have hmem : ∀ n, gLp n ∈ centredL2 μ := by
    intro n
    rw [mem_centredL2_iff]
    rw [← integralCLM₂_apply μ (gLp n)]
    simp only [gLp, map_sub, map_smul, integralCLM₂_indicatorConstLp, smul_eq_mul,
      bLp, cLp]
    simp only [a]
    field_simp [ne_of_gt (hCrealpos n)]
    ring
  let g : ℕ → centredL2 μ := fun n => ⟨gLp n, hmem n⟩
  have hBdisjC : ∀ n, Disjoint (B n) (C n) := by
    intro n
    exact flatBall_disjoint hR (by omega : 2 * n ≠ 2 * n + 1)
  have hsuppU : ∀ n, ∀ᵐ z ∂μ, z ∉ B n ∪ C n → (gLp n : Phase → ℝ) z = 0 := by
    intro n
    have hb := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hBmeas n)
      (hμs := hBfin n) (c := (1 : ℝ))
    have hc := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hCmeas n)
      (hμs := hCfin n) (c := (1 : ℝ))
    filter_upwards [Lp.coeFn_sub (bLp n) (a n • cLp n), Lp.coeFn_smul (a n) (cLp n),
      hb, hc] with z hsubp hsmul hbz hcz hzU
    simp only [gLp, Pi.sub_apply, hsubp, Pi.smul_apply, hsmul, smul_eq_mul,
      bLp, cLp, hbz, hcz]
    rw [Set.mem_union, not_or] at hzU
    rw [Set.indicator_of_notMem hzU.1, Set.indicator_of_notMem hzU.2]
    simp
  have honeB : ∀ n, ∀ᵐ z ∂μ, z ∈ B n → (gLp n : Phase → ℝ) z = 1 := by
    intro n
    have hb := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hBmeas n)
      (hμs := hBfin n) (c := (1 : ℝ))
    have hc := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hCmeas n)
      (hμs := hCfin n) (c := (1 : ℝ))
    filter_upwards [Lp.coeFn_sub (bLp n) (a n • cLp n), Lp.coeFn_smul (a n) (cLp n),
      hb, hc] with z hsubp hsmul hbz hcz hzB
    simp only [gLp, Pi.sub_apply, hsubp, Pi.smul_apply, hsmul, smul_eq_mul,
      bLp, cLp, hbz, hcz]
    rw [Set.indicator_of_mem hzB]
    have hzC : z ∉ C n := fun hzC => Set.disjoint_left.mp (hBdisjC n) hzB hzC
    rw [Set.indicator_of_notMem hzC]
    simp
  have hgne : ∀ n, g n ≠ 0 := by
    intro n hzero
    have hglp : gLp n = 0 := congrArg Subtype.val hzero
    have hae0 : (gLp n : Phase → ℝ) =ᵐ[μ] 0 := by
      have h := Lp.ext_iff.mp hglp
      exact h.trans (Lp.coeFn_zero ℝ 2 μ)
    have hae1 := honeB n
    have hcontra : ∀ᵐ z ∂μ, z ∈ B n → (1 : ℝ) = 0 := by
      filter_upwards [hae0, hae1] with z hz0 hz1 hzB
      rw [← hz1 hzB]
      simpa using hz0
    have hnot : ∀ᵐ z ∂μ, z ∉ B n := by
      filter_upwards [hcontra] with z hz
      intro hzB
      exact one_ne_zero (hz hzB)
    have hzeroB : μ (B n) = 0 := by
      have := ae_iff.mp hnot
      simpa using this
    exact (ne_of_gt (hBpos n)) hzeroB
  have horthU : ∀ n m, n ≠ m → Disjoint (B n ∪ C n) (B m ∪ C m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro z hzn hzm
    rw [Set.mem_union] at hzn hzm
    rcases hzn with h | h <;> rcases hzm with h' | h'
    · exact Set.disjoint_left.mp (flatBall_disjoint hR (by omega : 2 * n ≠ 2 * m)) h h'
    · exact Set.disjoint_left.mp (flatBall_disjoint hR (by omega : 2 * n ≠ 2 * m + 1)) h h'
    · exact Set.disjoint_left.mp (flatBall_disjoint hR (by omega : 2 * n + 1 ≠ 2 * m)) h h'
    · exact Set.disjoint_left.mp (flatBall_disjoint hR (by omega : 2 * n + 1 ≠ 2 * m + 1)) h h'
  have horth : ∀ {n m : ℕ}, n ≠ m → ⟪g n, g m⟫_ℝ = 0 := by
    intro n m hnm
    change ⟪gLp n, gLp m⟫_ℝ = 0
    rw [L2.inner_def]
    have hzero : (fun z : Phase => ⟪(gLp n : Phase → ℝ) z, (gLp m : Phase → ℝ) z⟫_ℝ) =ᵐ[μ] 0 := by
      filter_upwards [hsuppU n, hsuppU m] with z hzn hzm
      by_cases hz : z ∈ B n ∪ C n
      · have hz' : z ∉ B m ∪ C m := fun h => Set.disjoint_left.mp (horthU n m hnm) hz h
        rw [hzm hz']
        simp
      · rw [hzn hz]
        simp
    rw [integral_congr_ae hzero]
    simp
  refine ⟨fun n => (‖g n‖⁻¹ : ℝ) • g n, ?_⟩
  constructor
  · intro n
    have hnorm : ‖g n‖ ≠ 0 := norm_ne_zero_iff.mpr (hgne n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hgne n)))]
    field_simp [hnorm]
  · intro n m hnm
    change ⟪(‖g n‖⁻¹ : ℝ) • g n, (‖g m‖⁻¹ : ℝ) • g m⟫_ℝ = 0
    rw [inner_smul_left, inner_smul_right, horth hnm, mul_zero, mul_zero]

theorem exists_countableCentredBasis_zero_closed {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    Nonempty (CountableCentredBasis (vlasovMeasure f 0)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  obtain ⟨e, he⟩ := flatProfile_exists_orthonormal_seq hf
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  haveI : TopologicalSpace.SeparableSpace (centredL2 (vlasovMeasure f 0)) := by
    infer_instance
  obtain ⟨b, hb_ortho, hb_dense⟩ :=
    exists_countable_hilbertBasis_of_orthonormal_infinite (E := centredL2 (vlasovMeasure f 0)) e he
  exact ⟨⟨b, hb_ortho, hb_dense⟩⟩

end RieszChaos.ProofsB
