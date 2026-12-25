module

public import RieszChaos.ProofsB.SoftShellBound

/-!
# Cross-time pairing bound for the regularised generator

For `r ≠ r'` in `[0,T0]`, the `L¹(μ ⊗ μ)` inner product of the attraction
kernels `regRawPulledBackKernel` at times `r` and `r'` is bounded by
`C / (d_N + |r - r'|)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}

lemma exists_dyad_le {d : ℝ} (hd : 0 < d) : ∃ J : ℕ, dyadRadius J ≤ d := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / d) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  have h2n : (2 : ℝ) ^ n * dyadRadius n = 1 := by
    unfold dyadRadius
    rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : 1 < (2 : ℝ) ^ n * d := by
    have := (div_lt_iff₀ hd).mp hn
    linarith
  have hle : (2 : ℝ) ^ n * dyadRadius n < (2 : ℝ) ^ n * d := by
    rw [h2n]; exact h1
  exact le_of_lt (lt_of_mul_lt_mul_left hle hpos.le)

/-- The minimal dyadic index with `dyadRadius J ≤ d`. -/
noncomputable def dyadCutoffIndex (d : ℝ) (hd : 0 < d) : ℕ :=
  Nat.find (exists_dyad_le hd)

lemma dyadCutoffIndex_le (d : ℝ) (hd : 0 < d) :
    dyadRadius (dyadCutoffIndex d hd) ≤ d :=
  Nat.find_spec (exists_dyad_le hd)

lemma dyadCutoffIndex_ge (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
    d < 2 * dyadRadius (dyadCutoffIndex d hd) := by
  set J := dyadCutoffIndex d hd with hJ
  have hJle : dyadRadius J ≤ d := dyadCutoffIndex_le d hd
  have hJpos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · exfalso
      rw [h0] at hJle
      simp [dyadRadius] at hJle
      linarith
    · exact hpos
  have hnot : ¬ (dyadRadius (J - 1) ≤ d) := by
    intro hle
    have hlt : J - 1 < dyadCutoffIndex d hd := by omega
    exact Nat.find_min (exists_dyad_le hd) hlt hle
  have hEq : dyadRadius (J - 1) = 2 * dyadRadius J := by
    have h := dyadRadius_succ (J - 1)
    have hEq1 : J - 1 + 1 = J := by omega
    rw [hEq1] at h
    rw [h]
    ring
  rw [← hEq]
  exact lt_of_not_ge hnot

/-- Pair-law one-time ball bound `O(a³)`. -/
lemma pair_ballSet_bound (hbase : SoftProfileCoulomb T0 f)
    (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → a ≤ 1 →
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (ballSet Φ a r) ≤
        ENNReal.ofReal (C * a ^ 3) := by
  obtain ⟨C, hC0, hC⟩ := svb_visit_bound_one_time hbase hframe
  refine ⟨C, hC0, fun r hr a ha ha1 => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase (le_trans hr.1 hr.2)
  have hmeas : MeasurableSet (ballSet Φ a r) := measurableSet_ballSet_soft hframe hr a
  have hsec : ∀ x : Phase, (vlasovMeasure f 0) (Prod.mk x ⁻¹' ballSet Φ a r) ≤
      ENNReal.ofReal (C * a ^ 3) := by
    intro x
    have hset : Prod.mk x ⁻¹' ballSet Φ a r =
        {y : Phase | ‖position (Φ r 0 y) - position (Φ r 0 x)‖ ≤ a} := by
      ext y
      simp only [ballSet, Set.mem_preimage, Set.mem_setOf_eq, relDistance, relPosition]
      constructor
      · intro h; rwa [norm_sub_rev] at h
      · intro h; rwa [norm_sub_rev]
    rw [hset]
    exact hC r hr a ha x
  calc ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (ballSet Φ a r)
      = ∫⁻ x : Phase, (vlasovMeasure f 0) (Prod.mk x ⁻¹' ballSet Φ a r) ∂(vlasovMeasure f 0) :=
        Measure.prod_apply hmeas
    _ ≤ ∫⁻ _x : Phase, ENNReal.ofReal (C * a ^ 3) ∂(vlasovMeasure f 0) := lintegral_mono hsec
    _ = ENNReal.ofReal (C * a ^ 3) := by rw [lintegral_const, measure_univ, mul_one]

/-- Pair-law two-radius ball-intersection bound (cube form). -/
lemma pair_ball_inter_cube_bound (hbase : SoftProfileCoulomb T0 f)
    (hframe : SoftVlasovFrameFields T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
            (ballSet Φ a r ∩ ballSet Φ b r') ≤
            ENNReal.ofReal (C * min (a ^ 3) (b ^ 3)) := by
  obtain ⟨C, hC0, hC⟩ := svb_visit_bound_pair_two_radius_cubes hbase hframe
  refine ⟨C, hC0, fun r hr r' hr' a ha ha1 b hb hb1 => ?_⟩
  have hset : ballSet Φ a r ∩ ballSet Φ b r' =
      {p : Phase × Phase |
        ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
        ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ b} := rfl
  rw [hset]
  exact hC r hr r' hr' a ha b hb

/-- Pair-law two-radius ball-intersection bound (short-time ratio form). -/
lemma pair_ball_inter_ratio_bound (hbase : SoftProfileCoulomb T0 f)
    (hframe : SoftVlasovFrameFields T0 f Φ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
            (ballSet Φ a r ∩ ballSet Φ b r') ≤
            ENNReal.ofReal (C * (a ^ 3 * b ^ 3 / |r' - r| ^ 3)) := by
  obtain ⟨C, hC0, hC⟩ := svb_visit_bound_pair_two_radius_ratio hbase hframe L hL0 hTaylor
  refine ⟨C, hC0, fun r hr r' hr' hrr hLs a ha ha1 b hb hb1 => ?_⟩
  have hset : ballSet Φ a r ∩ ballSet Φ b r' =
      {p : Phase × Phase |
        ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
        ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ b} := rfl
  rw [hset]
  exact hC r hr r' hr' hrr hLs a ha ha1 b hb hb1


lemma abs_regRaw_le_inv_sq (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {B : ℝ} (hB : 0 ≤ B)
    {t : ℝ} (hψ : ∀ z : Phase, ‖velocityScore f t (Φ t 0 z)‖ ≤ B) (z z' : Phase) :
    |regRawPulledBackKernel χ R f Φ t z z'| ≤ B * R ^ (-2 : ℝ) := by
  unfold regRawPulledBackKernel
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  calc |⟪velocityScore f t (Φ t 0 z),
        regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))⟫_ℝ|
      ≤ ‖velocityScore f t (Φ t 0 z)‖ *
          ‖regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ B * R ^ (-2 : ℝ) :=
        mul_le_mul (hψ z) (pr_regKernel_bound hα hχ hR _) (norm_nonneg _) hB

lemma integral_indicator_one_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) {s : Set X}
    (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real s := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

lemma indicator_mul_indicator_one {X : Type*} {s t : Set X} (x : X) :
    s.indicator (fun _ => (1 : ℝ)) x * t.indicator (fun _ => (1 : ℝ)) x =
      (s ∩ t).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ s ∩ t
  · rw [Set.mem_inter_iff] at hx
    simp [Set.indicator, hx.1, hx.2]
  · rw [Set.indicator_of_notMem hx]
    by_cases h1 : x ∈ s
    · by_cases h2 : x ∈ t
      · exfalso; exact hx ⟨h1, h2⟩
      · simp [Set.indicator, h1, h2]
    · simp [Set.indicator, h1]

set_option maxHeartbeats 700000 in
/-- **Cross-time pairing bound** of the regularised attraction kernel
(short time separation `L h² ≤ 1`), with the coefficient exposed for use in
uniform-in-`N` arguments. -/
lemma regRaw_cross_integral_bound
    {σ : ℝ} (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) (hχ : SmoothCutoff χ) (hσ0 : 0 < σ) {N : ℕ} (hN : 1 < N)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    (B Cb Cc Cr : ℝ) (hB0 : 0 ≤ B)
    (hBscore : ∀ r ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f r z‖ ≤ B)
    (hCb0 : 0 ≤ Cb) (hCc0 : 0 ≤ Cc) (hCr0 : 0 ≤ Cr)
    (hCb : ∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → a ≤ 1 →
      (vlasovMeasure f 0).prod (vlasovMeasure f 0) (ballSet Φ a r) ≤
        ENNReal.ofReal (Cb * a ^ 3))
    (hCc : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 →
      (vlasovMeasure f 0).prod (vlasovMeasure f 0)
          (ballSet Φ a r ∩ ballSet Φ b r') ≤
        ENNReal.ofReal (Cc * min (a ^ 3) (b ^ 3)))
    (hCr : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 →
      (vlasovMeasure f 0).prod (vlasovMeasure f 0)
          (ballSet Φ a r ∩ ballSet Φ b r') ≤
        ENNReal.ofReal (Cr * (a ^ 3 * b ^ 3 / |r' - r| ^ 3))) :
    ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, r ≠ r' →
      L * |r - r'| ^ 2 ≤ 1 →
      ∫ p : Phase × Phase, |regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r p.1 p.2 *
          regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r' p.1 p.2|
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
        B ^ 2 * (1 + T0) * (1 + 2576 * max Cb (max Cc Cr)) /
          (softCutoffScale σ N + |r - r'|) := by
  set μ := vlasovMeasure f 0 with hμdef
  set μp := μ.prod μ with hμpdef
  haveI hμprob : IsProbabilityMeasure μ :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  haveI hμpprob : IsProbabilityMeasure μp := by
    rw [hμpdef]; infer_instance
  set Cv := max Cc Cr with hCvdef
  have hCv0 : 0 ≤ Cv := le_trans hCc0 (le_max_left _ _)
  have hCcle : Cc ≤ Cv := le_max_left _ _
  have hCrle : Cr ≤ Cv := le_max_right _ _
  set C0 := max Cb Cv with hC0def
  have hC00 : 0 ≤ C0 := le_trans hCb0 (le_max_left _ _)
  have hCble : Cb ≤ C0 := le_max_left _ _
  have hCvle : Cv ≤ C0 := le_max_right _ _
  set d := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (by omega)
  have hd1 : d < 1 := softCutoffScale_lt_one hσ0 hN
  set J := dyadCutoffIndex d hd0 with hJdef
  have hJle : dyadRadius J ≤ d := dyadCutoffIndex_le d hd0
  have hJge : d < 2 * dyadRadius J := dyadCutoffIndex_ge d hd0 hd1
  intro r hr r' hr' hne hshort
  set h := |r - r'| with hhdef
  have hhpos : 0 < h := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hshort' : L * h ^ 2 ≤ 1 := by rwa [hhdef]
  have hψr : ∀ z : Phase, ‖velocityScore f r (Φ r 0 z)‖ ≤ B := fun z => hBscore r hr (Φ r 0 z)
  have hψr' : ∀ z : Phase, ‖velocityScore f r' (Φ r' 0 z)‖ ≤ B := fun z => hBscore r' hr' (Φ r' 0 z)
  -- the comparison function
  let F : ℝ → Phase × Phase → ℝ := fun t p =>
    Set.indicator {q : Phase × Phase | 1 < relDistance Φ t q} (fun _ => (1 : ℝ)) p +
      ∑ j ∈ Finset.range J,
        (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p
  have hF_nonneg : ∀ t p, 0 ≤ F t p := by
    intro t p
    have h1 : 0 ≤ Set.indicator {q : Phase × Phase | 1 < relDistance Φ t q} (fun _ => (1 : ℝ)) p :=
      indicator_nonneg_real p
    have h2 : 0 ≤ ∑ j ∈ Finset.range J,
        (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (indicator_nonneg_real p)
    linarith
  have hpw : ∀ p : Phase × Phase,
      |regRawPulledBackKernel χ d f Φ r p.1 p.2 * regRawPulledBackKernel χ d f Φ r' p.1 p.2| ≤
        B ^ 2 * (F r p * F r' p) := by
    intro p
    have h1 := abs_regRaw_le_far_add_shells (f := f) (Φ := Φ) (χ := χ) hχ hd0 hJle hB0 hψr p.1 p.2
    have h2 := abs_regRaw_le_far_add_shells (f := f) (Φ := Φ) (χ := χ) hχ hd0 hJle hB0 hψr' p.1 p.2
    have hF1 : (0 : ℝ) ≤ B * F r p := mul_nonneg hB0 (hF_nonneg r p)
    rw [abs_mul]
    calc |regRawPulledBackKernel χ d f Φ r p.1 p.2| *
          |regRawPulledBackKernel χ d f Φ r' p.1 p.2|
        ≤ (B * F r p) * (B * F r' p) :=
          mul_le_mul h1 h2 (abs_nonneg _) hF1
      _ = B ^ 2 * (F r p * F r' p) := by ring
  -- measurability and boundedness of F
  have hF_meas : ∀ t ∈ softTimeInterval T0, Measurable (F t) := by
    intro t ht
    have hfar : MeasurableSet {q : Phase × Phase | 1 < relDistance Φ t q} := by
      exact (relDistance_continuous_soft hframe ht).measurable measurableSet_Ioi
    have hsum : Measurable (fun p : Phase × Phase => ∑ j ∈ Finset.range J,
        (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p) := by
      refine Finset.measurable_sum _ fun j _ => ?_
      exact (measurable_const.mul
        (measurable_const.indicator (measurableSet_shellSet_soft hframe ht (dyadRadius j))))
    exact (measurable_const.indicator hfar).add hsum
  have hF_le : ∀ t ∈ softTimeInterval T0, ∀ p : Phase × Phase,
      F t p ≤ 1 + ∑ j ∈ Finset.range J, (4 : ℝ) ^ (j + 1) := by
    intro t ht p
    have hind1 : Set.indicator {q : Phase × Phase | 1 < relDistance Φ t q} (fun _ => (1 : ℝ)) p ≤ 1 := by
      by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ t q}
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]
    have hind2 : ∀ j ∈ Finset.range J,
        (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p ≤
          (4 : ℝ) ^ (j + 1) := by
      intro j _
      have hle1 : Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p ≤ 1 := by
        by_cases hp : p ∈ shellSet Φ (dyadRadius j) t
        · simp [Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp]
      have hnn : 0 ≤ Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p :=
        indicator_nonneg_real p
      calc (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p
          ≤ (4 : ℝ) ^ (j + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (4 : ℝ) ^ (j + 1) := mul_one _
    have := Finset.sum_le_sum hind2
    simp only [F]
    linarith
  set M : ℝ := 1 + ∑ j ∈ Finset.range J, (4 : ℝ) ^ (j + 1) with hMdef
  have hM0 : 0 ≤ M := by
    have : (0 : ℝ) ≤ ∑ j ∈ Finset.range J, (4 : ℝ) ^ (j + 1) := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hmeas_prod : AEStronglyMeasurable (fun p : Phase × Phase => F r p * F r' p) μp :=
    ((hF_meas r hr).mul (hF_meas r' hr')).aestronglyMeasurable
  have hInt_comp : Integrable (fun p : Phase × Phase => B ^ 2 * (F r p * F r' p)) μp := by
    refine Integrable.of_bound (hmeas_prod.const_mul _) (B ^ 2 * (M * M)) (Eventually.of_forall fun p => ?_)
    have h1 : F r p ≤ M := by rw [hMdef]; exact hF_le r hr p
    have h2 : F r' p ≤ M := by rw [hMdef]; exact hF_le r' hr' p
    have h1n := hF_nonneg r p
    have h2n := hF_nonneg r' p
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : F r p * F r' p ≤ M * M := mul_le_mul h1 h2 h2n hM0
    have := mul_le_mul_of_nonneg_left this (sq_nonneg B)
    linarith
  have hInt_abs : Integrable (fun p : Phase × Phase =>
      |regRawPulledBackKernel χ d f Φ r p.1 p.2 * regRawPulledBackKernel χ d f Φ r' p.1 p.2|) μp := by
    refine Integrable.of_bound ?_ (B ^ 2 * (M * M)) (Eventually.of_forall fun p => ?_)
    · have hm1 : AEStronglyMeasurable
          (fun p : Phase × Phase => regRawPulledBackKernel χ d f Φ r p.1 p.2) μp :=
        (regRaw_measurable_time hbase hframe hT0 hχ hd0 hr).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable
          (fun p : Phase × Phase => regRawPulledBackKernel χ d f Φ r' p.1 p.2) μp :=
        (regRaw_measurable_time hbase hframe hT0 hχ hd0 hr').aestronglyMeasurable
      exact Continuous.comp_aestronglyMeasurable continuous_abs (hm1.mul hm2)
    · rw [Real.norm_eq_abs, abs_abs]
      have h1 := hpw p
      have h2 : F r p * F r' p ≤ M * M := by
        refine mul_le_mul ?_ ?_ (hF_nonneg r' p) hM0
        · rw [hMdef]; exact hF_le r hr p
        · rw [hMdef]; exact hF_le r' hr' p
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg B)
      linarith
  -- the main comparison
  have hstep1 : ∫ p : Phase × Phase,
      |regRawPulledBackKernel χ d f Φ r p.1 p.2 * regRawPulledBackKernel χ d f Φ r' p.1 p.2|
        ∂μp ≤
      ∫ p : Phase × Phase, B ^ 2 * (F r p * F r' p) ∂μp :=
    integral_mono hInt_abs hInt_comp hpw
  rw [integral_const_mul] at hstep1
  -- shell decomposition bounds
  have hshell_meas : ∀ j : ℕ, MeasurableSet (shellSet Φ (dyadRadius j) r) :=
    fun j => measurableSet_shellSet_soft hframe hr (dyadRadius j)
  have hshell'_meas : ∀ j : ℕ, MeasurableSet (shellSet Φ (dyadRadius j) r') :=
    fun j => measurableSet_shellSet_soft hframe hr' (dyadRadius j)
  have hfar_meas : MeasurableSet {q : Phase × Phase | 1 < relDistance Φ r q} :=
    (relDistance_continuous_soft hframe hr).measurable measurableSet_Ioi
  have hfar'_meas : MeasurableSet {q : Phase × Phase | 1 < relDistance Φ r' q} :=
    (relDistance_continuous_soft hframe hr').measurable measurableSet_Ioi
  -- individual bounds
  have hfar_bound : ∫ p : Phase × Phase,
      Set.indicator {q : Phase × Phase | 1 < relDistance Φ r q} (fun _ => (1 : ℝ)) p *
        Set.indicator {q : Phase × Phase | 1 < relDistance Φ r' q} (fun _ => (1 : ℝ)) p ∂μp ≤ 1 := by
    have h := integral_indicator_one_eq μp (hfar_meas.inter hfar'_meas)
    have hcongr : (fun p : Phase × Phase =>
        Set.indicator {q : Phase × Phase | 1 < relDistance Φ r q} (fun _ => (1 : ℝ)) p *
          Set.indicator {q : Phase × Phase | 1 < relDistance Φ r' q} (fun _ => (1 : ℝ)) p) =
        (fun p : Phase × Phase =>
          ({q : Phase × Phase | 1 < relDistance Φ r q} ∩
            {q : Phase × Phase | 1 < relDistance Φ r' q}).indicator (fun _ => (1 : ℝ)) p) := by
      funext p; exact indicator_mul_indicator_one p
    rw [hcongr, h]
    have hle1 : μp.real ({q : Phase × Phase | 1 < relDistance Φ r q} ∩
        {q : Phase × Phase | 1 < relDistance Φ r' q}) ≤ 1 := by
      rw [Measure.real]
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num : (0:ℝ) ≤ 1) ?_
      rw [ENNReal.ofReal_one, ← measure_univ (μ := μp)]
      exact measure_mono (Set.subset_univ _)
    exact hle1
  -- ball bounds for shells
  have hball_r : ∀ j ∈ Finset.range J,
      μp.real (shellSet Φ (dyadRadius j) r) ≤ C0 * (dyadRadius j) ^ 3 := by
    intro j hj
    have ha0 : 0 < dyadRadius j := dyadRadius_pos j
    have ha1 : dyadRadius j ≤ 1 := dyadRadius_le_one j
    have hsub : shellSet Φ (dyadRadius j) r ⊆ ballSet Φ (dyadRadius j) r := fun p hp => hp.2
    have h1 : μp.real (shellSet Φ (dyadRadius j) r) ≤ μp.real (ballSet Φ (dyadRadius j) r) := by
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have h2 : μp.real (ballSet Φ (dyadRadius j) r) ≤ Cb * (dyadRadius j) ^ 3 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hCb r hr (dyadRadius j) ha0 ha1)
    have h3 : Cb * (dyadRadius j) ^ 3 ≤ C0 * (dyadRadius j) ^ 3 :=
      mul_le_mul_of_nonneg_right hCble (by positivity)
    linarith
  have hball_r' : ∀ j ∈ Finset.range J,
      μp.real (shellSet Φ (dyadRadius j) r') ≤ C0 * (dyadRadius j) ^ 3 := by
    intro j hj
    have ha0 : 0 < dyadRadius j := dyadRadius_pos j
    have ha1 : dyadRadius j ≤ 1 := dyadRadius_le_one j
    have hsub : shellSet Φ (dyadRadius j) r' ⊆ ballSet Φ (dyadRadius j) r' := fun p hp => hp.2
    have h1 : μp.real (shellSet Φ (dyadRadius j) r') ≤ μp.real (ballSet Φ (dyadRadius j) r') := by
      rw [Measure.real, Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have h2 : μp.real (ballSet Φ (dyadRadius j) r') ≤ Cb * (dyadRadius j) ^ 3 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hCb r' hr' (dyadRadius j) ha0 ha1)
    have h3 : Cb * (dyadRadius j) ^ 3 ≤ C0 * (dyadRadius j) ^ 3 :=
      mul_le_mul_of_nonneg_right hCble (by positivity)
    linarith
  -- expansion of the integral of `F r * F r'`
  set fr : Phase × Phase → ℝ :=
    Set.indicator {q : Phase × Phase | 1 < relDistance Φ r q} (fun _ => (1 : ℝ)) with hfrdef
  set fr' : Phase × Phase → ℝ :=
    Set.indicator {q : Phase × Phase | 1 < relDistance Φ r' q} (fun _ => (1 : ℝ)) with hfr'def
  set G : Phase × Phase → ℝ := fun p => ∑ j ∈ Finset.range J,
    (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) p with hGdef
  set G' : Phase × Phase → ℝ := fun p => ∑ j ∈ Finset.range J,
    (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) r') (fun _ => (1 : ℝ)) p with hG'def
  have hG_meas : Measurable G := by
    refine Finset.measurable_sum _ fun j hj => ?_
    exact measurable_const.mul (measurable_const.indicator (hshell_meas j))
  have hG'_meas : Measurable G' := by
    refine Finset.measurable_sum _ fun j hj => ?_
    exact measurable_const.mul (measurable_const.indicator (hshell'_meas j))
  have hFr : F r = fun p => fr p + G p := rfl
  have hFr' : F r' = fun p => fr' p + G' p := rfl
  have hGG : ∫ p : Phase × Phase, G p * G' p ∂μp =
      ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
        (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
          μp.real (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r')) := by
    have hfunc : (fun p : Phase × Phase => G p * G' p) =
        fun p => ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
          (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
            (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
              (fun _ => (1 : ℝ)) p) := by
      funext p
      simp only [G, G', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← indicator_mul_indicator_one p]
      ring
    rw [hfunc]
    have hint : ∀ j ∈ Finset.range J, ∀ k ∈ Finset.range J,
        Integrable (fun p : Phase × Phase =>
          (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
            (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
              (fun _ => (1 : ℝ)) p)) μp := by
      intro j hj k hk
      refine (Integrable.of_bound ?_ ((4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (k + 1)) (Eventually.of_forall fun p => ?_))
      · exact (measurable_const.mul (measurable_const.mul
          (measurable_const.indicator ((hshell_meas j).inter (hshell'_meas k))))).aestronglyMeasurable
      · have hind : (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
            (fun _ => (1 : ℝ)) p ∈ Set.Icc (0 : ℝ) 1 := by
          by_cases hp : p ∈ shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r'
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have hind' : (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
            (fun _ => (1 : ℝ)) p ≤ 1 := hind.2
        have hnn : (0 : ℝ) ≤ (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
            (fun _ => (1 : ℝ)) p := hind.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hnn))]
        have hinner : (4 : ℝ) ^ (k + 1) *
            (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
              (fun _ => (1 : ℝ)) p ≤ (4 : ℝ) ^ (k + 1) := by
          have h := mul_le_mul_of_nonneg_left hind' (by positivity : (0:ℝ) ≤ (4:ℝ)^(k+1))
          rwa [mul_one] at h
        exact mul_le_mul_of_nonneg_left hinner (by positivity : (0:ℝ) ≤ (4:ℝ)^(j+1))
    have hint_outer : ∀ j ∈ Finset.range J,
        Integrable (fun p : Phase × Phase => ∑ k ∈ Finset.range J,
          (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
            (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
              (fun _ => (1 : ℝ)) p)) μp := by
      intro j hj
      refine Integrable.of_bound ?_ (∑ k ∈ Finset.range J, (4:ℝ)^(j+1) * (4:ℝ)^(k+1))
        (Eventually.of_forall fun p => ?_)
      · exact (Finset.measurable_sum _ fun k hk =>
          (measurable_const.mul (measurable_const.mul
            (measurable_const.indicator ((hshell_meas j).inter (hshell'_meas k)))))).aestronglyMeasurable
      · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range J,
            (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
              (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
                (fun _ => (1 : ℝ)) p) :=
          Finset.sum_nonneg fun k hk => mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (indicator_nonneg_real p))
        rw [Real.norm_eq_abs, abs_of_nonneg hsum_nn]
        · refine Finset.sum_le_sum fun k hk => ?_
          have hind : (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
              (fun _ => (1 : ℝ)) p ∈ Set.Icc (0 : ℝ) 1 := by
            by_cases hp : p ∈ shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r'
            · simp [Set.indicator_of_mem hp]
            · simp [Set.indicator_of_notMem hp]
          have hinner : (4 : ℝ) ^ (k + 1) *
              (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r').indicator
                (fun _ => (1 : ℝ)) p ≤ (4 : ℝ) ^ (k + 1) := by
            have h := mul_le_mul_of_nonneg_left hind.2 (by positivity : (0:ℝ) ≤ (4:ℝ)^(k+1))
            rwa [mul_one] at h
          exact mul_le_mul_of_nonneg_left hinner (by positivity : (0:ℝ) ≤ (4:ℝ)^(j+1))
    rw [integral_finsetSum (Finset.range J) hint_outer]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum (Finset.range J) (fun k hk => hint j hj k hk)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, integral_const_mul, integral_indicator_one_eq μp
      ((hshell_meas j).inter (hshell'_meas k))]
  -- the single `G` integrals
  have hG_eq : ∫ p : Phase × Phase, G p ∂μp =
      ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * μp.real (shellSet Φ (dyadRadius k) r) := by
    have hfunc : G = fun p : Phase × Phase => ∑ k ∈ Finset.range J,
        (4 : ℝ) ^ (k + 1) * (shellSet Φ (dyadRadius k) r).indicator (fun _ => (1 : ℝ)) p := by
      funext p; simp only [G]
    rw [hfunc]
    rw [integral_finsetSum (Finset.range J) (fun k hk => ?_)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_const_mul, integral_indicator_one_eq μp (hshell_meas k)]
    · refine Integrable.of_bound
        ((measurable_const.mul (measurable_const.indicator (hshell_meas k))).aestronglyMeasurable)
        ((4 : ℝ) ^ (k + 1)) (Eventually.of_forall fun p => ?_)
      have hind : (shellSet Φ (dyadRadius k) r).indicator (fun _ => (1 : ℝ)) p ∈ Set.Icc (0:ℝ) 1 := by
        by_cases hp : p ∈ shellSet Φ (dyadRadius k) r
        · simp [Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hind.1)]
      simpa using mul_le_mul_of_nonneg_left hind.2 (by positivity : (0:ℝ) ≤ (4:ℝ)^(k+1))
  have hG'_eq : ∫ p : Phase × Phase, G' p ∂μp =
      ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * μp.real (shellSet Φ (dyadRadius k) r') := by
    have hfunc : G' = fun p : Phase × Phase => ∑ k ∈ Finset.range J,
        (4 : ℝ) ^ (k + 1) * (shellSet Φ (dyadRadius k) r').indicator (fun _ => (1 : ℝ)) p := by
      funext p; simp only [G']
    rw [hfunc]
    rw [integral_finsetSum (Finset.range J) (fun k hk => ?_)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_const_mul, integral_indicator_one_eq μp (hshell'_meas k)]
    · refine Integrable.of_bound
        ((measurable_const.mul (measurable_const.indicator (hshell'_meas k))).aestronglyMeasurable)
        ((4 : ℝ) ^ (k + 1)) (Eventually.of_forall fun p => ?_)
      have hind : (shellSet Φ (dyadRadius k) r').indicator (fun _ => (1 : ℝ)) p ∈ Set.Icc (0:ℝ) 1 := by
        by_cases hp : p ∈ shellSet Φ (dyadRadius k) r'
        · simp [Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hind.1)]
      simpa using mul_le_mul_of_nonneg_left hind.2 (by positivity : (0:ℝ) ≤ (4:ℝ)^(k+1))
  -- sum of dyadic radii
  have hsum_dyad : ∑ k ∈ Finset.range J, dyadRadius k ≤ 2 := by
    have h := svb_sum_dyad_Ico_le 0 J
    simpa [dyadRadius] using h
  have h4sum : ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * (dyadRadius k) ^ 3 ≤ 8 := by
    have h1 : ∀ k, (4 : ℝ) ^ (k + 1) * (dyadRadius k) ^ 3 = 4 * dyadRadius k :=
      fun k => svb_pow4_mul_dyad_cube k
    simp_rw [h1]
    rw [← Finset.mul_sum]
    linarith
  have hG_bound : ∫ p : Phase × Phase, G p ∂μp ≤ 8 * C0 := by
    rw [hG_eq]
    calc ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * μp.real (shellSet Φ (dyadRadius k) r)
        ≤ ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * (C0 * (dyadRadius k) ^ 3) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (hball_r k hk) (by positivity)
      _ = C0 * ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * (dyadRadius k) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_; ring
      _ ≤ C0 * 8 := mul_le_mul_of_nonneg_left h4sum hC00
      _ = 8 * C0 := by ring
  have hG'_bound : ∫ p : Phase × Phase, G' p ∂μp ≤ 8 * C0 := by
    rw [hG'_eq]
    calc ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * μp.real (shellSet Φ (dyadRadius k) r')
        ≤ ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * (C0 * (dyadRadius k) ^ 3) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (hball_r' k hk) (by positivity)
      _ = C0 * ∑ k ∈ Finset.range J, (4 : ℝ) ^ (k + 1) * (dyadRadius k) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_; ring
      _ ≤ C0 * 8 := mul_le_mul_of_nonneg_left h4sum hC00
      _ = 8 * C0 := by ring
  -- ratio bound on the double shell sum
  have hGG_ratio (hratio : L * h ^ 2 ≤ 1) :
      ∫ p : Phase × Phase, G p * G' p ∂μp ≤ C0 * (1536 / (d + h)) := by
    rw [hGG]
    have hterm : ∀ j ∈ Finset.range J, ∀ k ∈ Finset.range J,
        μp.real (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r') ≤
          Cv * min ((dyadRadius j) ^ 3) (min ((dyadRadius k) ^ 3)
            ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3)) := by
      intro j hj k hk
      have ha0 : 0 < dyadRadius j := dyadRadius_pos j
      have ha1 : dyadRadius j ≤ 1 := dyadRadius_le_one j
      have hb0 : 0 < dyadRadius k := dyadRadius_pos k
      have hb1 : dyadRadius k ≤ 1 := dyadRadius_le_one k
      have hsub : shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r' ⊆
          ballSet Φ (dyadRadius j) r ∩ ballSet Φ (dyadRadius k) r' := by
        intro p hp; exact ⟨hp.1.2, hp.2.2⟩
      have h1 : μp.real (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r') ≤
          μp.real (ballSet Φ (dyadRadius j) r ∩ ballSet Φ (dyadRadius k) r') := by
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      have h2 : μp (ballSet Φ (dyadRadius j) r ∩ ballSet Φ (dyadRadius k) r') ≤
          ENNReal.ofReal (Cr * ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3)) := by
        have hh' : h = |r' - r| := by rw [hhdef, abs_sub_comm]
        exact hCr r hr r' hr' hne (by rwa [← hh']) (dyadRadius j) ha0 ha1 (dyadRadius k) hb0 hb1
      have hA : μp.real (ballSet Φ (dyadRadius j) r ∩ ballSet Φ (dyadRadius k) r') ≤
          Cr * ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3) := by
        have hh2 : μp.real (ballSet Φ (dyadRadius j) r ∩ ballSet Φ (dyadRadius k) r') ≤
            Cr * ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3) :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) h2
        have heq : |r' - r| = h := by rw [hhdef, abs_sub_comm]
        rwa [heq] at hh2
      have h2c : μp (ballSet Φ (dyadRadius j) r ∩ ballSet Φ (dyadRadius k) r') ≤
          ENNReal.ofReal (Cc * min ((dyadRadius j) ^ 3) ((dyadRadius k) ^ 3)) :=
        hCc r hr r' hr' (dyadRadius j) ha0 ha1 (dyadRadius k) hb0 hb1
      have hB : μp.real (ballSet Φ (dyadRadius j) r ∩ ballSet Φ (dyadRadius k) r') ≤
          Cc * min ((dyadRadius j) ^ 3) ((dyadRadius k) ^ 3) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) h2c
      have hA' : μp.real (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r') ≤
          Cv * ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3) :=
        h1.trans (hA.trans (mul_le_mul_of_nonneg_right hCrle (by positivity)))
      have hB' : μp.real (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r') ≤
          Cv * min ((dyadRadius j) ^ 3) ((dyadRadius k) ^ 3) :=
        h1.trans (hB.trans (mul_le_mul_of_nonneg_right hCcle (by positivity)))
      have hminswap : min ((dyadRadius j) ^ 3) (min ((dyadRadius k) ^ 3)
            ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3)) =
          min (min ((dyadRadius j) ^ 3) ((dyadRadius k) ^ 3))
            ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3) :=
        (min_assoc _ _ _).symm
      rw [hminswap, min_comm]
      rcases le_total ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3)
          (min ((dyadRadius j) ^ 3) ((dyadRadius k) ^ 3)) with hle | hle
      · rw [min_eq_left hle]; exact hA'
      · rw [min_eq_right hle]; exact hB'
    calc ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
          (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
            μp.real (shellSet Φ (dyadRadius j) r ∩ shellSet Φ (dyadRadius k) r'))
        ≤ ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
          (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
            (Cv * min ((dyadRadius j) ^ 3) (min ((dyadRadius k) ^ 3)
              ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3)))) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hterm j hj k hk) (by positivity))
            (by positivity)
      _ = Cv * ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
          (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
            min ((dyadRadius j) ^ 3) (min ((dyadRadius k) ^ 3)
              ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          ring
      _ ≤ Cv * (1536 / (d + h)) :=
          mul_le_mul_of_nonneg_left (svb_dyadic_double_sum_bound hd0 hhpos J hJle hJge) hCv0
      _ ≤ C0 * (1536 / (d + h)) :=
          mul_le_mul_of_nonneg_right hCvle
            (by
              have h1 : 0 < d + h := by linarith
              positivity)
  -- assemble: integral of `F r * F r'`
  have hInt_F : ∫ p : Phase × Phase, F r p * F r' p ∂μp =
      (∫ p : Phase × Phase, fr p * fr' p ∂μp) + (∫ p : Phase × Phase, fr p * G' p ∂μp) +
        (∫ p : Phase × Phase, G p * fr' p ∂μp) + (∫ p : Phase × Phase, G p * G' p ∂μp) := by
    have hpt : ∀ p : Phase × Phase, F r p * F r' p =
        fr p * fr' p + fr p * G' p + G p * fr' p + G p * G' p := by
      intro p
      have h1 : F r p = fr p + G p := rfl
      have h2 : F r' p = fr' p + G' p := rfl
      rw [h1, h2]; ring
    have hq1 : Integrable (fun p : Phase × Phase => fr p * fr' p) μp := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p => ?_)
      · exact ((measurable_const.indicator hfar_meas).mul
          (measurable_const.indicator hfar'_meas)).aestronglyMeasurable
      · have h1 : fr p ∈ Set.Icc (0:ℝ) 1 := by
          simp only [fr]
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have h2 : fr' p ∈ Set.Icc (0:ℝ) 1 := by
          simp only [fr']
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        exact mul_le_one₀ h1.2 h2.1 h2.2
    have hq2 : Integrable (fun p : Phase × Phase => fr p * G' p) μp := by
      refine Integrable.of_bound ?_ M (Eventually.of_forall fun p => ?_)
      · exact ((measurable_const.indicator hfar_meas).mul hG'_meas).aestronglyMeasurable
      · have h1 : fr p ∈ Set.Icc (0:ℝ) 1 := by
          simp only [fr]
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have h2 : G' p ≤ M := by
          have : F r' p = fr' p + G' p := rfl
          have hnn : 0 ≤ fr' p := by
            simp only [fr']
            by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
            · simp [Set.indicator_of_mem hp]
            · simp [Set.indicator_of_notMem hp]
          have := hF_le r' hr' p
          rw [hMdef]; linarith
        have hG'nn : 0 ≤ G' p := by
          simp only [G']
          exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 hG'nn)]
        calc fr p * G' p ≤ 1 * M := mul_le_mul h1.2 h2 hG'nn (by norm_num)
          _ = M := one_mul M
    have hq3 : Integrable (fun p : Phase × Phase => G p * fr' p) μp := by
      refine Integrable.of_bound ?_ M (Eventually.of_forall fun p => ?_)
      · exact (hG_meas.mul (measurable_const.indicator hfar'_meas)).aestronglyMeasurable
      · have h2 : fr' p ∈ Set.Icc (0:ℝ) 1 := by
          simp only [fr']
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have h1 : G p ≤ M := by
          have : F r p = fr p + G p := rfl
          have hnn : 0 ≤ fr p := by
            simp only [fr]
            by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
            · simp [Set.indicator_of_mem hp]
            · simp [Set.indicator_of_notMem hp]
          have := hF_le r hr p
          rw [hMdef]; linarith
        have hGnn : 0 ≤ G p := by
          simp only [G]
          exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hGnn h2.1)]
        calc G p * fr' p ≤ M * 1 := mul_le_mul h1 h2.2 h2.1 hM0
          _ = M := mul_one M
    have hq4 : Integrable (fun p : Phase × Phase => G p * G' p) μp := by
      refine Integrable.of_bound ?_ (M * M) (Eventually.of_forall fun p => ?_)
      · exact (hG_meas.mul hG'_meas).aestronglyMeasurable
      · have h1 : G p ≤ M := by
          have : F r p = fr p + G p := rfl
          have hnn : 0 ≤ fr p := by
            simp only [fr]
            by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
            · simp [Set.indicator_of_mem hp]
            · simp [Set.indicator_of_notMem hp]
          have := hF_le r hr p
          rw [hMdef]; linarith
        have h2 : G' p ≤ M := by
          have : F r' p = fr' p + G' p := rfl
          have hnn : 0 ≤ fr' p := by
            simp only [fr']
            by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
            · simp [Set.indicator_of_mem hp]
            · simp [Set.indicator_of_notMem hp]
          have := hF_le r' hr' p
          rw [hMdef]; linarith
        have hGnn : 0 ≤ G p := by
          simp only [G]
          exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
        have hG'nn : 0 ≤ G' p := by
          simp only [G']
          exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hGnn hG'nn)]
        exact mul_le_mul h1 h2 hG'nn hM0
    calc ∫ p : Phase × Phase, F r p * F r' p ∂μp
        = ∫ p : Phase × Phase, (fr p * fr' p + fr p * G' p + G p * fr' p + G p * G' p) ∂μp := by
          exact integral_congr_ae (Eventually.of_forall hpt)
      _ = (∫ p, fr p * fr' p ∂μp) + (∫ p, fr p * G' p ∂μp) +
            (∫ p, G p * fr' p ∂μp) + (∫ p, G p * G' p ∂μp) := by
          have h123 : Integrable (fun p : Phase × Phase =>
              fr p * fr' p + fr p * G' p + G p * fr' p) μp := (hq1.add hq2).add hq3
          rw [integral_add (f := fun p : Phase × Phase => fr p * fr' p + fr p * G' p + G p * fr' p)
              (g := fun p : Phase × Phase => G p * G' p) h123 hq4]
          rw [integral_add (f := fun p : Phase × Phase => fr p * fr' p + fr p * G' p)
              (g := fun p : Phase × Phase => G p * fr' p) (hq1.add hq2) hq3]
          rw [integral_add (f := fun p : Phase × Phase => fr p * fr' p)
              (g := fun p : Phase × Phase => fr p * G' p) hq1 hq2]
  -- bound the two mixed terms using `G ≥ 0` and `fr ≤ 1`
  have hmix1 : ∫ p : Phase × Phase, fr p * G' p ∂μp ≤ 8 * C0 := by
    have hle : ∀ p : Phase × Phase, fr p * G' p ≤ G' p := by
      intro p
      have h1 : fr p ≤ 1 := by
        simp only [fr]
        by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
        · simp [Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp]
      have hnn : 0 ≤ G' p := by
        simp only [G']
        exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
      nlinarith [mul_le_mul_of_nonneg_right h1 hnn]
    have hint1 : Integrable (fun p : Phase × Phase => G' p) μp := by
      refine Integrable.of_bound hG'_meas.aestronglyMeasurable M
        (Eventually.of_forall fun p => ?_)
      have h2 : G' p ≤ M := by
        have : F r' p = fr' p + G' p := rfl
        have hnn : 0 ≤ fr' p := by
          simp only [fr']
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have := hF_le r' hr' p
        rw [hMdef]; linarith
      have hnn : 0 ≤ G' p := by
        simp only [G']
        exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact h2
    have hint2 : Integrable (fun p : Phase × Phase => fr p * G' p) μp := by
      refine Integrable.of_bound ?_ M (Eventually.of_forall fun p => ?_)
      · exact ((measurable_const.indicator hfar_meas).mul hG'_meas).aestronglyMeasurable
      · have h1 : fr p ≤ 1 := by
          simp only [fr]
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have h1n : 0 ≤ fr p := by
          simp only [fr]
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have h2 : G' p ≤ M := by
          have : F r' p = fr' p + G' p := rfl
          have hnn : 0 ≤ fr' p := by
            simp only [fr']
            by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
            · simp [Set.indicator_of_mem hp]
            · simp [Set.indicator_of_notMem hp]
          have := hF_le r' hr' p
          rw [hMdef]; linarith
        have hnn : 0 ≤ G' p := by
          simp only [G']
          exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1n hnn)]
        calc fr p * G' p ≤ 1 * M := mul_le_mul h1 h2 hnn (by norm_num)
          _ = M := one_mul M
    calc ∫ p, fr p * G' p ∂μp ≤ ∫ p, G' p ∂μp := integral_mono hint2 hint1 hle
      _ ≤ 8 * C0 := hG'_bound
  have hmix2 : ∫ p : Phase × Phase, G p * fr' p ∂μp ≤ 8 * C0 := by
    have hle : ∀ p : Phase × Phase, G p * fr' p ≤ G p := by
      intro p
      have h2 : fr' p ≤ 1 := by
        simp only [fr']
        by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
        · simp [Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp]
      have hnn : 0 ≤ G p := by
        simp only [G]
        exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
      nlinarith [mul_le_mul_of_nonneg_left h2 hnn]
    have hint1 : Integrable (fun p : Phase × Phase => G p) μp := by
      refine Integrable.of_bound hG_meas.aestronglyMeasurable M
        (Eventually.of_forall fun p => ?_)
      have h2 : G p ≤ M := by
        have : F r p = fr p + G p := rfl
        have hnn : 0 ≤ fr p := by
          simp only [fr]
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have := hF_le r hr p
        rw [hMdef]; linarith
      have hnn : 0 ≤ G p := by
        simp only [G]
        exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact h2
    have hint2 : Integrable (fun p : Phase × Phase => G p * fr' p) μp := by
      refine Integrable.of_bound ?_ M (Eventually.of_forall fun p => ?_)
      · exact (hG_meas.mul (measurable_const.indicator hfar'_meas)).aestronglyMeasurable
      · have h2 : fr' p ≤ 1 := by
          simp only [fr']
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have h2n : 0 ≤ fr' p := by
          simp only [fr']
          by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
          · simp [Set.indicator_of_mem hp]
          · simp [Set.indicator_of_notMem hp]
        have h1 : G p ≤ M := by
          have : F r p = fr p + G p := rfl
          have hnn : 0 ≤ fr p := by
            simp only [fr]
            by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
            · simp [Set.indicator_of_mem hp]
            · simp [Set.indicator_of_notMem hp]
          have := hF_le r hr p
          rw [hMdef]; linarith
        have hnn : 0 ≤ G p := by
          simp only [G]
          exact Finset.sum_nonneg fun k hk => mul_nonneg (by positivity) (indicator_nonneg_real p)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn h2n)]
        calc G p * fr' p ≤ M * 1 := mul_le_mul h1 h2 h2n hM0
          _ = M := mul_one M
    calc ∫ p, G p * fr' p ∂μp ≤ ∫ p, G p ∂μp := integral_mono hint2 hint1 hle
      _ ≤ 8 * C0 := hG_bound
  -- final assembly
  have hF_bound : ∫ p : Phase × Phase, F r p * F r' p ∂μp ≤
      1 + 8 * C0 + 8 * C0 + C0 * (1536 / (d + h)) := by
    have h0 : ∫ p : Phase × Phase, fr p * fr' p ∂μp ≤ 1 := hfar_bound
    have h1 := hmix1
    have h2 := hmix2
    have h3 : ∫ p : Phase × Phase, G p * G' p ∂μp ≤ C0 * (1536 / (d + h)) :=
      hGG_ratio hshort'
    calc ∫ p : Phase × Phase, F r p * F r' p ∂μp
        = (∫ p : Phase × Phase, fr p * fr' p ∂μp) + (∫ p : Phase × Phase, fr p * G' p ∂μp) +
            (∫ p : Phase × Phase, G p * fr' p ∂μp) + (∫ p : Phase × Phase, G p * G' p ∂μp) :=
          hInt_F
      _ ≤ 1 + 8 * C0 + 8 * C0 + C0 * (1536 / (d + h)) := by linarith
  -- convert to the stated constant
  have hK : 1 + 8 * C0 + 8 * C0 + C0 * (1536 / (d + h)) ≤
      (1 + T0) * (1 + 2576 * C0) / (d + h) := by
    have hdT : d + h ≤ 1 + T0 := by
      have h1 : h ≤ T0 := by
        rw [hhdef]
        exact abs_sub_le_iff.mpr ⟨by linarith [hr.2, hr'.1], by linarith [hr'.2, hr.1]⟩
      have h2 : d ≤ 1 := le_of_lt hd1
      linarith
    have hdh : 0 < d + h := by linarith
    rw [le_div_iff₀ hdh]
    have hcoef : (1 : ℝ) + 8 * C0 + 8 * C0 = 1 + 16 * C0 := by ring
    have h1 : (1 + 8 * C0 + 8 * C0) * (d + h) ≤ (1 + 16 * C0) * (1 + T0) := by
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hdT (by positivity)
    have h2 : C0 * (1536 / (d + h)) * (d + h) = 1536 * C0 := by
      field_simp
    have h3 : (1 + 16 * C0) * (1 + T0) + 1536 * C0 ≤ (1 + T0) * (1 + 2576 * C0) := by
      have hT : 0 ≤ T0 := by linarith [hT0]
      nlinarith [hT, hC00]
    calc (1 + 8 * C0 + 8 * C0 + C0 * (1536 / (d + h))) * (d + h)
        = (1 + 8 * C0 + 8 * C0) * (d + h) + C0 * (1536 / (d + h)) * (d + h) := by ring
      _ ≤ (1 + 16 * C0) * (1 + T0) + 1536 * C0 := by
          rw [h2]; exact add_le_add h1 le_rfl
      _ ≤ (1 + T0) * (1 + 2576 * C0) := h3
  calc ∫ p : Phase × Phase,
        |regRawPulledBackKernel χ d f Φ r p.1 p.2 * regRawPulledBackKernel χ d f Φ r' p.1 p.2| ∂μp
      ≤ B ^ 2 * ∫ p : Phase × Phase, F r p * F r' p ∂μp := hstep1
    _ ≤ B ^ 2 * (1 + 8 * C0 + 8 * C0 + C0 * (1536 / (d + h))) := by
        exact mul_le_mul_of_nonneg_left hF_bound (sq_nonneg B)
    _ ≤ B ^ 2 * ((1 + T0) * (1 + 2576 * C0) / (d + h)) := by
        exact mul_le_mul_of_nonneg_left hK (sq_nonneg B)
    _ = B ^ 2 * (1 + T0) * (1 + 2576 * C0) / (d + h) := by ring

end RieszChaos.ProofsB
