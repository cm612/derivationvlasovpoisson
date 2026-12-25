module

public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.SoftVisitBounds
public import RieszChaos.ProofsB.KernelNorm
public import RieszChaos.ProofsB.ShellNormFar
public import RieszChaos.ProofsB.ShellNorm

/-!
# `O(ℓ)` Hilbert–Schmidt bound for the time integral of the regularised generator

This module proves the regularised `eq:U` shell estimate
`ExactCoulombTruncatedShellHSBound` for the regularised pulled-back generator
`regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ`
of the exact Coulomb profile, and combines it with
`exactCoulomb_projection_bound_of_shell_soft` to obtain the frozen node
`exactCoulomb_projection_bound`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}

/-! ## The regularised pulled-back kernel split into attraction and centring -/

/-- The attraction part `⟪ψ_t(Φ_{t,0} z), K^d(x_t(z) - x_t(z'))⟫` of the
regularised pulled-back kernel. -/
noncomputable def regRawPulledBackKernel (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f t (Φ t 0 z),
    regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))⟫_ℝ

/-- The centring part `-⟪ψ_t(Φ_{t,0} z), E_t^d(x_t(z))⟫` of the regularised
pulled-back kernel. -/
noncomputable def regCentringPulledBackKernel (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z _z' : Phase) : ℝ :=
  -⟪velocityScore f t (Φ t 0 z),
      regularisedRieszField 2 χ R f t (position (Φ t 0 z))⟫_ℝ

/-- Pointwise decomposition of the regularised pulled-back kernel into its
attraction and centring parts. -/
lemma regularisedPulledBackKernel_eq_regRaw_add_regCentring (R : ℝ) (t : ℝ)
    (z z' : Phase) :
    regularisedPulledBackKernel 2 χ R f Φ t z z' =
      regRawPulledBackKernel χ R f Φ t z z' +
        regCentringPulledBackKernel χ R f Φ t z z' := by
  rw [regularisedPulledBackKernel, regularisedLinearisedKernel, regularisedForceKernel,
    regRawPulledBackKernel, regCentringPulledBackKernel, inner_sub_right]
  rfl

/-- Norm of the regularised kernel is at most `|y|^{-2}`, uniformly in `R > 0`. -/
lemma norm_regularisedKernel_two_le (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (y : Pos) :
    ‖regularisedKernel 2 χ R y‖ ≤ ‖y‖ ^ (-2 : ℝ) :=
  m14_regKernel_norm_le_inv_sq hχ hR y

/-- Pointwise bound on the attraction part. -/
lemma abs_regRaw_le (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {B : ℝ} (hB : 0 ≤ B)
    {t : ℝ} (hψ : ∀ z : Phase, ‖velocityScore f t (Φ t 0 z)‖ ≤ B) (z z' : Phase) :
    |regRawPulledBackKernel χ R f Φ t z z'| ≤
      B * ‖relPosition Φ t (z, z')‖ ^ (-2 : ℝ) := by
  unfold regRawPulledBackKernel
  have h1 : |⟪velocityScore f t (Φ t 0 z),
      regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))⟫_ℝ| ≤
      ‖velocityScore f t (Φ t 0 z)‖ *
        ‖regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))‖ ≤
      ‖relPosition Φ t (z, z')‖ ^ (-2 : ℝ) :=
    norm_regularisedKernel_two_le hχ hR _
  calc |⟪velocityScore f t (Φ t 0 z),
        regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))⟫_ℝ|
      ≤ ‖velocityScore f t (Φ t 0 z)‖ *
          ‖regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))‖ := h1
    _ ≤ B * ‖relPosition Φ t (z, z')‖ ^ (-2 : ℝ) :=
        mul_le_mul (hψ z) h2 (norm_nonneg _) hB

/-- Pointwise bound on the centring part. -/
lemma abs_regCentring_le {R : ℝ} {B CE : ℝ} (hB : 0 ≤ B) (hCE : 0 ≤ CE)
    {t : ℝ} (hψ : ∀ z : Phase, ‖velocityScore f t (Φ t 0 z)‖ ≤ B)
    (hE : ∀ x : Pos, ‖regularisedRieszField 2 χ R f t x‖ ≤ CE) (z z' : Phase) :
    |regCentringPulledBackKernel χ R f Φ t z z'| ≤ B * CE := by
  unfold regCentringPulledBackKernel
  rw [abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hψ z) (hE (position (Φ t 0 z))) (norm_nonneg _) hB)

/-- Joint continuity of the regularised pulled-back kernel on
`[0,T0] × Phase × Phase`. -/
lemma regPulled_continuousOn_joint (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel 2 χ R f Φ q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  -- components
  have hΦcont : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn
    have hmap : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      continuous_fst.continuousOn.prodMk (continuous_fst.comp continuous_snd).continuousOn
    exact hc.comp hmap (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hΦcont' : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have hc : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn
    have hmap : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      continuous_fst.continuousOn.prodMk (continuous_snd.comp continuous_snd).continuousOn
    exact hc.comp hmap (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hS : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      velocityScore f q.1 (Φ q.1 0 q.2.1))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (soft_velocityScore_continuousOn hf hT0).comp
      (continuous_fst.continuousOn.prodMk hΦcont)
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hpos1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.1))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (continuous_fst.comp_continuousOn hΦcont)
  have hpos2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.2))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (continuous_fst.comp_continuousOn hΦcont')
  have hK : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      regularisedKernel 2 χ R (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hpos1.sub hpos2)
  have hE : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      regularisedRieszField 2 χ R f q.1 (position (Φ q.1 0 q.2.1)))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (m14_regField_continuousOn hf hT0 hχ hR).comp
      (continuous_fst.continuousOn.prodMk hpos1)
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hinner : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      ⟪velocityScore f q.1 (Φ q.1 0 q.2.1),
        regularisedKernel 2 χ R (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
        regularisedRieszField 2 χ R f q.1 (position (Φ q.1 0 q.2.1))⟫_ℝ)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    hS.inner (hK.sub hE)
  refine hinner.congr ?_
  intro q hq
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel
  rfl

/-- Joint measurability of the regularised pulled-back kernel. -/
lemma regPulled_aestronglyMeasurable_joint (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel 2 χ R f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have hcont := regPulled_continuousOn_joint hf hΦ hT0 hχ hR
  have hmeas : MeasurableSet (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hae : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel 2 χ R f Φ q.1 q.2.1 q.2.2)
      ((volume.prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))).restrict
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase)))) :=
    hcont.aemeasurable hmeas
  have hle : (volume.restrict (Set.Ioc 0 s)).prod
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
      (volume.prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))).restrict
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have h1 : (volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
        (volume.prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))).restrict
          (Set.Ioc 0 s ×ˢ (Set.univ : Set (Phase × Phase))) :=
      Measure.restrict_prod_eq_prod_univ (μ := volume)
        (ν := (vlasovMeasure f 0).prod (vlasovMeasure f 0)) (Set.Ioc 0 s)
    rw [h1]
    refine Measure.restrict_mono ?_ le_rfl
    intro x hx
    exact ⟨⟨le_of_lt hx.1.1, le_trans hx.1.2 hs.2⟩, mem_univ _⟩
  exact (hae.mono_measure hle).aestronglyMeasurable

/-- Fixed-time joint measurability of the regularised pulled-back kernel. -/
lemma regPulled_measurable_time (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ t)) :=
  m14_reg_pulled_measurable hf hΦ hT0 hχ hR ht


/-! ## Dyadic radii and shell decomposition -/

/-- Dyadic radius `a_j = 2^{-j}`. -/
noncomputable def dyadRadius (j : ℕ) : ℝ := ((1 : ℝ) / 2) ^ j

lemma dyadRadius_pos (j : ℕ) : 0 < dyadRadius j := by
  unfold dyadRadius; positivity

lemma dyadRadius_le_one (j : ℕ) : dyadRadius j ≤ 1 := by
  unfold dyadRadius
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma dyadRadius_succ (j : ℕ) : dyadRadius (j + 1) = dyadRadius j / 2 := by
  unfold dyadRadius
  rw [pow_succ]
  ring

lemma dyadRadius_anti {i j : ℕ} (hij : i ≤ j) : dyadRadius j ≤ dyadRadius i := by
  unfold dyadRadius
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

lemma dyadRadius_inv_sq (j : ℕ) : (dyadRadius j)⁻¹ ^ 2 = (4 : ℝ) ^ j := by
  have h : (dyadRadius j)⁻¹ = (2 : ℝ) ^ j := by
    unfold dyadRadius
    rw [← inv_pow]
    norm_num
  rw [h]
  have h2 : ((2 : ℝ) ^ j) ^ 2 = ((2 : ℝ) ^ 2) ^ j := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h2]
  norm_num

/-- Existence of a dyadic shell for `d < t ≤ 1`. -/
lemma exists_dyadic_shell {J : ℕ} {t : ℝ} (hJt : dyadRadius J < t) (ht : t ≤ 1) :
    ∃ j < J, dyadRadius (j + 1) < t ∧ t ≤ dyadRadius j := by
  classical
  have hJpos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · subst h0
      simp [dyadRadius] at hJt
      linarith
    · exact hpos
  have hmem : ∃ j : ℕ, t > dyadRadius (j + 1) := by
    refine ⟨J - 1, ?_⟩
    have hEq : J - 1 + 1 = J := by omega
    rw [hEq]
    exact hJt
  set j := Nat.find hmem with hj
  have hlow : dyadRadius (j + 1) < t := Nat.find_spec hmem
  have hle : j ≤ J - 1 := by
    refine Nat.find_le ?_
    have hEq : J - 1 + 1 = J := by omega
    rw [hEq]
    exact hJt
  have hJ : j < J := by omega
  have hhigh : t ≤ dyadRadius j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]
      simpa [dyadRadius] using ht
    · have hnot : ¬ (t > dyadRadius (j - 1 + 1)) := Nat.find_min hmem (by omega)
      have hEq : j - 1 + 1 = j := by omega
      rw [hEq] at hnot
      exact le_of_not_gt hnot
  exact ⟨j, hJ, hlow, hhigh⟩

/-- The far part `|x_r(z) - x_r(z')| > 1` of the attraction kernel. -/
noncomputable def regRawFar (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z z' : Phase) : ℝ :=
  regRawPulledBackKernel χ R f Φ r z z' *
    Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p} (fun _ => (1 : ℝ)) (z, z')

/-- The `j`-th dyadic shell part `a_{j+1} < |x_r(z) - x_r(z')| ≤ a_j` of the
attraction kernel. -/
noncomputable def regRawShell (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (j : ℕ) (r : ℝ) (z z' : Phase) : ℝ :=
  regRawPulledBackKernel χ R f Φ r z z' *
    Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (z, z')

lemma indicator_nonneg_real {S : Set (Phase × Phase)} (p : Phase × Phase) :
    0 ≤ (Set.indicator S (fun _ => (1 : ℝ)) p) := by
  by_cases hp : p ∈ S <;> simp [Set.indicator, hp]

/-- Pointwise bound of the attraction kernel by the far indicator and the
dyadic shells of radii `≥ 2^{-J} ≥ R`. -/
lemma abs_regRaw_le_far_add_shells (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {J : ℕ} (hRJ : dyadRadius J ≤ R)
    {B : ℝ} (hB : 0 ≤ B) {r : ℝ}
    (hψ : ∀ z : Phase, ‖velocityScore f r (Φ r 0 z)‖ ≤ B) (z z' : Phase) :
    |regRawPulledBackKernel χ R f Φ r z z'| ≤
      B * (Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p} (fun _ => (1 : ℝ)) (z, z') +
        ∑ j ∈ Finset.range J,
          (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) r)
            (fun _ => (1 : ℝ)) (z, z')) := by
  set t : ℝ := relDistance Φ r (z, z') with htdef
  have hbase := abs_regRaw_le (χ := χ) hχ hR hB hψ z z'
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range J,
      (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) r)
        (fun _ => (1 : ℝ)) (z, z') := by
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (by positivity) (indicator_nonneg_real _)
  by_cases hsmall : t ≤ dyadRadius J
  · -- kernel vanishes
    have htR : ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ R :=
      le_trans hsmall hRJ
    have hzero : regularisedKernel 2 χ R
        (position (Φ r 0 z) - position (Φ r 0 z')) = 0 :=
      regularisedKernel_eq_zero_of_norm_le hχ hR htR
    have hA0 : regRawPulledBackKernel χ R f Φ r z z' = 0 := by
      unfold regRawPulledBackKernel
      rw [hzero, inner_zero_right]
    rw [hA0, abs_zero]
    have hind_nonneg : 0 ≤ Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p}
        (fun _ => (1 : ℝ)) (z, z') := indicator_nonneg_real _
    exact mul_nonneg hB (add_nonneg hind_nonneg hsum_nonneg)
  · push_neg at hsmall
    by_cases hfar : 1 < t
    · -- far region
      have hfarind : Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p}
          (fun _ => (1 : ℝ)) (z, z') = 1 := by
        rw [Set.indicator_of_mem]
        exact hfar
      have hbound : |regRawPulledBackKernel χ R f Φ r z z'| ≤ B * 1 := by
        refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hB)
        have ht1 : (1 : ℝ) ≤ t := le_of_lt hfar
        calc t ^ (-2 : ℝ) ≤ t ^ (0 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
              norm_num
          _ = 1 := Real.rpow_zero t
      rw [hfarind] at *
      calc |regRawPulledBackKernel χ R f Φ r z z'| ≤ B * 1 := hbound
        _ ≤ B * (1 + ∑ j ∈ Finset.range J,
              (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) r)
                (fun _ => (1 : ℝ)) (z, z')) :=
            mul_le_mul_of_nonneg_left (by linarith) hB
    · push_neg at hfar
      -- middle region `dyadRadius J < t ≤ 1`
      obtain ⟨j, hjJ, hlow, hhigh⟩ := exists_dyadic_shell hsmall hfar
      have hlow' : dyadRadius j / 2 < relDistance Φ r (z, z') := by
        rw [show dyadRadius j / 2 = dyadRadius (j + 1) by rw [dyadRadius_succ], ← htdef]
        exact hlow
      have hhigh' : relDistance Φ r (z, z') ≤ dyadRadius j := by rw [← htdef]; exact hhigh
      have hshellmem : (z, z') ∈ shellSet Φ (dyadRadius j) r := ⟨hlow', hhigh'⟩
      have hshellind : Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (z, z') = 1 := by
        simp [Set.indicator, hshellmem]
      have hpow : t ^ (-2 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
        have h1 : t ^ (-2 : ℝ) ≤ (dyadRadius (j + 1)) ^ (-2 : ℝ) := by
          refine Real.rpow_le_rpow_of_nonpos (dyadRadius_pos (j+1)) hlow.le ?_
          norm_num
        have h2 : (dyadRadius (j + 1)) ^ (-2 : ℝ) = ((dyadRadius (j + 1))⁻¹) ^ 2 := by
          rw [Real.rpow_neg (dyadRadius_pos (j+1)).le]
          norm_num
        refine h1.trans ?_
        rw [h2, dyadRadius_inv_sq]
      have hle : |regRawPulledBackKernel χ R f Φ r z z'| ≤ B * (4 : ℝ) ^ (j + 1) :=
        hbase.trans (mul_le_mul_of_nonneg_left hpow hB)
      have hterm : (4 : ℝ) ^ (j + 1) * Set.indicator (shellSet Φ (dyadRadius j) r)
          (fun _ => (1 : ℝ)) (z, z') = (4 : ℝ) ^ (j + 1) := by
        rw [hshellind, mul_one]
      have hle_sum : (4 : ℝ) ^ (j + 1) ≤
          Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p} (fun _ => (1 : ℝ)) (z, z') +
            ∑ j' ∈ Finset.range J,
              (4 : ℝ) ^ (j' + 1) * Set.indicator (shellSet Φ (dyadRadius j') r)
                (fun _ => (1 : ℝ)) (z, z') := by
        have hmemJ : j ∈ Finset.range J := Finset.mem_range.mpr hjJ
        have hsplit := Finset.single_le_sum
          (f := fun j' : ℕ => (4 : ℝ) ^ (j' + 1) *
            Set.indicator (shellSet Φ (dyadRadius j') r) (fun _ => (1 : ℝ)) (z, z'))
          (fun j' _ => mul_nonneg (by positivity) (indicator_nonneg_real _)) hmemJ
        rw [hterm] at hsplit
        have hind_nonneg : 0 ≤ Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p}
            (fun _ => (1 : ℝ)) (z, z') := indicator_nonneg_real _
        linarith
      exact hle.trans (mul_le_mul_of_nonneg_left hle_sum hB)


/-! ## Dyadic arithmetic -/

lemma svb_geom_sum_two_range (J : ℕ) : ∑ k ∈ Finset.range J, (2 : ℝ) ^ k = (2 : ℝ) ^ J - 1 := by
  have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) J
  rw [h]
  norm_num

lemma svb_geom_sum_quarter_le (J : ℕ) :
    ∑ k ∈ Finset.range J, ((4 : ℝ)⁻¹) ^ k ≤ 4 / 3 := by
  have h := geom_sum_eq (x := ((4 : ℝ)⁻¹)) (by norm_num) J
  rw [h]
  have hmul : (((4 : ℝ)⁻¹) ^ J - 1) / ((4 : ℝ)⁻¹ - 1) =
      (((4 : ℝ)⁻¹) ^ J - 1) * (-(4 / 3)) := by
    rw [show ((4 : ℝ)⁻¹ - 1) = -(3 / 4) by norm_num]
    field_simp
  rw [hmul]
  have hpos : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ J := by positivity
  nlinarith

lemma svb_sum_Ico_quarter_le (a J : ℕ) :
    ∑ k ∈ Finset.Ico a J, ((4 : ℝ)⁻¹) ^ k ≤ (4 / 3) * ((4 : ℝ)⁻¹) ^ a := by
  rcases le_total a J with h | h
  · rw [Finset.sum_Ico_eq_sum_range]
    have h1 : ∀ k : ℕ, ((4 : ℝ)⁻¹) ^ (a + k) = ((4 : ℝ)⁻¹) ^ a * ((4 : ℝ)⁻¹) ^ k :=
      fun k => by rw [pow_add]
    simp_rw [h1]
    rw [← Finset.mul_sum]
    have h2 := svb_geom_sum_quarter_le (J - a)
    have hpos : 0 ≤ ((4 : ℝ)⁻¹) ^ a := by positivity
    calc (((4 : ℝ)⁻¹) ^ a) * ∑ x ∈ Finset.range (J - a), ((4 : ℝ)⁻¹) ^ x
        ≤ ((4 : ℝ)⁻¹) ^ a * (4 / 3) := mul_le_mul_of_nonneg_left h2 hpos
      _ = (4 / 3) * ((4 : ℝ)⁻¹) ^ a := by ring
  · have hempty : Finset.Ico a J = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

lemma svb_sum_min_pow_bound (h : ℝ) (hh : 0 < h) (J : ℕ) :
    ∑ k ∈ Finset.range J, min ((2 : ℝ) ^ k) (((4 : ℝ)⁻¹) ^ k / h ^ 3) ≤ 12 / h := by
  classical
  by_cases hh1 : 1 ≤ h
  · have hbound : ∀ k ∈ Finset.range J,
        min ((2 : ℝ) ^ k) (((4 : ℝ)⁻¹) ^ k / h ^ 3) ≤ ((4 : ℝ)⁻¹) ^ k / h ^ 3 :=
      fun k _ => min_le_right _ _
    have h1 : ∑ k ∈ Finset.range J, min ((2 : ℝ) ^ k) (((4 : ℝ)⁻¹) ^ k / h ^ 3) ≤
        (∑ k ∈ Finset.range J, ((4 : ℝ)⁻¹) ^ k) / h ^ 3 := by
      calc ∑ k ∈ Finset.range J, min ((2 : ℝ) ^ k) (((4 : ℝ)⁻¹) ^ k / h ^ 3)
          ≤ ∑ k ∈ Finset.range J, ((4 : ℝ)⁻¹) ^ k / h ^ 3 := Finset.sum_le_sum hbound
        _ = (∑ k ∈ Finset.range J, ((4 : ℝ)⁻¹) ^ k) / h ^ 3 := by rw [Finset.sum_div]
    have h2 : (∑ k ∈ Finset.range J, ((4 : ℝ)⁻¹) ^ k) / h ^ 3 ≤ (4 / 3) / h ^ 3 :=
      div_le_div_of_nonneg_right (svb_geom_sum_quarter_le J) (by positivity)
    have h3 : (4 / 3 : ℝ) / h ^ 3 ≤ 12 / h := by
      rw [div_le_div_iff₀ (by positivity) hh]
      have hsq : (1 : ℝ) ≤ h ^ 2 := by nlinarith
      have hcube : h ^ 3 = h * h ^ 2 := by ring
      rw [hcube]
      nlinarith [hh, hsq]
    linarith
  · push_neg at hh1
    have hh1' : h < 1 := hh1
    have hex : ∃ m : ℕ, 1 / h < (2 : ℝ) ^ m :=
      pow_unbounded_of_one_lt (1 / h) (by norm_num)
    set m₀ := Nat.find hex with hm₀def
    have hspec : 1 / h < (2 : ℝ) ^ m₀ := Nat.find_spec hex
    have hmpos : 0 < m₀ := by
      rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
      · exfalso
        have hsp : 1 / h < (1 : ℝ) := by simpa [h0] using hspec
        have hgt : (1 : ℝ) < 1 / h := by
          rw [lt_div_iff₀ hh]
          linarith
        linarith
      · exact hpos
    let f : ℕ → ℝ := fun k => min ((2 : ℝ) ^ k) (((4 : ℝ)⁻¹) ^ k / h ^ 3)
    -- split each term by `k ≤ m₀`
    have hsp : ∑ k ∈ Finset.range J, f k =
        (∑ k ∈ Finset.range J, if k ≤ m₀ then f k else 0) +
          (∑ k ∈ Finset.range J, if ¬ (k ≤ m₀) then f k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≤ m₀ <;> simp [hk]
    have hb1 : ∑ k ∈ Finset.range J, (if k ≤ m₀ then f k else 0) ≤ 4 / h := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range J).filter (fun k => k ≤ m₀) ⊆ Finset.range (m₀ + 1) := by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
      calc ∑ k ∈ (Finset.range J).filter (fun k => k ≤ m₀), f k
          ≤ ∑ k ∈ (Finset.range J).filter (fun k => k ≤ m₀), (2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ => min_le_left _ _
        _ ≤ ∑ k ∈ Finset.range (m₀ + 1), (2 : ℝ) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hset (fun k _ _ => by positivity)
        _ = (2 : ℝ) ^ (m₀ + 1) - 1 := svb_geom_sum_two_range (m₀ + 1)
        _ ≤ 4 / h := by
            have hstep2 : (2 : ℝ) ^ (m₀ + 1) = 2 * (2 : ℝ) ^ m₀ := by rw [pow_succ]; ring
            rw [hstep2]
            have hle : (2 : ℝ) ^ m₀ ≤ 2 / h := by
              have h2m1 : (2 : ℝ) ^ (m₀ - 1) ≤ 1 / h := by
                have hmin : ¬ (1 / h < (2 : ℝ) ^ (m₀ - 1)) := Nat.find_min hex (by omega)
                exact le_of_not_gt hmin
              have hstep : (2 : ℝ) ^ m₀ = 2 * (2 : ℝ) ^ (m₀ - 1) := by
                conv_lhs => rw [show m₀ = (m₀ - 1) + 1 by omega]
                rw [pow_succ]; ring
              rw [hstep]
              have hmul := mul_le_mul_of_nonneg_left h2m1 (by norm_num : (0:ℝ) ≤ 2)
              have h4h : (2 : ℝ) * (1 / h) = 2 / h := by ring
              rw [h4h] at hmul
              linarith
            have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2)
            have h4h : (2 : ℝ) * (2 / h) = 4 / h := by ring
            rw [h4h] at hmul
            linarith
    have hb2 : ∑ k ∈ Finset.range J, (if ¬ (k ≤ m₀) then f k else 0) ≤ 1 / (3 * h) := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range J).filter (fun k => ¬ k ≤ m₀) = Finset.Ico (m₀ + 1) J := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hset]
      have h1 : ∑ k ∈ Finset.Ico (m₀ + 1) J, f k ≤
          ∑ k ∈ Finset.Ico (m₀ + 1) J, ((4 : ℝ)⁻¹) ^ k / h ^ 3 :=
        Finset.sum_le_sum fun k _ => min_le_right _ _
      have h2 : ∑ k ∈ Finset.Ico (m₀ + 1) J, ((4 : ℝ)⁻¹) ^ k / h ^ 3 =
          (∑ k ∈ Finset.Ico (m₀ + 1) J, ((4 : ℝ)⁻¹) ^ k) / h ^ 3 := by
        rw [Finset.sum_div]
      have h3 := svb_sum_Ico_quarter_le (m₀ + 1) J
      have h4 : (∑ k ∈ Finset.Ico (m₀ + 1) J, ((4 : ℝ)⁻¹) ^ k) / h ^ 3 ≤
          ((4 / 3) * ((4 : ℝ)⁻¹) ^ (m₀ + 1)) / h ^ 3 :=
        div_le_div_of_nonneg_right h3 (by positivity)
      have hsmall : ((4 : ℝ)⁻¹) ^ (m₀ + 1) ≤ h ^ 2 / 4 := by
        have hgt : 1 < (2 : ℝ) ^ m₀ * h := by
          have hspec' := hspec
          rw [div_lt_iff₀ hh] at hspec'
          exact hspec'
        have hinv : ((2 : ℝ) ^ (m₀ + 1))⁻¹ ≤ h / 2 := by
          have hstep2 : (2 : ℝ) ^ (m₀ + 1) = 2 * (2 : ℝ) ^ m₀ := by rw [pow_succ]; ring
          have hbig : 2 ≤ (2 : ℝ) ^ (m₀ + 1) * h := by rw [hstep2]; nlinarith
          have hApos : (0 : ℝ) < (2 : ℝ) ^ (m₀ + 1) := by positivity
          have hinvpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (m₀ + 1))⁻¹ := by positivity
          have hmul := mul_le_mul_of_nonneg_left hbig hinvpos
          rw [← mul_assoc, inv_mul_cancel₀ hApos.ne', one_mul] at hmul
          linarith
        have hsq : ((4 : ℝ)⁻¹) ^ (m₀ + 1) = (((2 : ℝ) ^ (m₀ + 1))⁻¹) ^ 2 := by
          have h24 : ((2 : ℝ) ^ (m₀ + 1)) ^ 2 = (4 : ℝ) ^ (m₀ + 1) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
            congr 1
            omega
          calc ((4 : ℝ)⁻¹) ^ (m₀ + 1) = ((4 : ℝ) ^ (m₀ + 1))⁻¹ := by rw [inv_pow]
            _ = (((2 : ℝ) ^ (m₀ + 1)) ^ 2)⁻¹ := by rw [h24]
            _ = (((2 : ℝ) ^ (m₀ + 1))⁻¹) ^ 2 := by rw [inv_pow]
        rw [hsq]
        calc (((2 : ℝ) ^ (m₀ + 1))⁻¹) ^ 2 ≤ (h / 2) ^ 2 := by
              exact pow_le_pow_left₀ (by positivity) hinv 2
          _ = h ^ 2 / 4 := by ring
      have h5 : ((4 / 3) * ((4 : ℝ)⁻¹) ^ (m₀ + 1)) / h ^ 3 ≤ 1 / (3 * h) := by
        have hmul : (4 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ (m₀ + 1) ≤ (4 / 3) * (h ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hsmall (by norm_num)
        have h6 : (4 / 3 : ℝ) * (h ^ 2 / 4) = h ^ 2 / 3 := by ring
        rw [h6] at hmul
        calc ((4 / 3) * ((4 : ℝ)⁻¹) ^ (m₀ + 1)) / h ^ 3 ≤ (h ^ 2 / 3) / h ^ 3 :=
              div_le_div_of_nonneg_right hmul (by positivity)
          _ = 1 / (3 * h) := by field_simp
      linarith
    change ∑ k ∈ Finset.range J, f k ≤ 12 / h
    rw [hsp]
    have hb2' : 1 / (3 * h) ≤ 8 / h := by
      rw [div_le_div_iff₀ (by positivity) hh]
      nlinarith [hh]
    have hsum : (4 : ℝ) / h + 8 / h = 12 / h := by ring
    linarith

lemma svb_pow4_mul_dyad_cube (j : ℕ) : (4 : ℝ) ^ (j + 1) * (dyadRadius j) ^ 3 = 4 * dyadRadius j := by
  have h4 := dyadRadius_inv_sq j
  have hpos := dyadRadius_pos j
  have hcube : (dyadRadius j) ^ 3 = (dyadRadius j) * (dyadRadius j) ^ 2 := by ring
  rw [pow_succ, mul_assoc, ← h4]
  rw [hcube]
  have hne : dyadRadius j ≠ 0 := hpos.ne'
  field_simp

lemma svb_sum_dyad_Ico_le (k J : ℕ) :
    ∑ j ∈ Finset.Ico k J, dyadRadius j ≤ 2 * dyadRadius k := by
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, dyadRadius i ≤ 2 := by
    intro n
    unfold dyadRadius
    have h := geom_sum_eq (x := ((1 : ℝ) / 2)) (by norm_num) n
    rw [h]
    have h2 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
    rw [div_eq_mul_inv]
    have : (((1 : ℝ) / 2) - 1)⁻¹ = -2 := by norm_num
    rw [this]
    nlinarith
  rcases le_total k J with h | h
  · rw [Finset.sum_Ico_eq_sum_range]
    have h1 : ∀ i : ℕ, dyadRadius (k + i) = dyadRadius k * dyadRadius i := by
      intro i; unfold dyadRadius; rw [pow_add]
    simp_rw [h1]
    rw [← Finset.mul_sum]
    calc dyadRadius k * ∑ x ∈ Finset.range (J - k), dyadRadius x
        ≤ dyadRadius k * 2 := mul_le_mul_of_nonneg_left (hgeom (J - k)) (le_of_lt (dyadRadius_pos k))
      _ = 2 * dyadRadius k := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    have := dyadRadius_pos k
    linarith

lemma svb_symm_double_sum_le_two_upper (f : ℕ → ℕ → ℝ) (J : ℕ)
    (hsym : ∀ i j, f i j = f j i) (hnn : ∀ i j, 0 ≤ f i j) :
    ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, f j k ≤
      2 * ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k := by
  set U := ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k with hU
  have hsplit : ∀ j ∈ Finset.range J,
      ∑ k ∈ Finset.range J, f j k =
        (∑ k ∈ Finset.Ico j J, f j k) + (∑ k ∈ Finset.range j, f j k) := by
    intro j hj
    have hjJ : j ≤ J := le_of_lt (Finset.mem_range.mp hj)
    have h := Finset.sum_range_add_sum_Ico (f := fun k => f j k) hjJ
    exact h.symm.trans (add_comm _ _)
  have htot : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, f j k =
      U + ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range j, f j k := by
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hU]
  have hlow : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range j, f j k =
      U - ∑ k ∈ Finset.range J, f k k := by
    have step1 : ∀ j ∈ Finset.range J,
        ∑ k ∈ Finset.range j, f j k = ∑ k ∈ Finset.range J, if k < j then f j k else 0 := by
      intro j hj
      have hjJ : j ≤ J := le_of_lt (Finset.mem_range.mp hj)
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hW1 : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range j, f j k =
        ∑ k ∈ Finset.range J, ∑ j ∈ Finset.Ico (k + 1) J, f j k := by
      rw [Finset.sum_congr rfl step1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkJ : k < J := Finset.mem_range.mp hk
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hW2 : ∑ k ∈ Finset.range J, ∑ j ∈ Finset.Ico (k + 1) J, f j k =
        ∑ k ∈ Finset.range J, ∑ j ∈ Finset.Ico (k + 1) J, f k j := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact Finset.sum_congr rfl fun j hj => hsym j k
    rw [hW1, hW2]
    have hpt : ∀ k ∈ Finset.range J, ∑ j ∈ Finset.Ico (k + 1) J, f k j =
        (∑ j ∈ Finset.Ico k J, f k j) - f k k := by
      intro k hk
      have hkJ : k < J := Finset.mem_range.mp hk
      have hsplit2 : ∑ j ∈ Finset.Ico k J, f k j =
          f k k + ∑ j ∈ Finset.Ico (k + 1) J, f k j := by
        have hIco : Finset.Ico k J = insert k (Finset.Ico (k + 1) J) := by
          ext j
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hIco, Finset.sum_insert (by simp)]
      linarith [hsplit2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, hU]
  have hdiag : 0 ≤ ∑ k ∈ Finset.range J, f k k :=
    Finset.sum_nonneg fun k _ => hnn k k
  rw [htot, hlow]
  linarith

lemma svb_dyadic_double_sum_bound {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (J : ℕ)
    (hJle : dyadRadius J ≤ d) (hJge : d < 2 * dyadRadius J) :
    ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
      (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
        min ((dyadRadius j) ^ 3) (min ((dyadRadius k) ^ 3)
          ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3)))
      ≤ 1536 / (d + h) := by
  set f : ℕ → ℕ → ℝ := fun j k =>
    (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
      min ((dyadRadius j) ^ 3) (min ((dyadRadius k) ^ 3)
        ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3))) with hf
  have hmin3 : ∀ x y z : ℝ, min x (min y z) = min y (min x z) := by
    intro x y z; ac_rfl
  have hsym : ∀ i j, f i j = f j i := by
    intro i j
    simp only [hf]
    have hmul : (dyadRadius i) ^ 3 * (dyadRadius j) ^ 3 =
        (dyadRadius j) ^ 3 * (dyadRadius i) ^ 3 := by ring
    rw [hmul, hmin3]
    ring
  have hnn : ∀ i j, 0 ≤ f i j := by
    intro i j
    simp only [hf]
    have hi : (0 : ℝ) ≤ (dyadRadius i) ^ 3 := by
      have := dyadRadius_pos i; positivity
    have hj : (0 : ℝ) ≤ (dyadRadius j) ^ 3 := by
      have := dyadRadius_pos j; positivity
    have hc : (0 : ℝ) ≤ (dyadRadius i) ^ 3 * (dyadRadius j) ^ 3 / h ^ 3 := by positivity
    have hm : 0 ≤ min ((dyadRadius i) ^ 3) (min ((dyadRadius j) ^ 3)
        ((dyadRadius i) ^ 3 * (dyadRadius j) ^ 3 / h ^ 3)) := by
      rw [le_min_iff]
      exact ⟨hi, le_min hj hc⟩
    positivity
  have hstep := svb_symm_double_sum_le_two_upper f J hsym hnn
  -- upper bound of `U = ∑ j ∑_{k ∈ Ico j J} f j k`
  have hUbound : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k ≤
      32 * ∑ j ∈ Finset.range J, min ((2 : ℝ) ^ j) (((4 : ℝ)⁻¹) ^ j / h ^ 3) := by
    calc ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k
        ≤ ∑ j ∈ Finset.range J,
            32 * min ((2 : ℝ) ^ j) (((4 : ℝ)⁻¹) ^ j / h ^ 3) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjJ : j < J := Finset.mem_range.mp hj
          have hterm : ∀ k ∈ Finset.Ico j J, f j k =
              (4 : ℝ) ^ (j + 1) * min (1 : ℝ) (((dyadRadius j) ^ 3) / h ^ 3) *
                ((4 : ℝ) ^ (k + 1) * (dyadRadius k) ^ 3) := by
            intro k hk
            have hjk : j ≤ k := (Finset.mem_Ico.mp hk).1
            have hle : dyadRadius k ≤ dyadRadius j := by
              unfold dyadRadius
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
            have hcube_le : (dyadRadius k) ^ 3 ≤ (dyadRadius j) ^ 3 :=
              pow_le_pow_left₀ (le_of_lt (dyadRadius_pos k)) hle 3
            have hposk : (0 : ℝ) < (dyadRadius k) ^ 3 := pow_pos (dyadRadius_pos k) 3
            simp only [hf]
            have hc : (dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3 =
                (dyadRadius k) ^ 3 * ((dyadRadius j) ^ 3 / h ^ 3) := by ring
            have hmin1 : min ((dyadRadius j) ^ 3) (min ((dyadRadius k) ^ 3)
                ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3)) =
                min ((dyadRadius k) ^ 3) ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / h ^ 3) := by
              apply le_antisymm
              · exact le_min ((min_le_right _ _).trans (min_le_left _ _))
                  ((min_le_right _ _).trans (min_le_right _ _))
              · exact le_min ((min_le_left _ _).trans hcube_le) (le_refl _)
            rw [hmin1, hc]
            have hmin2 : min ((dyadRadius k) ^ 3)
                ((dyadRadius k) ^ 3 * ((dyadRadius j) ^ 3 / h ^ 3)) =
                (dyadRadius k) ^ 3 * min (1 : ℝ) (((dyadRadius j) ^ 3) / h ^ 3) := by
              rw [mul_min_of_nonneg (R := ℝ) (a := (dyadRadius k) ^ 3) (1 : ℝ)
                (((dyadRadius j) ^ 3) / h ^ 3) (le_of_lt hposk), mul_one]
            rw [hmin2]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          have hsum : ∑ k ∈ Finset.Ico j J, ((4 : ℝ) ^ (k + 1) * (dyadRadius k) ^ 3) ≤
              8 * dyadRadius j := by
            have h1 : ∀ k, (4 : ℝ) ^ (k + 1) * (dyadRadius k) ^ 3 = 4 * dyadRadius k :=
              fun k => svb_pow4_mul_dyad_cube k
            simp_rw [h1]
            rw [← Finset.mul_sum]
            have := svb_sum_dyad_Ico_le j J
            linarith
          have hminnn : 0 ≤ min (1 : ℝ) (((dyadRadius j) ^ 3) / h ^ 3) := by
            refine le_min (by norm_num) ?_
            have := dyadRadius_pos j
            positivity
          have h4j : (4 : ℝ) ^ (j + 1) * dyadRadius j = 4 * (2 : ℝ) ^ j := by
            unfold dyadRadius
            have hmul : (2 : ℝ) ^ j * ((1 : ℝ) / 2) ^ j = 1 := by
              rw [← mul_pow]; norm_num
            have h4eq : (4 : ℝ) ^ (j + 1) = 4 * (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
              have h2j : 2 * (j + 1) = 2 + j * 2 := by ring
              rw [h2j, pow_add, pow_mul]
              norm_num
              ring
            rw [h4eq]
            calc 4 * (2 : ℝ) ^ j * (2 : ℝ) ^ j * ((1 : ℝ) / 2) ^ j
                = 4 * (2 : ℝ) ^ j * ((2 : ℝ) ^ j * ((1 : ℝ) / 2) ^ j) := by ring
              _ = 4 * (2 : ℝ) ^ j := by rw [hmul, mul_one]
          have h32 : (4 : ℝ) ^ (j + 1) * (8 * dyadRadius j) = 32 * (2 : ℝ) ^ j := by
            calc (4 : ℝ) ^ (j + 1) * (8 * dyadRadius j)
                = 8 * ((4 : ℝ) ^ (j + 1) * dyadRadius j) := by ring
              _ = 8 * (4 * (2 : ℝ) ^ j) := by rw [h4j]
              _ = 32 * (2 : ℝ) ^ j := by ring
          have hpow : (2 : ℝ) ^ j * (((dyadRadius j) ^ 3) / h ^ 3) =
              ((4 : ℝ)⁻¹) ^ j / h ^ 3 := by
            rw [← mul_div_assoc]
            congr 1
            unfold dyadRadius
            have h8 : (((1 : ℝ) / 2) ^ j) ^ 3 = ((1 : ℝ) / 8) ^ j := by
              rw [← pow_mul, show j * 3 = 3 * j by ring, pow_mul]
              norm_num
            rw [h8, ← mul_pow]
            norm_num
          calc (4 : ℝ) ^ (j + 1) * min (1 : ℝ) (((dyadRadius j) ^ 3) / h ^ 3) *
                ∑ k ∈ Finset.Ico j J, ((4 : ℝ) ^ (k + 1) * (dyadRadius k) ^ 3)
              ≤ (4 : ℝ) ^ (j + 1) * min (1 : ℝ) (((dyadRadius j) ^ 3) / h ^ 3) *
                  (8 * dyadRadius j) :=
                mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) hminnn)
            _ = (4 : ℝ) ^ (j + 1) * (8 * dyadRadius j) *
                  min (1 : ℝ) (((dyadRadius j) ^ 3) / h ^ 3) := by ring
            _ = 32 * ((2 : ℝ) ^ j * min (1 : ℝ) (((dyadRadius j) ^ 3) / h ^ 3)) := by
                rw [h32]; ring
            _ = 32 * min ((2 : ℝ) ^ j) (((2 : ℝ) ^ j) * (((dyadRadius j) ^ 3) / h ^ 3)) := by
                rw [mul_min_of_nonneg (a := (2 : ℝ) ^ j) (1 : ℝ)
                  (((dyadRadius j) ^ 3) / h ^ 3) (by positivity), mul_one]
            _ = 32 * min ((2 : ℝ) ^ j) (((4 : ℝ)⁻¹) ^ j / h ^ 3) := by rw [hpow]
      _ = 32 * ∑ j ∈ Finset.range J, min ((2 : ℝ) ^ j) (((4 : ℝ)⁻¹) ^ j / h ^ 3) := by
          rw [Finset.mul_sum]
  have hG1 : ∑ j ∈ Finset.range J, min ((2 : ℝ) ^ j) (((4 : ℝ)⁻¹) ^ j / h ^ 3) ≤ 12 / h :=
    svb_sum_min_pow_bound h hh J
  have hG2 : ∑ j ∈ Finset.range J, min ((2 : ℝ) ^ j) (((4 : ℝ)⁻¹) ^ j / h ^ 3) ≤ 2 / d := by
    refine le_trans (Finset.sum_le_sum fun j _ => min_le_left _ _) ?_
    rw [svb_geom_sum_two_range]
    have h2J : (2 : ℝ) ^ J ≤ 2 / d := by
      have h1 : (2 : ℝ) ^ J * dyadRadius J = 1 := by
        unfold dyadRadius
        rw [← mul_pow]; norm_num
      have hpos : 0 < (2 : ℝ) ^ J := by positivity
      have hlt : d * (2 : ℝ) ^ J < 2 := by
        have hmul := mul_lt_mul_of_pos_right hJge hpos
        calc d * (2 : ℝ) ^ J < (2 * dyadRadius J) * (2 : ℝ) ^ J := hmul
          _ = 2 * ((2 : ℝ) ^ J * dyadRadius J) := by ring
          _ = 2 := by rw [h1, mul_one]
      rw [le_div_iff₀ hd]
      linarith
    linarith
  have hup : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, f j k ≤ 64 * (12 / h) := by
    have h1 : 2 * ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k ≤
        2 * (32 * (12 / h)) :=
      mul_le_mul_of_nonneg_left (le_trans hUbound (mul_le_mul_of_nonneg_left hG1 (by norm_num)))
        (by norm_num)
    have h2 : (2 : ℝ) * (32 * (12 / h)) = 64 * (12 / h) := by ring
    linarith [hstep]
  have hup2 : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, f j k ≤ 64 * (2 / d) := by
    have h1 : 2 * ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k ≤
        2 * (32 * (2 / d)) :=
      mul_le_mul_of_nonneg_left (le_trans hUbound (mul_le_mul_of_nonneg_left hG2 (by norm_num)))
        (by norm_num)
    have h2 : (2 : ℝ) * (32 * (2 / d)) = 64 * (2 / d) := by ring
    linarith [hstep]
  have hgoal : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, f j k ≤ 1536 / (d + h) := by
    by_cases hle : h ≤ d
    · have h1 : (2 : ℝ) / d ≤ 4 / (d + h) := by
        rw [div_le_div_iff₀ hd (by positivity)]
        nlinarith
      calc ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, f j k
          ≤ 64 * (2 / d) := hup2
        _ ≤ 64 * (4 / (d + h)) := by linarith
        _ = 256 / (d + h) := by ring
        _ ≤ 1536 / (d + h) := by
            apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · push_neg at hle
      have h1 : (12 : ℝ) / h ≤ 24 / (d + h) := by
        rw [div_le_div_iff₀ hh (by positivity)]
        nlinarith
      calc ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, f j k
          ≤ 64 * (12 / h) := hup
        _ ≤ 64 * (24 / (d + h)) := by linarith
        _ = 1536 / (d + h) := by ring
  exact hgoal


lemma svb_dyadic_cube_sum_bound {d : ℝ} (hd : 0 < d) (J : ℕ)
    (hJle : dyadRadius J ≤ d) (hJge : d < 2 * dyadRadius J) :
    ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
      (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) * min ((dyadRadius j) ^ 3) ((dyadRadius k) ^ 3))
      ≤ 512 / d := by
  set f : ℕ → ℕ → ℝ := fun j k =>
    (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) * min ((dyadRadius j) ^ 3) ((dyadRadius k) ^ 3)) with hf
  have hsym : ∀ i j, f i j = f j i := by
    intro i j
    simp only [hf]
    rw [min_comm ((dyadRadius i) ^ 3) ((dyadRadius j) ^ 3)]
    ring
  have hnn : ∀ i j, 0 ≤ f i j := by
    intro i j
    simp only [hf]
    have hi : (0 : ℝ) ≤ (dyadRadius i) ^ 3 := by have := dyadRadius_pos i; positivity
    have hj : (0 : ℝ) ≤ (dyadRadius j) ^ 3 := by have := dyadRadius_pos j; positivity
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_min hi hj))
  have hstep := svb_symm_double_sum_le_two_upper f J hsym hnn
  have hUbound : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k ≤ 256 / d := by
    have hterm : ∀ j ∈ Finset.range J, ∀ k ∈ Finset.Ico j J, f j k =
        (4 : ℝ) ^ (j + 1) * (4 * dyadRadius k) := by
      intro j hj k hk
      have hjk : j ≤ k := (Finset.mem_Ico.mp hk).1
      have hle : dyadRadius k ≤ dyadRadius j := by
        unfold dyadRadius
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
      have hcube_le : (dyadRadius k) ^ 3 ≤ (dyadRadius j) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt (dyadRadius_pos k)) hle 3
      simp only [hf]
      rw [min_eq_right hcube_le, svb_pow4_mul_dyad_cube k]
    calc ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k
        = ∑ j ∈ Finset.range J, (4 : ℝ) ^ (j + 1) * ∑ k ∈ Finset.Ico j J, (4 * dyadRadius k) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.sum_congr rfl (fun k hk => hterm j hj k hk), Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range J, (4 : ℝ) ^ (j + 1) * (32 * dyadRadius j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ∑ k ∈ Finset.Ico j J, (4 * dyadRadius k) = 4 * ∑ k ∈ Finset.Ico j J, dyadRadius k := by
            rw [Finset.mul_sum]
          rw [h1]
          have h2 := svb_sum_dyad_Ico_le j J
          have hposj := dyadRadius_pos j
          linarith
      _ = 32 * ∑ j ∈ Finset.range J, ((4 : ℝ) ^ (j + 1) * dyadRadius j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_; ring
      _ = 32 * ∑ j ∈ Finset.range J, (4 * (2 : ℝ) ^ j) := by
          congr 1; refine Finset.sum_congr rfl fun j hj => ?_
          -- helper
          unfold dyadRadius
          have hmul : (2 : ℝ) ^ j * ((1 : ℝ) / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
          have h4eq : (4 : ℝ) ^ (j + 1) = 4 * (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
            have h2j : 2 * (j + 1) = 2 + j * 2 := by ring
            rw [h2j, pow_add, pow_mul]
            norm_num
            ring
          rw [h4eq]
          calc 4 * (2 : ℝ) ^ j * (2 : ℝ) ^ j * ((1 : ℝ) / 2) ^ j
              = 4 * (2 : ℝ) ^ j * ((2 : ℝ) ^ j * ((1 : ℝ) / 2) ^ j) := by ring
            _ = 4 * (2 : ℝ) ^ j := by rw [hmul, mul_one]
      _ = 128 * ∑ j ∈ Finset.range J, (2 : ℝ) ^ j := by rw [← Finset.mul_sum]; ring
      _ ≤ 128 * (2 : ℝ) ^ J := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [svb_geom_sum_two_range]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ J := by positivity
          linarith
      _ ≤ 256 / d := by
          have h2J : (2 : ℝ) ^ J ≤ 2 / d := by
            have h1 : (2 : ℝ) ^ J * dyadRadius J = 1 := by
              unfold dyadRadius
              rw [← mul_pow]; norm_num
            have hpos : 0 < (2 : ℝ) ^ J := by positivity
            have hlt : d * (2 : ℝ) ^ J < 2 := by
              have hmul := mul_lt_mul_of_pos_right hJge hpos
              calc d * (2 : ℝ) ^ J < (2 * dyadRadius J) * (2 : ℝ) ^ J := hmul
                _ = 2 * ((2 : ℝ) ^ J * dyadRadius J) := by ring
                _ = 2 := by rw [h1, mul_one]
            rw [le_div_iff₀ hd]
            linarith
          have := mul_le_mul_of_nonneg_left h2J (by norm_num : (0:ℝ) ≤ 128)
          have hring : (128 : ℝ) * (2 / d) = 256 / d := by ring
          linarith
  have h2 : 2 * ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico j J, f j k ≤ 2 * (256 / d) :=
    mul_le_mul_of_nonneg_left hUbound (by norm_num)
  have h2' : (2 : ℝ) * (256 / d) = 512 / d := by ring
  linarith [hstep, h2, h2']


/-! ## Measurability of the regularised kernel parts and shell sets -/

lemma regCentring_measurable_time (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (regCentringPulledBackKernel χ R f Φ t)) := by
  have hΦm : Measurable (Φ t 0) := (hΦ.pushes_measure t ht).measurable
  have hψ : Measurable (fun z : Phase => velocityScore f t (Φ t 0 z)) :=
    (m14_score_continuous hf hT0 ht).measurable.comp hΦm
  have hposm : Measurable (fun z : Phase => position (Φ t 0 z)) :=
    measurable_fst.comp hΦm
  have hE : Measurable (fun z : Phase =>
      regularisedRieszField 2 χ R f t (position (Φ t 0 z))) :=
    (m14_regField_measurable hf ht hχ hR).comp hposm
  have hinner : Measurable (fun z : Phase =>
      ⟪velocityScore f t (Φ t 0 z),
        regularisedRieszField 2 χ R f t (position (Φ t 0 z))⟫_ℝ) :=
    Measurable.inner hψ hE
  have h1 : Measurable (fun p : Phase × Phase =>
      ⟪velocityScore f t (Φ t 0 p.1),
        regularisedRieszField 2 χ R f t (position (Φ t 0 p.1))⟫_ℝ) :=
    hinner.comp (measurable_fst : Measurable (Prod.fst : Phase × Phase → Phase))
  have h2 : Measurable (fun p : Phase × Phase =>
      -⟪velocityScore f t (Φ t 0 p.1),
        regularisedRieszField 2 χ R f t (position (Φ t 0 p.1))⟫_ℝ) := h1.neg
  change Measurable (fun p : Phase × Phase =>
      -⟪velocityScore f t (Φ t 0 p.1),
        regularisedRieszField 2 χ R f t (position (Φ t 0 p.1))⟫_ℝ)
  exact h2

lemma regRaw_measurable_time (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (regRawPulledBackKernel χ R f Φ t)) := by
  have hfull : Measurable (Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ t)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ hR ht
  have hcent := regCentring_measurable_time hf hΦ hT0 hχ hR ht
  have heq : Function.uncurry (regRawPulledBackKernel χ R f Φ t) =
      fun p : Phase × Phase =>
        Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ t) p -
          Function.uncurry (regCentringPulledBackKernel χ R f Φ t) p := by
    funext p
    simp only [Function.uncurry, Function.uncurry_apply_pair]
    have h := regularisedPulledBackKernel_eq_regRaw_add_regCentring (χ := χ) (f := f)
      (Φ := Φ) R t p.1 p.2
    linarith
  rw [heq]
  exact hfull.sub hcent

lemma relDistance_continuous_soft (hframe : SoftVlasovFrameFields T0 f Φ) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun p : Phase × Phase => relDistance Φ t p) := by
  have hc : Continuous (fun z : Phase => Φ t 0 z) := svb_flow_space_continuous hframe ht
  have h1 : Continuous (fun p : Phase × Phase => position (Φ t 0 p.1)) :=
    continuous_fst.comp (hc.comp continuous_fst)
  have h2 : Continuous (fun p : Phase × Phase => position (Φ t 0 p.2)) :=
    continuous_fst.comp (hc.comp continuous_snd)
  exact continuous_norm.comp (h1.sub h2)

lemma measurableSet_ballSet_soft (hframe : SoftVlasovFrameFields T0 f Φ) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) (a : ℝ) :
    MeasurableSet (ballSet Φ a t) :=
  (relDistance_continuous_soft hframe ht).measurable measurableSet_Iic

lemma measurableSet_shellSet_soft (hframe : SoftVlasovFrameFields T0 f Φ) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) (a : ℝ) :
    MeasurableSet (shellSet Φ a t) := by
  have hc := relDistance_continuous_soft hframe ht
  have h1 : MeasurableSet {p : Phase × Phase | a / 2 < relDistance Φ t p} :=
    hc.measurable measurableSet_Ioi
  have h2 : MeasurableSet {p : Phase × Phase | relDistance Φ t p ≤ a} :=
    hc.measurable measurableSet_Iic
  exact h1.inter h2

lemma measurableSet_ballVisit_soft (hframe : SoftVlasovFrameFields T0 f Φ) {t t' : ℝ}
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0) (a b : ℝ) :
    MeasurableSet {p : Phase × Phase |
      relDistance Φ t p ≤ a ∧ relDistance Φ t' p ≤ b} :=
  (measurableSet_ballSet_soft hframe ht a).inter (measurableSet_ballSet_soft hframe ht' b)

end RieszChaos.ProofsB
