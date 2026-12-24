module

public import RieszChaos.Proofs.TbGrid2

/-!
# Bump masses, second moments and the Cauchy–Schwarz mass bound (brief Part B, items 1–2)

Notation: `μ = vlasovMeasure f 0` (a probability measure under `PathLossProfile`),
`bumpAt m c` the bumps of `Loss/Tubes.lean`, `bumpMass μ m c = ∫ bumpAt m c dμ`.

* `tb_dens_lower`: `f_0 ≥ lo > 0` on a ball.
* `tb_bumpMass_upper`, `tb_bumpSq_upper`, `tb_bumpSq_lower`: two-sided bounds of the
  mass `μ_c` and of `d_c = ∫ bumpAt² dμ` at a centre `c` of the fixed ball.
* `tb_cs`: `(∫ g)² ≤ (∫ g²) μ(S)` for `g = 0` off `S`.
* `tb_bump_cs`: `μ_c² ≤ d_c · μ(ball c (1/2m))`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- The `L²` inner product of two `MemLp` functions is the integral of their product. -/
lemma tb_inner_L2 {μ : Measure Phase} {g k : Phase → ℝ} (hg : MemLp g 2 μ) (hk : MemLp k 2 μ) :
    ⟪hg.toLp g, hk.toLp k⟫_ℝ = ∫ z, g z * k z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp] with z h1 h2
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h1, h2]; ring

/-- Cauchy–Schwarz for a function vanishing off `S`: `(∫ g)² ≤ (∫ g²) μ(S)`. -/
lemma tb_cs {μ : Measure Phase} [IsFiniteMeasure μ] {g : Phase → ℝ} {S : Set Phase}
    (hg : MemLp g 2 μ) (hS : MeasurableSet S) (hgS : ∀ z, z ∉ S → g z = 0) :
    (∫ z, g z ∂μ) ^ 2 ≤ (∫ z, g z * g z ∂μ) * μ.real S := by
  set k : Phase → ℝ := S.indicator (fun _ => (1 : ℝ)) with hkdef
  have hk : MemLp k 2 μ := (memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet
  have hgk : ∀ z, g z * k z = g z := by
    intro z
    by_cases hz : z ∈ S
    · simp [hkdef, hz]
    · simp [hkdef, hz, hgS z hz]
  have hkk : ∀ z, k z * k z = k z := by
    intro z
    by_cases hz : z ∈ S
    · simp [hkdef, hz]
    · simp [hkdef, hz]
  have hI : ∫ z, k z * k z ∂μ = μ.real S := by
    simp only [hkk]
    rw [hkdef, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  have h1 := real_inner_mul_inner_self_le (hg.toLp g) (hk.toLp k)
  rw [tb_inner_L2 hg hk, tb_inner_L2 hg hg, tb_inner_L2 hk hk] at h1
  simp only [hgk, hI] at h1
  rw [sq]
  exact h1

/-- Integral bound by a constant on a set, for an integrable function dominated by it. -/
lemma tb_int_le_indicator {μ : Measure Phase} [IsFiniteMeasure μ] {g : Phase → ℝ}
    {S : Set Phase} {M : ℝ} (hS : MeasurableSet S) (hgi : Integrable g μ)
    (hgS : ∀ z, g z ≤ S.indicator (fun _ => M) z) :
    ∫ z, g z ∂μ ≤ μ.real S * M := by
  calc ∫ z, g z ∂μ ≤ ∫ z, S.indicator (fun _ => M) z ∂μ :=
        integral_mono hgi ((integrable_const M).indicator hS) hgS
    _ = μ.real S * M := by rw [integral_indicator_const _ hS, smul_eq_mul]

/-- A bump vanishes off the open ball of radius `1/(2m)`. -/
lemma tb_bump_zero_off {m : ℕ} (hm : 0 < m) {c z : Phase} (hz : z ∉ ball c (1 / (2 * (m : ℝ)))) :
    bumpAt m c z = 0 := by
  have : z ∉ Function.support (bumpAt m c) := by
    rw [support_bumpAt m hm c]; exact hz
  exact Function.notMem_support.mp this

/-- A bump equals `m³` on the ball of radius `1/(4m)`. -/
lemma tb_bump_one {m : ℕ} (hm : 1 ≤ m) {c z : Phase} (hz : z ∈ closedBall c (1 / (4 * (m : ℝ)))) :
    bumpAt m c z = (m : ℝ) ^ 3 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mem_closedBall, dist_eq_norm] at hz
  have hn : ‖(m : ℝ) • (z - c)‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
    have : (m : ℝ) * ‖z - c‖ ≤ (m : ℝ) * (1 / (4 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hz hm0.le
    have e : (m : ℝ) * (1 / (4 * (m : ℝ))) = 1 / 4 := by field_simp
    linarith
  unfold bumpAt
  have hb1 : baseBump ((m : ℝ) • (z - c)) = 1 := by
    show baseBumpData ((m : ℝ) • (z - c)) = 1
    exact baseBumpData.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hn)
  rw [hb1, mul_one]

lemma tb_bump_sq_integrable (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (c : Phase) :
    Integrable (fun z => bumpAt m c z ^ 2) μ := by
  have h := ((bumpAt_isSmoothBounded m c).mul (bumpAt_isSmoothBounded m c)).memLp (μ := μ)
    |>.integrable (by norm_num)
  simpa only [sq] using h

/-- Lower density bound on a closed ball, from continuity and positivity of `f_0`. -/
lemma tb_dens_lower (h : PathLossProfile T f) (K : ℝ) (hK : 0 ≤ K) :
    ∃ lo : ℝ, 0 < lo ∧ ∀ q ∈ closedBall (0 : Phase) K, lo ≤ f 0 q := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := tb_zero_mem h.hT
  have hc : ContinuousOn (f 0) (closedBall (0 : Phase) K) :=
    ((h.contDiff_two 0 h0).continuous).continuousOn
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_closedBall (0 : Phase) K).exists_isMinOn
    (⟨0, mem_closedBall_self hK⟩ : (closedBall (0 : Phase) K).Nonempty) hc
  exact ⟨f 0 q₀, h.positive 0 h0 q₀, fun q hq => hmin hq⟩

/-- Mass of a centred closed ball of radius `ρ` in the fixed box, two-sided. -/
lemma tb_real_cube_le (h : PathLossProfile T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {K F : ℝ} (hF : 0 ≤ F) (hdens : ∀ q ∈ closedBall (0 : Phase) K, f 0 q ≤ F)
    {c : Phase} {ρ : ℝ} (hρ : 0 ≤ ρ) (hK : closedBall c ρ ⊆ closedBall (0 : Phase) K) :
    (vlasovMeasure f 0).real (closedBall c ρ) ≤ F * (ρ ^ 3 * tbW) ^ 2 := by
  have := tb_cube_mass_le hF hdens c hρ hK
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hF (sq_nonneg _)) this

lemma tb_real_cube_ge {lo : ℝ} (hlo : 0 ≤ lo) {K : ℝ}
    (hdens : ∀ q ∈ closedBall (0 : Phase) K, lo ≤ f 0 q) {c : Phase} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hK : closedBall c ρ ⊆ closedBall (0 : Phase) K) [IsFiniteMeasure (vlasovMeasure f 0)] :
    lo * (ρ ^ 3 * tbW) ^ 2 ≤ (vlasovMeasure f 0).real (closedBall c ρ) := by
  have hlb := tb_mu_ge (m0 := lo) (fun q hq => hdens q (hK hq)) measurableSet_closedBall
    (subset_refl (closedBall c ρ))
  rw [tb_volume_phase_ball c hρ] at hlb
  have hX : 0 ≤ ρ ^ 3 * tbW := mul_nonneg (pow_nonneg hρ 3) tbW_pos.le
  have e : ENNReal.ofReal lo * (ENNReal.ofReal (ρ ^ 3 * tbW) * ENNReal.ofReal (ρ ^ 3 * tbW))
      = ENNReal.ofReal (lo * (ρ ^ 3 * tbW) ^ 2) := by
    rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hlo]
    congr 1; ring
  rw [e] at hlb
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlb

/-- Upper bound for the bump mass at a centre of the fixed ball. -/
lemma tb_bumpMass_upper (h : PathLossProfile T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {hi : ℝ} (hhi : 0 ≤ hi)
    (hdens : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), f 0 q ≤ hi)
    {m : ℕ} (hm : 1 ≤ m) {c : Phase} (hc : c ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    bumpMass (vlasovMeasure f 0) m c ≤ hi * tbW ^ 2 / 64 * (1 / (m : ℝ)) ^ 3 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (2 * (m : ℝ)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hsub : closedBall c ρ ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro q hq
    have h1 := hc
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [mem_closedBall] at hq
    have hρ1 : ρ ≤ 1 := by
      rw [hρdef, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have := norm_le_insert' q c
    linarith [dist_eq_norm q c]
  have hcube := tb_real_cube_le h hhi hdens hρ0 hsub
  have hint : ∫ z, bumpAt m c z ∂(vlasovMeasure f 0) ≤
      (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 3 := by
    refine tb_int_le_indicator measurableSet_closedBall (bumpAt_integrable m c) ?_
    intro z
    by_cases hz : z ∈ closedBall c ρ
    · rw [indicator_of_mem hz]; exact bumpAt_le m c z
    · rw [indicator_of_notMem hz]
      have : z ∉ ball c ρ := fun h' => hz (ball_subset_closedBall h')
      rw [tb_bump_zero_off (by omega) this]
  unfold bumpMass
  calc ∫ z, bumpAt m c z ∂(vlasovMeasure f 0)
      ≤ (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 3 := hint
    _ ≤ (hi * (ρ ^ 3 * tbW) ^ 2) * (m : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hcube (by positivity)
    _ = hi * tbW ^ 2 / 64 * (1 / (m : ℝ)) ^ 3 := by
        rw [hρdef]; field_simp; ring

/-- Upper bound for the second moment `d_c = ∫ bumpAt² dμ`. -/
lemma tb_bumpSq_upper (h : PathLossProfile T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {hi : ℝ} (hhi : 0 ≤ hi)
    (hdens : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), f 0 q ≤ hi)
    {m : ℕ} (hm : 1 ≤ m) {c : Phase} (hc : c ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0) ≤ hi * tbW ^ 2 / 64 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (2 * (m : ℝ)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hsub : closedBall c ρ ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro q hq
    have h1 := hc
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [mem_closedBall] at hq
    have hρ1 : ρ ≤ 1 := by
      rw [hρdef, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have := norm_le_insert' q c
    linarith [dist_eq_norm q c]
  have hcube := tb_real_cube_le h hhi hdens hρ0 hsub
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  have hint : ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0) ≤
      (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 := by
    refine tb_int_le_indicator measurableSet_closedBall (tb_bump_sq_integrable _ m c) ?_
    intro z
    by_cases hz : z ∈ closedBall c ρ
    · rw [indicator_of_mem hz]
      have h0 := bumpAt_nonneg m c z
      have h1 := bumpAt_le m c z
      have : bumpAt m c z ^ 2 ≤ ((m : ℝ) ^ 3) ^ 2 := by nlinarith
      nlinarith
    · rw [indicator_of_notMem hz]
      have : z ∉ ball c ρ := fun h' => hz (ball_subset_closedBall h')
      rw [tb_bump_zero_off (by omega) this]; simp
  calc ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0)
      ≤ (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 := hint
    _ ≤ (hi * (ρ ^ 3 * tbW) ^ 2) * (m : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right hcube hm6
    _ = hi * tbW ^ 2 / 64 := by rw [hρdef]; field_simp; ring

/-- Lower bound for the second moment `d_c = ∫ bumpAt² dμ`. -/
lemma tb_bumpSq_lower (h : PathLossProfile T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {lo : ℝ} (hlo : 0 < lo)
    (hdens : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), lo ≤ f 0 q)
    {m : ℕ} (hm : 1 ≤ m) {c : Phase} (hc : c ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    lo * tbW ^ 2 / 4096 ≤ ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (4 * (m : ℝ)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hsub : closedBall c ρ ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro q hq
    have h1 := hc
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [mem_closedBall] at hq
    have hρ1 : ρ ≤ 1 := by
      rw [hρdef, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have := norm_le_insert' q c
    linarith [dist_eq_norm q c]
  have hreal := tb_real_cube_ge hlo.le hdens hρ0 hsub
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  have hint : (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 ≤
      ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0) := by
    have hI : ∫ z, (closedBall c ρ).indicator (fun _ => (m : ℝ) ^ 6) z ∂(vlasovMeasure f 0)
        = (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 := by
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    rw [← hI]
    refine integral_mono ((integrable_const _).indicator measurableSet_closedBall)
      (tb_bump_sq_integrable _ m c) ?_
    intro z
    by_cases hz : z ∈ closedBall c ρ
    · rw [indicator_of_mem hz]
      show (m : ℝ) ^ 6 ≤ bumpAt m c z ^ 2
      rw [tb_bump_one hm hz]; exact le_of_eq (by ring)
    · rw [indicator_of_notMem hz]
      show (0 : ℝ) ≤ bumpAt m c z ^ 2
      positivity
  calc lo * tbW ^ 2 / 4096 = lo * (ρ ^ 3 * tbW) ^ 2 * (m : ℝ) ^ 6 := by
        rw [hρdef]; field_simp; ring
    _ ≤ (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right hreal hm6
    _ ≤ _ := hint

/-- The Cauchy–Schwarz mass bound at one bump: `μ_c² ≤ d_c · μ(ball c (1/(2m)))`. -/
lemma tb_bump_cs (μ : Measure Phase) [IsFiniteMeasure μ] {m : ℕ} (hm : 0 < m) (c : Phase) :
    (bumpMass μ m c) ^ 2 ≤ (∫ z, bumpAt m c z ^ 2 ∂μ) *
      μ.real (ball c (1 / (2 * (m : ℝ)))) := by
  have hg := (bumpAt_isSmoothBounded m c).memLp (μ := μ)
  have key := tb_cs hg measurableSet_ball (fun z hz => tb_bump_zero_off hm hz)
  have e : ∫ z, bumpAt m c z ^ 2 ∂μ = ∫ z, bumpAt m c z * bumpAt m c z ∂μ := by
    simp only [sq]
  rw [e]
  exact key

end RieszChaos
