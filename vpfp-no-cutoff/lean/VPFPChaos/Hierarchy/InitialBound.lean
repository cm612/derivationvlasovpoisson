module

public import VPFPChaos.Hierarchy.InitialDens
public import VPFPChaos.Hierarchy.InitialY
public import VPFPChaos.Limit.Kernel

/-!
# Initial estimate, part B: pair energy and the exponential weight (blueprint I1)

This file proves the last three statements of the shorter proof of `initial_Y_bound`
(`harness/blueprint/HIERARCHY.md`, last section; statements in `harness/blueprint/lean/InitY.lean`):

* `pair_g_sum`: on the retained set, the pair sum of `g` over the first `k` particles is at most `C k`
  (whole space: `|g(x)| ≤ c/|x|`; torus: `|g(x)| ≤ c/dper(x) + C_g` by lattice reduction into the cube
  and the singular expansion of `g`).
* `initMarg_weight`: the weight `ω e^{l_0 H_k}` at time `0` has `∫ dinitMarg ≤ C^k`, with `C` independent
  of `l_0 < α/4`. Particles are integrated against `initialMeasure fIn`; the transformed velocities
  `v_i + B_0` are controlled by `|B_0| < 1`, and the factor `ω ≤ e²` by the position support.
* `initial_Y_bound`: `Y_k ≤ S^{255 k} C^k` from the interpolation, `initMarg_le` and `theta_law_le`.

Auxiliary declarations: `pair_bound_gen`, `g_bound_whole`, `g_bound_torus`, `wk_transformed_le`,
`lintegral_pi_prod_const`, `lintegral_h_le` and the almost-everywhere support lemmas.
-/

@[expose] public section

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology VPFPChaos.Dynkin VPFPChaos
open scoped NNReal ENNReal

namespace VPFPChaos.Hierarchy

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²` in a normed space. -/
theorem sq_norm_add_le_aux {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Pair-sum bound on the retained set, for a general geometry with a pair kernel bound
`|g(x)| ≤ c/dper(x) + C_g`. The constant is `2c(1+|A_0|) + 2 C_g`. -/
theorem pair_bound_gen (I : Interaction) (A0 : ℝ) (N : ℕ) [NeZero N] (z : Config N)
    (hz : ¬ Disc I.geom N A0 z) {k : ℕ} (hk : k ≤ N) (Cg : ℝ) (hCg : 0 ≤ Cg)
    (hg : ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
      |I.g x| ≤ I.c * (Metric.infDist x I.geom.periods)⁻¹ + Cg) :
    |(2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (Fin.castLE hk i)).1 - (z (Fin.castLE hk j)).1) else 0)| ≤
      2 * I.c * (1 + |A0|) * k + 2 * Cg * k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hN' : (N : ℝ) ≠ 0 := hN.ne'
  have hc := I.c_pos
  have hdisc : ∀ a b : Fin N, a ≠ b → Dd N ^ 2 < rd I.geom (z a).1 (z b).1 := by
    intro a b hab
    by_contra h
    push_neg at h
    exact hz (Or.inr ⟨a, b, hab, h⟩)
  have hQi : ∀ a : Fin N, Qi I.geom N z a < A0 := by
    intro a
    by_contra h
    push_neg at h
    exact hz (Or.inl ⟨a, h⟩)
  have hgabs : ∀ a b : Fin N, a ≠ b →
      |I.g ((z a).1 - (z b).1)| ≤ I.c * (rd I.geom (z a).1 (z b).1)⁻¹ + Cg := by
    intro a b hab
    have hpos : 0 < rd I.geom (z a).1 (z b).1 :=
      lt_of_le_of_lt (sq_nonneg _) (hdisc a b hab)
    exact hg ((z a).1 - (z b).1) hpos
  set a : Fin k → Fin N := fun i => Fin.castLE hk i with ha
  set Q : Fin k → Fin k → ℝ := fun i j => Qf N (rd I.geom (z (a i)).1 (z (a j)).1) with hQdef
  have hterm : ∀ i j : Fin k,
      |(if i < j then I.g ((z (a i)).1 - (z (a j)).1) else 0)| ≤ (I.c + Cg) + I.c * Q i j := by
    intro i j
    have hQ0 : 0 ≤ Q i j := Qf_nonneg N _
    split_ifs with hij
    · have hne : a i ≠ a j := fun h => (ne_of_lt hij) (Fin.castLE_injective hk h)
      have h1 := hgabs _ _ hne
      have := inv_le_one_add_Qf N (hdisc _ _ hne)
      have h2 : I.c * (rd I.geom (z (a i)).1 (z (a j)).1)⁻¹ ≤
          I.c * (1 + Qf N (rd I.geom (z (a i)).1 (z (a j)).1)) :=
        mul_le_mul_of_nonneg_left this hc.le
      linarith [h1, h2]
    · simp only [abs_zero]
      have : 0 ≤ I.c * Q i j := mul_nonneg hc.le hQ0
      linarith
  have hrow : ∀ i : Fin k, ∑ j : Fin k, Q i j ≤ N * |A0| := by
    intro i
    have hF : ∀ x : Fin N, 0 ≤ Qf N (rd I.geom (z (a i)).1 (z x).1) := fun x => Qf_nonneg N _
    calc ∑ j : Fin k, Q i j
        = ∑ x ∈ Finset.univ.image (Fin.castLE hk),
            Qf N (rd I.geom (z (a i)).1 (z x).1) := by
          rw [Finset.sum_image (fun x _ y _ h => Fin.castLE_injective hk h)]
      _ ≤ ∑ x : Fin N, Qf N (rd I.geom (z (a i)).1 (z x).1) :=
          Finset.sum_le_univ_sum_of_nonneg (fun x => hF x)
      _ = N * Qi I.geom N z (a i) := by
          unfold Qi
          rw [← mul_assoc, mul_inv_cancel₀ hN', one_mul]
      _ ≤ N * |A0| := mul_le_mul_of_nonneg_left ((hQi (a i)).le.trans (le_abs_self _)) hN.le
  have hS : |∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (a i)).1 - (z (a j)).1) else 0)| ≤
      k * k * (I.c + Cg) + I.c * (k * (N * |A0|)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans ?_
    have hsum : ∑ i : Fin k, ∑ j : Fin k, ((I.c + Cg) + I.c * Q i j) =
        (k : ℝ) * (k * (I.c + Cg)) + I.c * ∑ i : Fin k, ∑ j : Fin k, Q i j := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    have hQtot : ∑ i : Fin k, ∑ j : Fin k, Q i j ≤ k * (N * |A0|) := by
      refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
      simp
    nlinarith [hQtot, hc]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hfin : (2 / (N : ℝ)) * (k * k * (I.c + Cg) + I.c * (k * (N * |A0|))) ≤
      2 * I.c * (1 + |A0|) * k + 2 * Cg * k := by
    have hA : (2 / (N : ℝ)) * (k * k * (I.c + Cg)) ≤ 2 * k * (I.c + Cg) := by
      have h1 : (k : ℝ) * k * (I.c + Cg) ≤ N * k * (I.c + Cg) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkN hk0) (by linarith)
      calc (2 / (N : ℝ)) * (k * k * (I.c + Cg)) ≤ (2 / (N : ℝ)) * (N * k * (I.c + Cg)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * k * (I.c + Cg) := by field_simp
    have hB : (2 / (N : ℝ)) * (I.c * (k * (N * |A0|))) = 2 * I.c * |A0| * k := by
      field_simp
    rw [mul_add]
    nlinarith [hA, hB]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))]
  calc 2 / (N : ℝ) * |∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (a i)).1 - (z (a j)).1) else 0)|
      ≤ 2 / (N : ℝ) * (k * k * (I.c + Cg) + I.c * (k * (N * |A0|))) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ 2 * I.c * (1 + |A0|) * k + 2 * Cg * k := hfin

/-- Whole space: the kernel is `ε c / |x|`, so `|g(x)| ≤ c / dper(x)` with no constant. -/
theorem g_bound_whole (I : Interaction) (hI : I.geom = .whole) :
    ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
      |I.g x| ≤ I.c * (Metric.infDist x I.geom.periods)⁻¹ + 0 := by
  intro x hx
  have hper : I.geom.periods = {0} := by rw [hI]; rfl
  rw [hper] at hx ⊢
  have hx' : Metric.infDist x ({0} : Set Pos) = ‖x‖ := by
    rw [Metric.infDist_singleton, dist_zero_right]
  have hne : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [I.g_whole hI x hne, hx', add_zero]
  rcases I.ε_eq with he | he <;> simp [he, abs_div, abs_of_pos I.c_pos, div_eq_mul_inv]

/-- Torus: `|g(x)| ≤ c / dper(x) + C_g` for `dper(x) > 0`, by reduction of `x` modulo the lattice into the
cube `[-1/2, 1/2)³` and the singular expansion of `g` near `0` (`g_singular`), with `g` bounded on the
compact annulus `{s ≤ ‖y‖ ≤ 9/10}` where it is smooth (`g_smooth`). -/
theorem g_bound_torus (I : Interaction) (hT : I.geom = .torus) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
      |I.g x| ≤ I.c * (Metric.infDist x I.geom.periods)⁻¹ + Cg := by
  obtain ⟨r, hr, h, hhC, hh⟩ := I.g_singular hT
  rw [hT]
  set s : ℝ := min (r / 2) (1 / 2) with hs_def
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s ≤ r / 2 := min_le_left _ _
  have hs2 : s ≤ 1 / 2 := min_le_right _ _
  have hcontH : ContinuousOn h (Metric.closedBall (0 : Pos) (r / 2)) :=
    hhC.continuousOn.mono (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Pos) (r / 2)).exists_bound_of_continuousOn hcontH
  set K : Set Pos := Metric.closedBall (0 : Pos) (9 / 10) ∩ {x | s ≤ ‖x‖} with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : Pos) (9 / 10)).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hKper : ∀ x ∈ K, x ∉ Geometry.periods Geometry.torus := by
    intro x hx hmem
    have hxl : x ∈ Geometry.lattice := hmem
    have hx1 : ‖x‖ < 1 := by
      have := hx.1
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    have hx0 : x = 0 := lattice_eq_zero_of_norm_lt_one hxl hx1
    have hx2 : s ≤ ‖x‖ := hx.2
    rw [hx0, norm_zero] at hx2
    linarith
  have hKsub : K ⊆ I.geom.periodsᶜ := by
    intro x hx
    rw [hT]
    exact hKper x hx
  have hcontG : ContinuousOn I.g K := I.g_smooth.continuousOn.mono hKsub
  obtain ⟨M2, hM2⟩ := hKc.exists_bound_of_continuousOn hcontG
  refine ⟨max M1 0 + max M2 0, add_nonneg (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro x hx
  set n : Pos := WithLp.toLp 2 (fun i : Fin 3 => ((⌊x i + 1 / 2⌋ : ℤ) : ℝ)) with hn_def
  have hn : n ∈ Geometry.lattice := fun i => ⟨⌊x i + 1 / 2⌋, rfl⟩
  set y : Pos := x - n with hy_def
  have hx_eq : x = y + n := by rw [hy_def]; abel
  have hcube : ∀ i, y i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
    intro i
    have hyi : y i = x i - ((⌊x i + 1 / 2⌋ : ℤ) : ℝ) := by
      rw [hy_def, hn_def]
      simp
    have h1 := Int.floor_le (x i + 1 / 2)
    have h2 := Int.lt_floor_add_one (x i + 1 / 2)
    rw [hyi]
    constructor <;> linarith
  have hgy : I.g x = I.g y := by
    rw [hx_eq]
    exact I.g_periodic hT y n hn
  have hnS : n ∈ latticeSub := hn
  have hdy : Metric.infDist x (Geometry.periods Geometry.torus) =
      Metric.infDist y (Geometry.periods Geometry.torus) := by
    have := dper_torus_add_lattice hnS y
    unfold dper at this
    rw [← hx_eq] at this
    exact this
  rw [hgy, hdy]
  have hdpos : 0 < Metric.infDist y (Geometry.periods Geometry.torus) := by
    rw [← hdy]; exact hx
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, Metric.infDist_zero_of_mem (Geometry.zero_mem_periods Geometry.torus)] at hdpos
    exact lt_irrefl _ hdpos
  have hcb : ∀ i, |y i| ≤ 1 / 2 := fun i => abs_le.2 ⟨by linarith [(hcube i).1], (hcube i).2.le⟩
  by_cases hA : ‖y‖ < s
  · have hyball : y ∈ Metric.ball (0 : Pos) r := by
      rw [mem_ball_zero_iff]; linarith
    have hycb : y ∈ Metric.closedBall (0 : Pos) (r / 2) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hdle : Metric.infDist y (Geometry.periods Geometry.torus) ≤ ‖y‖ := by
      have := Metric.infDist_le_dist_of_mem (x := y) (Geometry.zero_mem_periods Geometry.torus)
      rwa [dist_zero_right] at this
    have hdeq : Metric.infDist y (Geometry.periods Geometry.torus) = ‖y‖ :=
      dper_torus_eq_norm hcube (lt_of_le_of_lt hdle (by linarith))
    rw [hdeq, hh y hyball hy_ne]
    have hεabs : |I.ε * I.c / ‖y‖| = I.c * ‖y‖⁻¹ := by
      rcases I.ε_eq with he | he <;> simp [he, abs_div, abs_of_pos I.c_pos, div_eq_mul_inv]
    have hMh : |h y| ≤ max M1 0 := by
      rw [← Real.norm_eq_abs]; exact (hM1 y hycb).trans (le_max_left _ _)
    calc |I.ε * I.c / ‖y‖ + h y| ≤ |I.ε * I.c / ‖y‖| + |h y| := abs_add_le _ _
      _ = I.c * ‖y‖⁻¹ + |h y| := by rw [hεabs]
      _ ≤ I.c * ‖y‖⁻¹ + (max M1 0 + max M2 0) := by linarith [le_max_right M2 0]
  · push_neg at hA
    have hsq : ‖y‖ ^ 2 ≤ 3 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hb : ∀ i, ‖y i‖ ^ 2 ≤ 1 / 4 := by
        intro i
        rw [Real.norm_eq_abs]
        nlinarith [hcb i, abs_nonneg (y i)]
      linarith [hb 0, hb 1, hb 2]
    have hnorm : ‖y‖ ≤ 9 / 10 := by nlinarith [norm_nonneg y]
    have hyK : y ∈ K := ⟨by rw [mem_closedBall_zero_iff]; exact hnorm, hA⟩
    have hMg : |I.g y| ≤ max M2 0 := by
      rw [← Real.norm_eq_abs]; exact (hM2 y hyK).trans (le_max_left _ _)
    have hnn : 0 ≤ I.c * (Metric.infDist y (Geometry.periods Geometry.torus))⁻¹ :=
      mul_nonneg I.c_pos.le (inv_nonneg.2 hdpos.le)
    linarith [le_max_right M1 0]

/-- **Pair energy on the retained set** (blueprint I1, step 5): the pair sum of `g` over the first `k`
particles is at most `C k`, uniformly in `N`, `k ≤ N` and the configuration. -/
theorem pair_g_sum (I : Interaction) (A0 : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (z : Config N),
    ¬ Disc I.geom N A0 z → ∀ {k : ℕ} (hk : k ≤ N),
      |(2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (Fin.castLE hk i)).1 - (z (Fin.castLE hk j)).1) else 0)| ≤ C * k := by
  obtain ⟨Cg, hCg, hg⟩ : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
      |I.g x| ≤ I.c * (Metric.infDist x I.geom.periods)⁻¹ + Cg := by
    rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hW | hT
    · exact ⟨0, le_rfl, g_bound_whole I hW⟩
    · exact g_bound_torus I hT
  have hc := I.c_pos.le
  have h3 : (0 : ℝ) ≤ 1 + |A0| := by positivity
  have h4 : 0 ≤ 2 * I.c * (1 + |A0|) := mul_nonneg (mul_nonneg (by norm_num) hc) h3
  refine ⟨2 * I.c * (1 + |A0|) + 2 * Cg, by linarith, fun N _ z hz {k} hk => ?_⟩
  calc _ ≤ 2 * I.c * (1 + |A0|) * k + 2 * Cg * k := pair_bound_gen I A0 N z hz hk Cg hCg hg
    _ = (2 * I.c * (1 + |A0|) + 2 * Cg) * k := by ring

/-- `ω ≥ 0`. -/
theorem omegaW_nonneg (x : Pos) : 0 ≤ omegaW x := by
  unfold omegaW
  positivity

/-- `ω(x) = exp √(1 + |x|²) ≤ e²` when `|x|² ≤ 3`. -/
theorem omegaW_le_exp_two {x : Pos} (h : ‖x‖ ^ 2 ≤ 3) : omegaW x ≤ Real.exp 2 := by
  unfold omegaW
  apply Real.exp_le_exp.mpr
  have h1 : Real.sqrt (1 + ‖x‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- The norm of a point of the torus cell `[0,1)³` has `|x|² ≤ 3`. -/
theorem norm_sq_le_three_of_cell {x : Pos} (hx : x ∈ Geometry.cell Geometry.torus) : ‖x‖ ^ 2 ≤ 3 := by
  have hx' : ∀ i, 0 ≤ x i ∧ x i < 1 := hx
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hb : ∀ i, ‖x i‖ ^ 2 ≤ 1 := by
    intro i
    have h1 := hx' i
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
    nlinarith [h1.1, h1.2]
  linarith [hb 0, hb 1, hb 2]

/-- The norm of a point of the unit ball has `|x|² ≤ 3`. -/
theorem norm_sq_le_three_of_ball {x : Pos} (hx : x ∈ Metric.ball (0 : Pos) 1) : ‖x‖ ^ 2 ≤ 3 := by
  rw [mem_ball_zero_iff] at hx
  nlinarith [norm_nonneg x]

/-- On `ℝ³` the first transformed particle sits at `Y` (a translation of `x_0` by itself). -/
theorem thetaInit_apply_whole (I : Interaction) (hT : I.geom ≠ .torus) {N : ℕ} (hN : 0 < N)
    (z : Config N) (Y B0 : Pos) (j : Fin N) :
    thetaInit I N z Y B0 j = ((z j).1 - (z ⟨0, hN⟩).1 + Y, (z j).2 + B0) := by
  unfold thetaInit
  rw [if_neg hT, dif_pos hN]

/-- **Pointwise weight bound on the transformed configuration.** On the retained set, the weight of the
first `k` transformed particles is at most `∏_i e² e^{l_0(2|v_i|²+2)}` times `e^{l_0 C_p k}`, where the
velocities satisfy `|v_i + B_0|² ≤ 2|v_i|² + 2` (`|B_0| < 1`) and `ω ≤ e²` on the positions. -/
theorem wk_transformed_le (I : Interaction) (A0 : ℝ) (N : ℕ) [NeZero N] {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N)
    (κ l0 : ℝ) (hl0 : 0 ≤ l0) (Cp : ℝ)
    (hpair : ∀ z : Config N, ¬ Disc I.geom N A0 z →
      |(2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        (if i < j then I.g ((z (Fin.castLE hk i)).1 - (z (Fin.castLE hk j)).1) else 0)| ≤ Cp * k)
    (q : Config N × (Pos × Pos)) (hY : q.2.1 ∈ Metric.ball (0 : Pos) 1)
    (hB : q.2.2 ∈ Metric.ball (0 : Pos) 1) (hD : ∀ i, q.1 i ∈ I.geom.domain)
    (hS : ¬ Disc I.geom N A0 (thetaInit I N q.1 q.2.1 q.2.2)) :
    wk I N hk0 l0 κ 0 (fun i : Fin k => thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)) ≤
      (∏ i : Fin k, Real.exp 2 * Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2))) *
        Real.exp (l0 * (Cp * k)) := by
  have hN : 0 < N := Nat.pos_of_neZero N
  have hlam : lam l0 κ 0 = l0 := by simp [lam]
  have hpairb := (abs_le.mp (hpair _ hS)).2
  have hvel : ∀ i : Fin k, ‖(thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)).2‖ ^ 2 ≤
      2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2 := by
    intro i
    rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hW | hT
    · have hTw : I.geom ≠ .torus := by rw [hW]; simp
      rw [thetaInit_apply_whole I hTw hN]
      have hb : ‖q.2.2‖ ^ 2 ≤ 1 := by
        rw [mem_ball_zero_iff] at hB
        nlinarith [norm_nonneg q.2.2]
      have := sq_norm_add_le_aux (q.1 (Fin.castLE hk i)).2 q.2.2
      simp only
      nlinarith [this, hb]
    · have hTt : I.geom = .torus := hT
      have hyi : thetaInit I N q.1 q.2.1 q.2.2 = q.1 := by
        unfold thetaInit
        rw [if_pos hTt]
      rw [hyi]
      nlinarith [sq_nonneg ‖(q.1 (Fin.castLE hk i)).2‖]
  have homega : omegaFac I.geom hk0 (fun i : Fin k => thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)) ≤
      (Real.exp 2) ^ k := by
    rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hW | hT
    · have hTw : I.geom ≠ .torus := by rw [hW]; simp
      unfold omegaFac
      rw [if_pos hW]
      have hcast : Fin.castLE hk ⟨0, hk0⟩ = ⟨0, hN⟩ := Fin.ext rfl
      have hpos : (thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk ⟨0, hk0⟩)).1 = q.2.1 := by
        rw [thetaInit_apply_whole I hTw hN, hcast]
        simp
      simp only [hpos]
      exact (omegaW_le_exp_two (norm_sq_le_three_of_ball hY)).trans
        (le_self_pow₀ (Real.one_le_exp (by norm_num)) hk0.ne')
    · have hyi : thetaInit I N q.1 q.2.1 q.2.2 = q.1 := by
        unfold thetaInit
        rw [if_pos hT]
      unfold omegaFac
      rw [if_neg (by simp [hT])]
      simp only [hyi]
      have hcell : ∀ i : Fin k, (q.1 (Fin.castLE hk i)).1 ∈ Geometry.cell Geometry.torus := fun i => by
        have h1 := (hD (Fin.castLE hk i)).1
        rw [hT] at h1
        exact h1
      calc ∏ i : Fin k, omegaW ((q.1 (Fin.castLE hk i)).1)
          ≤ ∏ i : Fin k, Real.exp 2 := by
            refine Finset.prod_le_prod₀ (fun i _ => omegaW_nonneg _) (fun i _ => ?_)
            exact omegaW_le_exp_two (norm_sq_le_three_of_cell (hcell i))
        _ = (Real.exp 2) ^ k := by simp
  have hexp1 : Real.exp (l0 * (Hk I N (fun i : Fin k => thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)))) ≤
      (∏ i : Fin k, Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2))) * Real.exp (l0 * (Cp * k)) := by
    have hHk : l0 * Hk I N (fun i : Fin k => thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)) =
        l0 * ∑ i : Fin k, ‖(thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)).2‖ ^ 2 +
          l0 * ((2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
            (if i < j then I.g ((thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)).1 -
              (thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk j)).1) else 0)) := by
      unfold Hk; ring
    have hsum_bound : l0 * ∑ i : Fin k, ‖(thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)).2‖ ^ 2 ≤
        ∑ i : Fin k, l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hvel i) hl0
    have hpairle : l0 * ((2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
            (if i < j then I.g ((thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)).1 -
              (thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk j)).1) else 0)) ≤ l0 * (Cp * k) :=
      mul_le_mul_of_nonneg_left hpairb hl0
    rw [hHk, Real.exp_add, ← Real.exp_sum]
    exact mul_le_mul (Real.exp_le_exp.2 hsum_bound) (Real.exp_le_exp.2 hpairle)
      (Real.exp_pos _).le (Real.exp_pos _).le
  unfold wk
  rw [hlam]
  calc omegaFac I.geom hk0 (fun i : Fin k => thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)) *
        Real.exp (l0 * Hk I N (fun i : Fin k => thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)))
      ≤ (Real.exp 2) ^ k * ((∏ i : Fin k, Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2))) *
          Real.exp (l0 * (Cp * k))) :=
        mul_le_mul homega hexp1 (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le k)
    _ = (∏ i : Fin k, Real.exp 2 * Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2))) *
          Real.exp (l0 * (Cp * k)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- The unit-ball law `unifBall` is concentrated on the open unit ball. -/
theorem ae_unifBall_mem_ball : ∀ᵐ y ∂(unifBall : Measure Pos), y ∈ Metric.ball (0 : Pos) 1 := by
  unfold unifBall
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _

/-- The initial measure is concentrated on the domain (`f = 0` off it). -/
theorem ae_initial_domain (G : Geometry) (fIn : Phase → ℝ) (hfm : Measurable fIn)
    (hdom : ∀ z ∉ G.domain, fIn z = 0) : ∀ᵐ z ∂(initialMeasure fIn), z ∈ G.domain := by
  unfold initialMeasure
  have hm : Measurable (fun z => ENNReal.ofReal (fIn z)) := ENNReal.measurable_ofReal.comp hfm
  rw [ae_withDensity_iff hm]
  refine ae_of_all _ fun z => ?_
  intro hz
  by_contra hnot
  exact hz (by rw [hdom z hnot, ENNReal.ofReal_zero])

/-- Product of the domain-concentration over `N` independent copies. -/
theorem ae_pi_domain (G : Geometry) (N : ℕ) (μ1 : Measure Phase) [IsProbabilityMeasure μ1]
    (h : ∀ᵐ z ∂μ1, z ∈ G.domain) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin N => μ1), ∀ i, z i ∈ G.domain :=
  ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => μ1) i).ae h

/-- The joint almost-everywhere support statement for the product `μ_N ⊗ (unif ⊗ unif)`. -/
theorem ae_prod_good (G : Geometry) (N : ℕ) (μ1 : Measure Phase) [IsProbabilityMeasure μ1]
    (h : ∀ᵐ z ∂μ1, z ∈ G.domain) :
    ∀ᵐ q ∂((Measure.pi fun _ : Fin N => μ1).prod (unifBall.prod unifBall)),
      (∀ i, q.1 i ∈ G.domain) ∧ q.2.1 ∈ Metric.ball (0 : Pos) 1 ∧ q.2.2 ∈ Metric.ball (0 : Pos) 1 := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  have hP : ∀ᵐ z ∂(Measure.pi fun _ : Fin N => μ1), ∀ i, z i ∈ G.domain := ae_pi_domain G N μ1 h
  have hU1 : ∀ᵐ r ∂(unifBall.prod unifBall), r.1 ∈ Metric.ball (0 : Pos) 1 :=
    (Measure.quasiMeasurePreserving_fst).ae ae_unifBall_mem_ball
  have hU2 : ∀ᵐ r ∂(unifBall.prod unifBall), r.2 ∈ Metric.ball (0 : Pos) 1 :=
    (Measure.quasiMeasurePreserving_snd).ae ae_unifBall_mem_ball
  have hA : ∀ᵐ q ∂((Measure.pi fun _ : Fin N => μ1).prod (unifBall.prod unifBall)),
      ∀ i, q.1 i ∈ G.domain :=
    (Measure.quasiMeasurePreserving_fst).ae hP
  have hB : ∀ᵐ q ∂((Measure.pi fun _ : Fin N => μ1).prod (unifBall.prod unifBall)),
      q.2.1 ∈ Metric.ball (0 : Pos) 1 ∧ q.2.2 ∈ Metric.ball (0 : Pos) 1 :=
    (Measure.quasiMeasurePreserving_snd).ae (hU1.and hU2)
  exact (hA.and hB).mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩

/-- The initial measure is a probability measure when its density integrates to one. -/
theorem initialMeasure_isProb (fIn : Phase → ℝ)
    (h : ∫⁻ z, ENNReal.ofReal (fIn z) ∂(volume : Measure Phase) = 1) :
    IsProbabilityMeasure (initialMeasure fIn) :=
  ⟨by
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact h⟩

/-- The initial measure is dominated by `Λ dz` when its density is bounded by `Λ`. -/
theorem initialMeasure_le_smul (fIn : Phase → ℝ) (hfm : Measurable fIn) (Λ : ℝ)
    (hfΛ : ∀ z, fIn z ≤ Λ) :
    initialMeasure fIn ≤ ENNReal.ofReal Λ • (volume : Measure Phase) := by
  refine le_smul_of_lintegral_le _ _ _ fun φ hφ => ?_
  unfold initialMeasure
  have hm : Measurable (fun z => ENNReal.ofReal (fIn z)) := ENNReal.measurable_ofReal.comp hfm
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hφ]
  calc ∫⁻ z, (fun z => ENNReal.ofReal (fIn z)) z * φ z ∂(volume : Measure Phase)
      ≤ ∫⁻ z, ENNReal.ofReal Λ * φ z ∂(volume : Measure Phase) :=
        lintegral_mono fun z => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hfΛ z)) zero_le
    _ = ENNReal.ofReal Λ * ∫⁻ z, φ z ∂(volume : Measure Phase) :=
        lintegral_const_mul _ hφ

/-- Product of one-particle integrals over `Measure.pi`. -/
theorem lintegral_pi_prod_const (μ : Measure Phase) [SigmaFinite μ] (h : Phase → ℝ≥0∞) (hh : Measurable h)
    (n : ℕ) :
    ∫⁻ z, ∏ i : Fin n, h (z i) ∂(Measure.pi fun _ : Fin n => μ) = (∫⁻ x, h x ∂μ) ^ n := by
  induction n with
  | zero => simp [Measure.pi_of_empty]
  | succ n ih =>
    have hG : Measurable (fun z : Fin (n + 1) → Phase => ∏ i : Fin (n + 1), h (z i)) :=
      Finset.measurable_prod _ fun i _ => hh.comp (measurable_pi_apply i)
    rw [lintegral_pi_cons_phase μ _ hG]
    have hinner : ∀ x0 : Phase, ∫⁻ w, ∏ i : Fin (n + 1), h ((Fin.cons x0 w : Fin (n + 1) → Phase) i)
        ∂(Measure.pi fun _ : Fin n => μ) = h x0 * (∫⁻ x, h x ∂μ) ^ n := by
      intro x0
      have hsplit : ∀ w : Fin n → Phase,
          ∏ i : Fin (n + 1), h ((Fin.cons x0 w : Fin (n + 1) → Phase) i) = h x0 * ∏ i : Fin n, h (w i) := by
        intro w
        rw [Fin.prod_univ_succ]
        simp
      simp_rw [hsplit]
      have hm2 : Measurable (fun w : Fin n → Phase => ∏ i : Fin n, h (w i)) :=
        Finset.measurable_prod _ fun i _ => hh.comp (measurable_pi_apply i)
      rw [lintegral_const_mul _ hm2, ih]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hh, pow_succ]
    ring

/-- The one-particle integral of `e² e^{l_0(2|v|²+2)}` against `initialMeasure fIn`. -/
theorem lintegral_h_le (fIn : Phase → ℝ) (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z) (α Mα l0 : ℝ)
    (hMα : ∫⁻ z, ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * fIn z) ∂(volume : Measure Phase) ≤
      ENNReal.ofReal Mα)
    (hl0 : 0 ≤ l0) (h4 : 4 * l0 ≤ α) :
    ∫⁻ w, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖w.2‖ ^ 2 + 2))) ∂(initialMeasure fIn) ≤
      ENNReal.ofReal (Real.exp 2 * Real.exp (α / 2) * max Mα 1) := by
  unfold initialMeasure
  have hmeas : Measurable (fun w : Phase =>
      ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖w.2‖ ^ 2 + 2)))) := by
    fun_prop
  have hm : Measurable (fun z => ENNReal.ofReal (fIn z)) := ENNReal.measurable_ofReal.comp hfm
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hmeas]
  have hK0 : 0 ≤ Real.exp 2 * Real.exp (α / 2) := by positivity
  have hstep : ∫⁻ w : Phase, ENNReal.ofReal (fIn w) *
      ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖w.2‖ ^ 2 + 2))) ∂(volume : Measure Phase)
      ≤ ∫⁻ w, ENNReal.ofReal (Real.exp 2 * Real.exp (α / 2)) *
          ENNReal.ofReal (Real.exp (α * ‖w.2‖ ^ 2) * fIn w) ∂(volume : Measure Phase) := by
    apply lintegral_mono
    intro w
    dsimp only
    rw [← ENNReal.ofReal_mul (hnn w), ← ENNReal.ofReal_mul hK0]
    apply ENNReal.ofReal_le_ofReal
    have hs : 0 ≤ ‖w.2‖ ^ 2 := by positivity
    have hexp : Real.exp (l0 * (2 * ‖w.2‖ ^ 2 + 2)) ≤
        Real.exp (α / 2) * Real.exp (α * ‖w.2‖ ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α - 2 * l0) hs]
    calc fIn w * (Real.exp 2 * Real.exp (l0 * (2 * ‖w.2‖ ^ 2 + 2)))
        ≤ fIn w * (Real.exp 2 * (Real.exp (α / 2) * Real.exp (α * ‖w.2‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le) (hnn w)
      _ = Real.exp 2 * Real.exp (α / 2) * (Real.exp (α * ‖w.2‖ ^ 2) * fIn w) := by ring
  refine hstep.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmax : ENNReal.ofReal Mα ≤ ENNReal.ofReal (max Mα 1) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  calc ENNReal.ofReal (Real.exp 2 * Real.exp (α / 2)) * ∫⁻ w, ENNReal.ofReal (Real.exp (α * ‖w.2‖ ^ 2) * fIn w)
        ∂(volume : Measure Phase)
      ≤ ENNReal.ofReal (Real.exp 2 * Real.exp (α / 2)) * ENNReal.ofReal (max Mα 1) :=
        mul_le_mul_of_nonneg_left (hMα.trans hmax) zero_le
    _ = ENNReal.ofReal (Real.exp 2 * Real.exp (α / 2) * max Mα 1) := by
        rw [ENNReal.ofReal_mul hK0]

/-- **Exponential weight at time zero** (blueprint I1, step 6). The constant
`C = e² (e^{α/2} max(M_α, 1)) e^{α C_p/4}` is independent of `l_0`, `ρ_0`, `N` and `k`. -/
theorem initMarg_weight (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) (A0 : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn → ∀ (l0 κ : ℝ), 0 < l0 → 4 * l0 < α →
      2 * I.c * l0 ≤ 1 →
      ∀ (ρ0 : ℝ) (N : ℕ) [NeZero N] {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N),
        ∫⁻ z, ENNReal.ofReal (wk I N hk0 l0 κ 0 z)
            ∂(initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0)
          ≤ ENNReal.ofReal (C ^ k) := by
  obtain ⟨Cp, hCp0, hCp⟩ := pair_g_sum I A0
  set A : ℝ := Real.exp 2 * Real.exp (α / 2) * max Mα 1 with hA
  set X : ℝ := Real.exp (α * Cp / 4) with hX
  set C : ℝ := A * X with hC
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ Real.exp (α / 2) := Real.one_le_exp (by linarith)
    have h3 : 1 ≤ max Mα 1 := le_max_right _ _
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hX1 : 1 ≤ X := Real.one_le_exp (by have := mul_nonneg hα.le hCp0; linarith)
  have hA0 : 0 ≤ A := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hC1 : 1 ≤ C := by rw [hC]; nlinarith
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC1, ?_⟩
  intro fIn hf l0 κ hl0 h4 _ ρ0 N _ k hk0 hk
  have hl0' : 0 ≤ l0 := hl0.le
  have h4' : 4 * l0 ≤ α := h4.le
  obtain ⟨hfm, hnn, hfΛ, hdom, hnorm, hMα⟩ := hf
  haveI hprob : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb fIn hnorm
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  have hae := ae_initial_domain I.geom fIn hfm hdom
  -- measurability of the building blocks
  have hΦm : Measurable (fun q : Config N × (Pos × Pos) =>
      (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) :=
    (measurable_thetaInit I N).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  have hPm : Measurable (fun u : UH N => fun (i : Fin k) => u.1 (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (Fin.castLE hk i)).comp measurable_fst
  have hFm : Measurable (fun y : Fin k → Phase => ENNReal.ofReal (wk I N hk0 l0 κ 0 y)) :=
    ENNReal.measurable_ofReal.comp (measurable_wk I N hk0 l0 κ 0)
  have hSm : MeasurableSet {u : UH N | ¬ Disc I.geom N A0 u.1} :=
    ((disc_isClosed I.geom N A0).measurableSet.compl).preimage measurable_fst
  have hT : MeasurableSet ((fun q : Config N × (Pos × Pos) =>
      (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) ⁻¹' {u : UH N | ¬ Disc I.geom N A0 u.1}) :=
    hSm.preimage hΦm
  have hinit : initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0 =
      ((nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0).restrict
        {u : UH N | ¬ Disc I.geom N A0 u.1}).map (fun u : UH N => fun (i : Fin k) => u.1 (Fin.castLE hk i)) :=
    rfl
  have hnuH : nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0 =
      (((Measure.pi fun _ : Fin N => initialMeasure fIn).restrict {z | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod
        (unifBall.prod unifBall)).map
        (fun q : Config N × (Pos × Pos) => (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) :=
    rfl
  have hFP : Measurable (fun u : UH N =>
      ENNReal.ofReal (wk I N hk0 l0 κ 0 (fun i : Fin k => u.1 (Fin.castLE hk i)))) := hFm.comp hPm
  rw [hinit, lintegral_map hFm hPm, hnuH, Measure.restrict_map hΦm hSm,
    lintegral_map hFP hΦm, ← lintegral_indicator hT]
  -- the block bounds
  have hfunm : Measurable (fun x : Phase => Real.exp 2 * Real.exp (l0 * (2 * ‖x.2‖ ^ 2 + 2))) := by
    fun_prop
  have hofm : Measurable (fun x : Phase =>
      ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖x.2‖ ^ 2 + 2)))) :=
    ENNReal.measurable_ofReal.comp hfunm
  have hint1 : ∫⁻ x, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖x.2‖ ^ 2 + 2)))
      ∂(initialMeasure fIn) ≤ ENNReal.ofReal A :=
    lintegral_h_le fIn hfm hnn α Mα l0 hMα hl0' h4'
  have hF3m : Measurable (fun z : Config N => ∏ i : Fin k,
      ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(z (Fin.castLE hk i)).2‖ ^ 2 + 2)))) :=
    Finset.measurable_prod _ fun i _ => hofm.comp (measurable_pi_apply (Fin.castLE hk i))
  have hfac : ∫⁻ z, (∏ i : Fin k, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(z (Fin.castLE hk i)).2‖ ^ 2 + 2))))
      ∂(Measure.pi fun _ : Fin N => initialMeasure fIn) =
      (∫⁻ x, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖x.2‖ ^ 2 + 2)))
        ∂(initialMeasure fIn)) ^ k := by
    have hP0 : Measurable (fun z : Config N => fun (i : Fin k) => z (Fin.castLE hk i)) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have hFk : Measurable (fun w : Fin k → Phase => ∏ i : Fin k,
        ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(w i).2‖ ^ 2 + 2)))) :=
      Finset.measurable_prod _ fun i _ => hofm.comp (measurable_pi_apply i)
    calc ∫⁻ z, (∏ i : Fin k, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(z (Fin.castLE hk i)).2‖ ^ 2 + 2))))
          ∂(Measure.pi fun _ : Fin N => initialMeasure fIn)
        = ∫⁻ w, ∏ i : Fin k, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(w i).2‖ ^ 2 + 2)))
            ∂((Measure.pi fun _ : Fin N => initialMeasure fIn).map
              (fun z : Config N => fun (i : Fin k) => z (Fin.castLE hk i))) :=
          (lintegral_map hFk hP0).symm
      _ = ∫⁻ w, ∏ i : Fin k, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(w i).2‖ ^ 2 + 2)))
            ∂(Measure.pi fun _ : Fin k => initialMeasure fIn) := by
          rw [pi_map_castLE (initialMeasure fIn) hk]
      _ = _ := lintegral_pi_prod_const (initialMeasure fIn)
            (fun x => ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖x.2‖ ^ 2 + 2)))) hofm k
  have hE : Real.exp (l0 * (Cp * k)) ≤ X ^ k := by
    rw [hX, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg (mul_nonneg hk0' hCp0) (by linarith : (0 : ℝ) ≤ α / 4 - l0)]
  -- pointwise bound on the indicator
  have hgood := ae_prod_good I.geom N (initialMeasure fIn) hae
  refine le_trans (lintegral_mono' (Measure.prod_mono Measure.restrict_le_self le_rfl) le_rfl) ?_
  refine le_trans (lintegral_mono_ae (g := fun q : Config N × (Pos × Pos) =>
      (∏ i : Fin k, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2)))) *
        ENNReal.ofReal (Real.exp (l0 * (Cp * k)))) ?_) ?_
  · filter_upwards [hgood] with q hq
    obtain ⟨hqD, hqY, hqB⟩ := hq
    by_cases hqT : q ∈ (fun q : Config N × (Pos × Pos) =>
        (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) ⁻¹' {u : UH N | ¬ Disc I.geom N A0 u.1}
    · rw [Set.indicator_of_mem hqT]
      have hS' : ¬ Disc I.geom N A0 (thetaInit I N q.1 q.2.1 q.2.2) := hqT
      have hw := wk_transformed_le I A0 N hk0 hk κ l0 hl0' Cp (fun z hz => hCp N z hz hk) q hqY hqB
        hqD hS'
      have hprod : ∏ i : Fin k, Real.exp 2 * Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2)) =
          ∏ i : Fin k, Real.exp 2 * Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2)) := rfl
      calc ENNReal.ofReal (wk I N hk0 l0 κ 0 (fun i : Fin k => thetaInit I N q.1 q.2.1 q.2.2 (Fin.castLE hk i)))
          ≤ ENNReal.ofReal ((∏ i : Fin k, Real.exp 2 * Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2))) *
              Real.exp (l0 * (Cp * k))) := ENNReal.ofReal_le_ofReal hw
        _ = (∏ i : Fin k, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(q.1 (Fin.castLE hk i)).2‖ ^ 2 + 2)))) *
              ENNReal.ofReal (Real.exp (l0 * (Cp * k))) := by
          rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le),
            ENNReal.ofReal_prod_of_nonneg fun i _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le]
    · rw [Set.indicator_of_notMem hqT]
      exact zero_le
  · rw [lintegral_prod_mul (f := fun z : Config N => ∏ i : Fin k,
        ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖(z (Fin.castLE hk i)).2‖ ^ 2 + 2))))
        (g := fun _ => ENNReal.ofReal (Real.exp (l0 * (Cp * k))))
        hF3m.aemeasurable measurable_const.aemeasurable]
    rw [lintegral_const, measure_univ, mul_one, hfac]
    have hint1' : (∫⁻ x, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖x.2‖ ^ 2 + 2)))
        ∂(initialMeasure fIn)) ^ k ≤ (ENNReal.ofReal A) ^ k :=
      pow_le_pow_left₀ zero_le hint1 k
    calc (∫⁻ x, ENNReal.ofReal (Real.exp 2 * Real.exp (l0 * (2 * ‖x.2‖ ^ 2 + 2))) ∂(initialMeasure fIn)) ^ k *
          ENNReal.ofReal (Real.exp (l0 * (Cp * k)))
        ≤ (ENNReal.ofReal A) ^ k * ENNReal.ofReal (Real.exp (l0 * (Cp * k))) :=
          mul_le_mul_of_nonneg_right hint1' zero_le
      _ ≤ (ENNReal.ofReal A) ^ k * (ENNReal.ofReal X) ^ k :=
          mul_le_mul_of_nonneg_left (by rw [← ENNReal.ofReal_pow hX0]; exact ENNReal.ofReal_le_ofReal hE) zero_le
      _ = ENNReal.ofReal (C ^ k) := by
          rw [← mul_pow, ← ENNReal.ofReal_mul hA0, ← hC, ← ENNReal.ofReal_pow hC0]

/-- **Initial estimate** (blueprint I1, `initial_Y_bound`): the interpolation `Y_k ≤ S^{255k}∫w dμ`,
the marginal bound `initMarg ≤ S^k dz` from `theta_law_le` and the weight bound of `initMarg_weight`. -/
theorem initial_Y_bound (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) (A0 : ℝ) : ∃ Cin : ℝ, 1 ≤ Cin ∧
    ∀ (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn → ∀ (l0 κ : ℝ), 0 < l0 → 4 * l0 < α →
      2 * I.c * l0 ≤ 1 →
      ∀ (ρ0 : ℝ) (N : ℕ) [NeZero N] {k : ℕ} (hk0 : 0 < k) (hk : k ≤ N),
        Ynorm I N hk0 l0 κ 0 (initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0)
          ≤ ENNReal.ofReal (Cin ^ k) := by
  obtain ⟨C, hC1, hW⟩ := initMarg_weight I α Mα Λ hα A0
  obtain ⟨S, hS1, hlaw⟩ := theta_law_le I (max Λ 0) (le_max_right _ _)
  refine ⟨S ^ 255 * C, ?_, fun fIn hf l0 κ hl0 h4 h2c ρ0 N _ k hk0 hk => ?_⟩
  · have h1 : 1 ≤ S ^ 255 := one_le_pow₀ hS1
    nlinarith
  · have hW' := hW fIn hf l0 κ hl0 h4 h2c ρ0 N hk0 hk
    obtain ⟨hfm, hnn, hfΛ, hdom, hnorm, hMα⟩ := hf
    haveI : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb fIn hnorm
    haveI : NeZero k := ⟨hk0.ne'⟩
    have hμ : initialMeasure fIn ≤ ENNReal.ofReal (max Λ 0) • (volume : Measure Phase) :=
      initialMeasure_le_smul fIn hfm (max Λ 0) (fun z => (hfΛ z).trans (le_max_left _ _))
    have hmarg : initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0 ≤
        ENNReal.ofReal (S ^ k) • (volume : Measure (Fin k → Phase)) :=
      (initMarg_le I N A0 hk (initialMeasure fIn) ρ0).trans (hlaw k (initialMeasure fIn) hμ)
    have hY := Ynorm_le_of_le_smul I N hk0 l0 κ 0 ENNReal.ofReal_ne_top hmarg
    have hSk : 0 ≤ S ^ k := pow_nonneg (by linarith) k
    calc Ynorm I N hk0 l0 κ 0 (initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0)
        ≤ (ENNReal.ofReal (S ^ k)) ^ 255 *
            ∫⁻ z, ENNReal.ofReal (wk I N hk0 l0 κ 0 z)
              ∂(initMarg I N A0 hk (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) := hY
      _ ≤ (ENNReal.ofReal (S ^ k)) ^ 255 * ENNReal.ofReal (C ^ k) :=
          mul_le_mul_of_nonneg_left hW' zero_le
      _ = ENNReal.ofReal ((S ^ 255 * C) ^ k) := by
          rw [← ENNReal.ofReal_pow hSk, ← ENNReal.ofReal_mul (pow_nonneg hSk 255)]
          congr 1
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 255]

end VPFPChaos.Hierarchy
