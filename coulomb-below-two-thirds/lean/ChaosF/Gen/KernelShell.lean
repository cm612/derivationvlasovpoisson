module

public import ChaosF.Gen.KernelTime
public import ChaosF.Gen.KernelVel
public import RepulsiveChaos.Likelihood.ShellProof

/-! # Part F, general velocity field: shell estimates of the centred kernel

General-`s` version of `RepulsiveChaos/Likelihood/ShellProof.lean`.  The constants carry `Cs` (bound of `s`) and `C`
(bound of the density) separately; at `Cs = C` they are the old ones (`gen_shellK2_self`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

variable {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}

noncomputable def gen_shellD (Cs C c Cball CK r : ℝ) : ℝ :=
  2 * Cs * (1 + Cball) * (CK / r ^ 2) *
    (C * (Cball * r) ^ 3 * volume.real (Metric.ball (0:Pos) 1) * ∫ y : Pos, Real.exp (-c * ‖y‖))

noncomputable def gen_shellK2 (Cs C c Cball CK : ℝ) : ℝ :=
  2 * Cs * C * (1 + Cball) * CK * Cball ^ 3 * volume.real (Metric.ball (0:Pos) 1) *
    ∫ y : Pos, Real.exp (-c * ‖y‖)

theorem gen_shellD_self (C c Cball CK r : ℝ) : gen_shellD C C c Cball CK r = shellD C c Cball CK r := rfl

theorem gen_shellK2_self (C c Cball CK : ℝ) : gen_shellK2 C C c Cball CK = shellK2 C c Cball CK := by
  unfold gen_shellK2 shellK2
  ring

theorem gen_shellK2_nonneg {Cs C c Cball CK : ℝ} (hCs : 0 ≤ Cs) (hC : 0 ≤ C) (hb : 0 ≤ Cball) (hCK : 0 ≤ CK) :
    0 ≤ gen_shellK2 Cs C c Cball CK := by
  have h1 : 0 ≤ 1 + Cball := by linarith
  unfold gen_shellK2
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) hCs) hC) h1) hCK) (pow_nonneg hb 3)) measureReal_nonneg)
    (integral_nonneg fun y => (Real.exp_pos _).le)

theorem gen_shellD_eq {Cs C c Cball CK r : ℝ} (hr : 0 < r) :
    gen_shellD Cs C c Cball CK r = gen_shellK2 Cs C c Cball CK * r := by
  unfold gen_shellD gen_shellK2
  field_simp

/-- Replaces `shell_pair_bound`. -/
theorem gen_shell_pair_bound (hs : VelData T pad Cs s) {Cball CK r : ℝ} (hb : 0 ≤ Cball) (hr : 0 < r)
    (hCK : 0 ≤ CK) {K : Pos → Pos} (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (a b : Phase) :
    ‖pairS s K t a b‖ ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) *
      (if ‖a.1 - b.1‖ ≤ Cball * r then min 1 (r + ‖a.2 - b.2‖) else 0) := by
  have hC : 0 ≤ Cs := hs.C_nonneg ht
  have hKC : 0 ≤ CK / r ^ 2 := div_nonneg hCK (sq_nonneg r)
  unfold pairS
  by_cases hx : ‖a.1 - b.1‖ ≤ Cball * r
  · rw [if_pos hx, Real.norm_eq_abs]
    have hK := hKb (a.1 - b.1)
    have hS1 := hs.norm_le ht a
    have hS2 := hs.norm_le ht b
    have hL := hs.lip ht a b
    have hab := shell_phase_norm_sub_le a b
    have hV : 0 ≤ ‖a.2 - b.2‖ := norm_nonneg _
    have hΔ1 : ‖s t a - s t b‖ ≤ 2 * Cs := by
      have := norm_sub_le (s t a) (s t b); linarith
    have hΔ2 : ‖s t a - s t b‖ ≤ Cs * (Cball * r + ‖a.2 - b.2‖) := by
      have h1 : ‖a - b‖ ≤ Cball * r + ‖a.2 - b.2‖ := by linarith
      exact hL.trans (mul_le_mul_of_nonneg_left h1 hC)
    have hmin : Cs * min 2 (Cball * r + ‖a.2 - b.2‖) = min (Cs * 2) (Cs * (Cball * r + ‖a.2 - b.2‖)) :=
      mul_min_of_nonneg _ _ hC
    have hΔ : ‖s t a - s t b‖ ≤ Cs * min 2 (Cball * r + ‖a.2 - b.2‖) := by
      rw [hmin]; exact le_min (by linarith) hΔ2
    have hm0 : 0 ≤ min 2 (Cball * r + ‖a.2 - b.2‖) :=
      le_min (by norm_num) (add_nonneg (mul_nonneg hb hr.le) hV)
    have hmn := shell_min_aux (r := r) (V := ‖a.2 - b.2‖) hb hr.le hV
    calc |inner ℝ (s t a - s t b) (K (a.1 - b.1))|
        ≤ ‖s t a - s t b‖ * ‖K (a.1 - b.1)‖ := abs_real_inner_le_norm _ _
      _ ≤ (Cs * min 2 (Cball * r + ‖a.2 - b.2‖)) * (CK / r ^ 2) :=
          mul_le_mul hΔ hK (norm_nonneg _) (mul_nonneg hC hm0)
      _ ≤ (Cs * (2 * (1 + Cball) * min 1 (r + ‖a.2 - b.2‖))) * (CK / r ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn hC) hKC
      _ = 2 * Cs * (1 + Cball) * (CK / r ^ 2) * min 1 (r + ‖a.2 - b.2‖) := by ring
  · rw [if_neg hx]
    have hz : K (a.1 - b.1) = 0 := hKs _ (lt_of_not_ge hx)
    simp [hz]

/-- Replaces `shell_density_ball_bound`. -/
theorem gen_dens_ball_bound (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (x : Pos) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ w : Phase, f t w * shellInd x ρ w.1 ≤
      C * (ρ ^ 3 * volume.real (Metric.ball (0:Pos) 1) * ∫ y : Pos, Real.exp (-c * ‖y‖)) := by
  have hC : 0 ≤ C := hf.C_pos.le
  have hE : Integrable (fun y : Pos => Real.exp (-c * ‖y‖)) volume := by
    have h := CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos
    simpa only [neg_mul] using h
  have hpt : ∀ w : Phase, f t w * shellInd x ρ w.1 ≤ C * (shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) := by
    intro w
    have hi := shellInd_nonneg x ρ w.1
    have he : f t w ≤ C * Real.exp (-c * ‖w.2‖) := by
      rw [neg_mul]; exact gen_dens_le_slice hf ht w.1 w.2
    exact (mul_le_mul_of_nonneg_right he hi).trans_eq (by ring)
  have hprod : Integrable (fun w : Phase => shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) volume := by
    rw [Measure.volume_eq_prod]
    exact (shellInd_integrable x ρ).mul_prod hE
  have hmain : ∫ w : Phase, f t w * shellInd x ρ w.1 ≤
      ∫ w : Phase, C * (shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => ?_) (hprod.const_mul C)
      (Filter.Eventually.of_forall hpt)
    exact mul_nonneg (hf.positive t ht w).le (shellInd_nonneg x ρ w.1)
  have hfac : ∫ w : Phase, C * (shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) =
      C * ((∫ y : Pos, shellInd x ρ y) * ∫ y : Pos, Real.exp (-c * ‖y‖)) := by
    rw [integral_const_mul, Measure.volume_eq_prod]
    congr 1
    exact integral_prod_mul (fun y : Pos => shellInd x ρ y) (fun y : Pos => Real.exp (-c * ‖y‖))
  have hind : ∫ y : Pos, shellInd x ρ y = ρ ^ 3 * volume.real (Metric.ball (0:Pos) 1) := by
    unfold shellInd
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one, shell_closedBall_real x hρ]
  rw [hfac, hind] at hmain
  exact hmain

/-- Replaces `shell_row_bound`. -/
theorem gen_shell_row_bound (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {Cball CK r : ℝ}
    (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK) {K : Pos → Pos} (hKm : Measurable K)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (a : Phase) :
    ∫ w, ‖pairS s K t a w‖ ∂(markLaw f t) ≤ gen_shellD Cs C c Cball CK r := by
  have hCs := hs.C_nonneg ht
  have := gen_markLaw_prob hf ht
  set A := 2 * Cs * (1 + Cball) * (CK / r ^ 2) with hA
  have hKp0 : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs) (by linarith))
    (div_nonneg hCK (sq_nonneg r))
  have hpt : ∀ w : Phase, ‖pairS s K t a w‖ ≤ A * shellInd a.1 (Cball * r) w.1 := by
    intro w
    refine (gen_shell_pair_bound hs hb hr hCK hKb hKs ht a w).trans ?_
    apply mul_le_mul_of_nonneg_left _ hKp0
    unfold shellInd
    by_cases hx : ‖a.1 - w.1‖ ≤ Cball * r
    · rw [if_pos hx]
      have hmem : w.1 ∈ Metric.closedBall a.1 (Cball * r) := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hx
      rw [indicator_of_mem hmem]
      exact min_le_left _ _
    · rw [if_neg hx]
      have hnmem : w.1 ∉ Metric.closedBall a.1 (Cball * r) := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hx
      rw [indicator_of_notMem hnmem]
  have hII : Integrable (fun w : Phase => A * shellInd a.1 (Cball * r) w.1) (markLaw f t) :=
    Integrable.of_bound ((measurable_const.mul
      ((shellInd_measurable _ _).comp measurable_fst)).aestronglyMeasurable) (A * 1)
      (Filter.Eventually.of_forall fun w => by
        rw [norm_mul, Real.norm_of_nonneg hKp0, Real.norm_of_nonneg (shellInd_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (shellInd_le_one _ _ _) hKp0)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => norm_nonneg _) hII
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, gen_markLaw_integral_eq hf ht (fun w => shellInd a.1 (Cball * r) w.1)]
  exact mul_le_mul_of_nonneg_left
    ((gen_dens_ball_bound hf ht a.1 (mul_nonneg hb hr.le)).trans_eq (by ring)) hKp0

/-- Replaces `shell_meanA_bound`. -/
theorem gen_shell_projS_bound (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {Cball CK r : ℝ}
    (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK) {K : Pos → Pos} (hKm : Measurable K)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (a : Phase) : ‖projS s f K t a‖ ≤ gen_shellD Cs C c Cball CK r :=
  (norm_integral_le_integral_norm _).trans (gen_shell_row_bound hf hs hb hr hCK hKm hKb hKs ht a)

/-- Replaces `shell_meanM_bound`. -/
theorem gen_shell_projMeanS_bound (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {Cball CK r : ℝ}
    (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK) {K : Pos → Pos} (hKm : Measurable K)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : ‖projMeanS s f K t‖ ≤ gen_shellD Cs C c Cball CK r := by
  have := gen_markLaw_prob hf ht
  have h := norm_integral_le_of_norm_le_const (μ := markLaw f t)
    (Filter.Eventually.of_forall fun z => gen_shell_projS_bound hf hs hb hr hCK hKm hKb hKs ht z)
  simpa [projMeanS] using h

/-- Replaces `shell_centred_bound`. -/
theorem gen_shell_centred_bound (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {Cball CK r : ℝ}
    (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK) {K : Pos → Pos} (hKm : Measurable K)
    (hKodd : ∀ x, K (-x) = -K x) (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (a b : Phase) :
    ‖centredS s f K t a b‖ ≤ ‖pairS s K t a b‖ + 3 * gen_shellD Cs C c Cball CK r := by
  rw [gen_centred_eq_pieces s f K hKodd]
  have h1 := gen_shell_projS_bound hf hs hb hr hCK hKm hKb hKs ht a
  have h2 := gen_shell_projS_bound hf hs hb hr hCK hKm hKb hKs ht b
  have h3 := gen_shell_projMeanS_bound hf hs hb hr hCK hKm hKb hKs ht
  have h := (norm_add_le _ (projMeanS s f K t)).trans (add_le_add
    ((norm_sub_le _ (projS s f K t b)).trans (add_le_add (norm_sub_le (pairS s K t a b) (projS s f K t a)) le_rfl))
    le_rfl)
  linarith

/-- Replaces `shell_centred_pt`. -/
theorem gen_shell_centred_pt (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {Cball CK r : ℝ}
    (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK) {K : Pos → Pos} (hKm : Measurable K)
    (hKodd : ∀ x, K (-x) = -K x) (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (x y : Phase) :
    ‖centredS s f K t x y‖ ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) *
        (if ‖x.1 - y.1‖ ≤ Cball * r then min 1 (r + ‖x.2 - y.2‖) else 0) +
      3 * gen_shellD Cs C c Cball CK r := by
  have h1 := gen_shell_centred_bound hf hs hb hr hCK hKm hKodd hKb hKs ht x y
  have h2 := gen_shell_pair_bound hs hb hr hCK hKb hKs ht x y
  linarith

/-- Replaces `score_difference_bound` (`Blocks/Score.lean`), uniformly in `s` with bound `Cs`. -/
theorem gen_vel_difference_bound (hs : VelData T pad Cs s) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z z' : Phase) :
    ‖s t z - s t z'‖ ≤ (2 * Cs + 1) * min 1 (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖) := by
  have hC := hs.C_nonneg ht
  have hsum : 0 ≤ ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ := by positivity
  have hnorm : ‖z - z'‖ ≤ ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  rcases le_total 1 (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖) with h1 | h1
  · rw [min_eq_left h1]
    exact (norm_sub_le _ _).trans (by linarith [hs.norm_le ht z, hs.norm_le ht z'])
  · rw [min_eq_right h1]
    exact ((hs.lip ht z z').trans (mul_le_mul_of_nonneg_left hnorm hC)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hsum)

end ChaosF
