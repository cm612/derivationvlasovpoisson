module

public import ChaosF.Final.Proofs.TrjFarG
public import ChaosF.Section4.Proofs.TrpMean
public import ChaosF.Section2.Proofs.ExtNorms
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `trf_abs` (prefix `trh_`): absolute pair sums of a cutoff kernel at one fixed time

`trf_abs`: for a kernel `κ ≤ 8 / max(c,‖x‖)²`, supported in `‖x‖ ≤ 2D`, the pair sum
`∑_i ∑_{j≠i} q κ(x_i - x_j)` is at most `C (N D + likelihoodScale² q / c²)` with confidence `a`.
Proof: `trp_mean` with the kernel `q κ(x - x')`; row, column and row-mean bounds from the
spatial marginal (`xt_marg`), the majorant `trhA`, and the numerics `trh_num`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- Majorant of the abs kernels: `8 (1{‖z‖ ≤ 2D} ‖z‖⁻² + 1{‖z‖ ≤ c} c⁻²)`. -/
noncomputable def trhA (D c : ℝ) (z : ChaosF.Pos) : ℝ :=
  8 * ((if ‖z‖ ≤ 2 * D then (‖z‖ ^ 2)⁻¹ else 0) + (if ‖z‖ ≤ c then (c ^ 2)⁻¹ else 0))

lemma trhA_nonneg (D c : ℝ) (z : ChaosF.Pos) : 0 ≤ trhA D c z := by
  unfold trhA
  apply mul_nonneg (by norm_num)
  apply add_nonneg <;> split_ifs <;> positivity

lemma trhA_integrable (D c : ℝ) : Integrable (trhA D c) := by
  unfold trhA
  exact ((RepulsiveChaos.integrable_inv_sq_ball (2 * D)).add
    (trf_integrable_ball_const c (c ^ 2)⁻¹)).const_mul 8

lemma trhA_integral_le {D c : ℝ} (hD : 0 < D) (hc : 0 < c) (hcD : c ≤ D) :
    ∫ z, trhA D c z ≤
      (8 * (6 * |RepulsiveChaos.ballVol| + |(volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal|)) * D := by
  have hV := (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal
  unfold trhA
  rw [integral_const_mul, integral_add (RepulsiveChaos.integrable_inv_sq_ball (2 * D))
    (trf_integrable_ball_const c (c ^ 2)⁻¹), RepulsiveChaos.integral_inv_sq_ball (by linarith),
    trf_integral_ball_const hc.le]
  have hcc : (c ^ 2)⁻¹ * (c ^ 3 * (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal) =
      c * (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal := by
    field_simp
  rw [hcc]
  have h1 : 3 * RepulsiveChaos.ballVol * (2 * D) ≤ 6 * |RepulsiveChaos.ballVol| * D := by
    nlinarith [le_abs_self RepulsiveChaos.ballVol]
  have h2 : c * (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal ≤
      |(volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal| * D := by
    nlinarith [le_abs_self (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal, abs_nonneg
      (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal]
  nlinarith

/-- The majorant dominates the kernels. -/
lemma trhA_dom {D c : ℝ} {κ : ChaosF.Pos → ℝ} (hκ : ∀ x, κ x ≤ 8 / max c ‖x‖ ^ 2)
    (hsupp : ∀ x, 2 * D < ‖x‖ → κ x = 0) (x : ChaosF.Pos) : κ x ≤ trhA D c x := by
  by_cases h2 : ‖x‖ ≤ 2 * D
  · unfold trhA
    rw [if_pos h2]
    by_cases h1 : ‖x‖ ≤ c
    · rw [if_pos h1]
      have hm : max c ‖x‖ = c := max_eq_left h1
      have h3 := hκ x
      rw [hm] at h3
      have h4 : (0 : ℝ) ≤ (‖x‖ ^ 2)⁻¹ := by positivity
      linarith [show 8 / c ^ 2 = 8 * (c ^ 2)⁻¹ by ring]
    · rw [if_neg h1, add_zero]
      have hm : max c ‖x‖ = ‖x‖ := max_eq_right (not_le.1 h1).le
      have h3 := hκ x
      rw [hm] at h3
      linarith [show 8 / ‖x‖ ^ 2 = 8 * (‖x‖ ^ 2)⁻¹ by ring]
  · rw [hsupp x (lt_of_not_ge h2)]
    exact trhA_nonneg D c x

/-- Row integrals of a nonnegative bounded kernel against the one-mark law. -/
lemma trh_row {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {g : ChaosF.Pos → ℝ} (hgm : Measurable g) (hg0 : ∀ v, 0 ≤ g v)
    {B : ℝ} (hgB : ∀ v, g v ≤ B) (hgi : Integrable g) (z : ChaosF.Pos) :
    ∫ w : ChaosF.Phase, g (z - w.1) ∂(RepulsiveChaos.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * ∫ v, g v := by
  have hR : DensData T pad Cf cf f := hf.toDensData
  rw [ChaosF.Tba.tba_xt_marg hf.toDensData ht z hgm (B := B) (fun v => by rw [Real.norm_of_nonneg (hg0 v)]; exact hgB v)]
  have he : ∫ x : ChaosF.Pos, g (z - x) = ∫ v, g v :=
    integral_sub_left_eq_self (μ := (volume : Measure ChaosF.Pos)) g z
  rw [← he, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (ChaosF.Tba.tba_spatial_nonneg hR ht x) (hg0 _)
  · exact (hgi.comp_sub_left z).const_mul _
  · exact Filter.Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (ChaosF.Tba.tba_spatial_le hR ht x) (hg0 _)

/-- The numerics of `trp_mean` for the kernel `q κ`: the error terms are `≤ C (N D + p² q / c²)`. -/
lemma trh_num {n q D M B c p Ct Cm : ℝ} (hn : 2 ≤ n) (hCt : 0 ≤ Ct) (hCm : 0 ≤ Cm) (hc : 0 < c)
    (hc1 : n ^ (-(739 / 1000 : ℝ)) ≤ c) (hp0 : 0 ≤ p) (hp : p ≤ n ^ (11 / 100 : ℝ))
    (hq : q = n⁻¹) (hD : D = n ^ (-(1 / 3 : ℝ))) (hM : M = q * D * Cm) (hB : B = q * (8 / c ^ 2)) :
    n ^ 2 * M + Ct * (n * Real.sqrt (n * p) * M + n * (Real.sqrt p * Real.sqrt (B * M) + p * M +
      p ^ (3 / 2 : ℝ) / Real.sqrt n * Real.sqrt (B * M) + p ^ 2 / n * B)) ≤
    (Cm + 2 * Ct * Cm + 2 * Ct * Real.sqrt (8 * Cm) + 8 * Ct) * (n * D + p ^ 2 * (q / c ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hinv : n * q = 1 := by rw [hq]; field_simp
  have hD0 : 0 ≤ D := by rw [hD]; exact Real.rpow_nonneg hn0.le _
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hK0 : 0 ≤ Real.sqrt (8 * Cm) := Real.sqrt_nonneg _
  have hY : 0 ≤ p ^ 2 * (q / c ^ 2) := by positivity
  have hX : 0 ≤ n * D := mul_nonneg hn0.le hD0
  have hp_n : p ≤ n := by
    refine hp.trans ?_
    calc n ^ (11 / 100 : ℝ) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one n
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hsn0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have s1 : Real.sqrt (n * p) ≤ n := by
    calc Real.sqrt (n * p) ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = n := Real.sqrt_sq hn0.le
  have hsp : Real.sqrt p ≤ n ^ (11 / 200 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc p ^ (1 / 2 : ℝ) ≤ (n ^ (11 / 100 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hp0 hp (by norm_num)
      _ = n ^ (11 / 200 : ℝ) := by rw [← Real.rpow_mul hn0.le]; norm_num
  have hsD : Real.sqrt D = n ^ (-(1 / 6 : ℝ)) := by
    rw [hD, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; norm_num
  have hsn_pow : Real.sqrt n = n ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
  have hnDc : n ^ (1 + -(1 / 3 : ℝ) + -(739 / 1000 : ℝ)) ≤ n * D * c := by
    have e : n ^ (1 + -(1 / 3 : ℝ) + -(739 / 1000 : ℝ)) = n * D * n ^ (-(739 / 1000 : ℝ)) := by
      rw [hD, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_left hc1 hX
  have key1 : Real.sqrt p * Real.sqrt D ≤ n * D * c := by
    calc Real.sqrt p * Real.sqrt D ≤ n ^ (11 / 200 : ℝ) * n ^ (-(1 / 6 : ℝ)) :=
          mul_le_mul hsp hsD.le (Real.sqrt_nonneg _) (Real.rpow_nonneg hn0.le _)
      _ = n ^ (11 / 200 + -(1 / 6) : ℝ) := (Real.rpow_add hn0 _ _).symm
      _ ≤ n ^ (1 + -(1 / 3 : ℝ) + -(739 / 1000 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ ≤ n * D * c := hnDc
  have key2 : p ^ (3 / 2 : ℝ) * Real.sqrt D ≤ n * D * c * Real.sqrt n := by
    have e : n ^ (1 + -(1 / 3 : ℝ) + -(739 / 1000 : ℝ) + 1 / 2) = n * D * n ^ (-(739 / 1000 : ℝ)) * Real.sqrt n := by
      rw [hD, hsn_pow, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one]
    calc p ^ (3 / 2 : ℝ) * Real.sqrt D ≤ (n ^ (11 / 100 : ℝ)) ^ (3 / 2 : ℝ) * n ^ (-(1 / 6 : ℝ)) :=
          mul_le_mul (Real.rpow_le_rpow hp0 hp (by norm_num)) hsD.le (Real.sqrt_nonneg _)
            (Real.rpow_nonneg (Real.rpow_nonneg hn0.le _) _)
      _ = n ^ (33 / 200 + -(1 / 6) : ℝ) := by rw [← Real.rpow_mul hn0.le, Real.rpow_add hn0]; norm_num
      _ ≤ n ^ (1 + -(1 / 3 : ℝ) + -(739 / 1000 : ℝ) + 1 / 2) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n * D * n ^ (-(739 / 1000 : ℝ)) * Real.sqrt n := e
      _ ≤ n * D * c * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 hX) (Real.sqrt_nonneg _)
  have hBM : B * M = (q * Real.sqrt (8 * Cm) * Real.sqrt D / c) ^ 2 := by
    rw [hB, hM, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 8 * Cm),
      Real.sq_sqrt hD0]
    ring
  have hsBM : Real.sqrt (B * M) = q * Real.sqrt (8 * Cm) * Real.sqrt D / c := by
    rw [hBM, Real.sqrt_sq (div_nonneg (mul_nonneg (mul_nonneg hq0 hK0) (Real.sqrt_nonneg _)) hc.le)]
  rw [hsBM]
  set W : ℝ := q * Real.sqrt (8 * Cm) * Real.sqrt D / c with hW
  have hDC : 0 ≤ D * Cm := mul_nonneg hD0 hCm
  have f1 : n ^ 2 * M = n * D * Cm := by
    rw [hM]; linear_combination (n * D * Cm) * hinv
  have f2 : n * Real.sqrt (n * p) * M ≤ n * D * Cm := by
    have e : n * Real.sqrt (n * p) * M = Real.sqrt (n * p) * (D * Cm) := by
      rw [hM]; linear_combination (Real.sqrt (n * p) * (D * Cm)) * hinv
    rw [e]
    have := mul_le_mul_of_nonneg_right s1 hDC
    linarith
  have f3 : n * (Real.sqrt p * W) ≤ Real.sqrt (8 * Cm) * (n * D) := by
    have e : n * (Real.sqrt p * W) = Real.sqrt (8 * Cm) * (Real.sqrt p * Real.sqrt D / c) * (n * q) := by
      rw [hW]; ring
    have h2 : Real.sqrt p * Real.sqrt D / c ≤ n * D := (div_le_iff₀ hc).2 key1
    rw [e, hinv]
    have := mul_le_mul_of_nonneg_left h2 hK0
    linarith
  have f4 : n * (p * M) ≤ n * D * Cm := by
    have e : n * (p * M) = p * (D * Cm) := by rw [hM]; linear_combination (p * (D * Cm)) * hinv
    rw [e]
    have := mul_le_mul_of_nonneg_right hp_n hDC
    linarith
  have f5 : n * (p ^ (3 / 2 : ℝ) / Real.sqrt n * W) ≤ Real.sqrt (8 * Cm) * (n * D) := by
    have e : n * (p ^ (3 / 2 : ℝ) / Real.sqrt n * W) =
        Real.sqrt (8 * Cm) * (p ^ (3 / 2 : ℝ) * Real.sqrt D / (c * Real.sqrt n)) * (n * q) := by
      rw [hW]; field_simp
    have h2 : p ^ (3 / 2 : ℝ) * Real.sqrt D / (c * Real.sqrt n) ≤ n * D :=
      (div_le_iff₀ (mul_pos hc hsn0)).2 (by linarith [key2])
    rw [e, hinv]
    have := mul_le_mul_of_nonneg_left h2 hK0
    linarith
  have f6 : n * (p ^ 2 / n * B) = 8 * (p ^ 2 * (q / c ^ 2)) := by
    rw [hB]; field_simp
  have hsum : n * Real.sqrt (n * p) * M + (n * (Real.sqrt p * W) + n * (p * M) +
      n * (p ^ (3 / 2 : ℝ) / Real.sqrt n * W) + n * (p ^ 2 / n * B)) ≤
      n * D * Cm + (Real.sqrt (8 * Cm) * (n * D) + n * D * Cm + Real.sqrt (8 * Cm) * (n * D) + 8 * (p ^ 2 * (q / c ^ 2))) := by
    rw [f6]; linarith [f2, f3, f4, f5]
  have hmain := mul_le_mul_of_nonneg_left hsum hCt
  have hexp : n ^ 2 * M + Ct * (n * Real.sqrt (n * p) * M + n * (Real.sqrt p * W + p * M +
      p ^ (3 / 2 : ℝ) / Real.sqrt n * W + p ^ 2 / n * B)) =
      n ^ 2 * M + Ct * (n * Real.sqrt (n * p) * M + (n * (Real.sqrt p * W) + n * (p * M) +
      n * (p ^ (3 / 2 : ℝ) / Real.sqrt n * W) + n * (p ^ 2 / n * B))) := by ring
  rw [hexp, f1]
  nlinarith [mul_nonneg hCt hX, mul_nonneg hCm hY, mul_nonneg hCt hY, mul_nonneg (mul_nonneg hCt hK0) hY,
    mul_nonneg (mul_nonneg hCt hCm) hY, mul_nonneg (mul_nonneg hCt hCm) hX, mul_nonneg (mul_nonneg hCt hK0) hX]

/-- **Absolute pair sums at a fixed time** (`trf_abs`): for a cutoff kernel `κ ≤ 8/max(c,‖x‖)²`,
supported in `‖x‖ ≤ 2D`, with `N^{-739/1000} ≤ c ≤ N^{-1/3}`, the pair sums
`∑_i ∑_{j≠i} q κ(x_i - x_j)` are at most `C (N D + p² q / c²)` on a good set of confidence `a`. -/
theorem trf_abs (T pad Cf cf a : ℝ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → ChaosF.Phase → ℝ,
    BaseData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ c : ℝ,
    (N : ℝ) ^ (-(739 / 1000 : ℝ)) ≤ c → c ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) →
    ∀ κ : ChaosF.Pos → ℝ, Measurable κ → (∀ x, 0 ≤ κ x) → (∀ x, κ (-x) = κ x) →
    (∀ x, κ x ≤ 8 / max c ‖x‖ ^ 2) → (∀ x, 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) < ‖x‖ → κ x = 0) →
    ∃ G : Set (ChaosF.Config N), ChaosF.SampleGood a 1 (ChaosF.productLaw f t N) G ∧ ∀ Z ∈ G,
      ∑ i : Fin N, ∑ j ∈ univ.erase i, ChaosF.charge N * κ ((Z i).1 - (Z j).1) ≤
        C * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          ChaosF.likelihoodScale N ^ 2 * (ChaosF.charge N / c ^ 2)) := by
  obtain ⟨Ct, hCt, hTrp⟩ := trp_mean a ha
  obtain ⟨CG, hCGdef⟩ : ∃ x : ℝ, x = 8 * (6 * |RepulsiveChaos.ballVol| +
      |(volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal|) := ⟨_, rfl⟩
  have hCG0 : 0 ≤ CG := by rw [hCGdef]; positivity
  obtain ⟨Cm, hCmdef⟩ : ∃ x : ℝ, x = |RepulsiveChaos.rhoBound Cf cf| * CG + 1 := ⟨_, rfl⟩
  have hCm1 : 1 ≤ Cm := by rw [hCmdef]; nlinarith [abs_nonneg (RepulsiveChaos.rhoBound Cf cf)]
  have hCm0 : 0 ≤ Cm := by linarith
  have hK0 : 0 ≤ Real.sqrt (8 * Cm) := Real.sqrt_nonneg _
  refine ⟨Cm + 2 * Ct * Cm + 2 * Ct * Real.sqrt (8 * Cm) + 8 * Ct, by
    have := mul_nonneg hCt.le hCm0; have := mul_nonneg hCt.le hK0; linarith, 2, ?_⟩
  intro f hf N hN hN2 t ht c hc1 hc2 κ hκm hκ0 hκe hκle hκs
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hn0 : (0 : ℝ) < N := by linarith
  have hN1 : 1 ≤ N := by omega
  have hc : 0 < c := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hc1
  have hcD : c ≤ trfD N := by unfold trfD; exact hc2
  have hDpos : 0 < trfD N := trfD_pos hN1
  have htW : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (ChaosF.Tba.tba_markLaw_facts hf.toDensData t htW).1
  have hprod : ChaosF.productLaw f t N = Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) :=
    (ChaosF.Tba.tba_markLaw_facts hf.toDensData t htW).2 N
  have hq : ChaosF.charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 ≤ ChaosF.charge N := by rw [hq]; positivity
  have hqpos : 0 < ChaosF.charge N := by rw [hq]; positivity
  have hκc : ∀ v : ChaosF.Pos, κ v ≤ 8 / c ^ 2 := by
    intro v
    have hcm : c ^ 2 ≤ (max c ‖v‖) ^ 2 := pow_le_pow_left₀ hc.le (le_max_left _ _) 2
    exact (hκle v).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hcm)
  have hκint : Integrable κ := Integrable.mono' (trhA_integrable (trfD N) c) hκm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hκ0 x)]; exact trhA_dom hκle (fun y hy => hκs y hy) x)
  have hI : ∫ v, κ v ≤ CG * trfD N := by
    calc ∫ v, κ v ≤ ∫ v, trhA (trfD N) c v :=
          integral_mono hκint (trhA_integrable _ _) (fun x => trhA_dom hκle (fun y hy => hκs y hy) x)
      _ ≤ CG * trfD N := by rw [hCGdef]; exact trhA_integral_le hDpos hc hcD
  have hI0 : 0 ≤ ∫ v, κ v := integral_nonneg hκ0
  have hgint : ∫ v, ChaosF.charge N * κ v = ChaosF.charge N * ∫ v, κ v := integral_const_mul _ _
  have hgm : Measurable (fun v => ChaosF.charge N * κ v) := measurable_const.mul hκm
  have hg0 : ∀ v, 0 ≤ ChaosF.charge N * κ v := fun v => mul_nonneg hq0 (hκ0 v)
  have hgB : ∀ v, ChaosF.charge N * κ v ≤ ChaosF.charge N * (8 / c ^ 2) :=
    fun v => mul_le_mul_of_nonneg_left (hκc v) hq0
  have hgi : Integrable (fun v => ChaosF.charge N * κ v) := hκint.const_mul _
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = ChaosF.charge N * trfD N * Cm := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = ChaosF.charge N * (8 / c ^ 2) := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; exact mul_pos (mul_pos hqpos hDpos) (by linarith)
  have hBpos : 0 < B := by rw [hB]; exact mul_pos hqpos (div_pos (by norm_num) (pow_pos hc 2))
  have hrowg : ∀ z : ChaosF.Pos, ∫ w : ChaosF.Phase, ChaosF.charge N * κ (z - w.1)
      ∂(RepulsiveChaos.markLaw f t) ≤ M := by
    intro z
    refine (trh_row hf htW hgm hg0 hgB hgi z).trans ?_
    show RepulsiveChaos.rhoBound Cf cf * ∫ v, ChaosF.charge N * κ v ≤ M
    have hρ : RepulsiveChaos.rhoBound Cf cf * (ChaosF.charge N * ∫ v, κ v) ≤
        ChaosF.charge N * (trfD N * Cm) := by
      calc RepulsiveChaos.rhoBound Cf cf * (ChaosF.charge N * ∫ v, κ v)
          = ChaosF.charge N * (RepulsiveChaos.rhoBound Cf cf * ∫ v, κ v) := by ring
        _ ≤ ChaosF.charge N * (|RepulsiveChaos.rhoBound Cf cf| * ∫ v, κ v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hI0) hq0
        _ ≤ ChaosF.charge N * (|RepulsiveChaos.rhoBound Cf cf| * (CG * trfD N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (abs_nonneg _)) hq0
        _ ≤ ChaosF.charge N * (trfD N * Cm) := by
          apply mul_le_mul_of_nonneg_left _ hq0
          rw [hCmdef]
          have e : |RepulsiveChaos.rhoBound Cf cf| * (CG * trfD N) = trfD N * (|RepulsiveChaos.rhoBound Cf cf| * CG) := by ring
          rw [e]
          nlinarith
    have e : ChaosF.charge N * trfD N * Cm = ChaosF.charge N * (trfD N * Cm) := by ring
    rw [hgint, hM, e]
    exact hρ
  have hev : ∀ z z' : ChaosF.Phase, κ (z.1 - z'.1) = κ (z'.1 - z.1) := by
    intro z z'
    have h := hκe (z'.1 - z.1)
    rw [neg_sub] at h
    exact h
  have hKm : Measurable (Function.uncurry fun z z' : ChaosF.Phase => ChaosF.charge N * κ (z.1 - z'.1)) :=
    measurable_const.mul (hκm.comp (((measurable_fst.comp measurable_fst)).sub (measurable_fst.comp measurable_snd)))
  have hrow : ∀ z : ChaosF.Phase, ∫ z', |ChaosF.charge N * κ (z.1 - z'.1)|
      ∂(RepulsiveChaos.markLaw f t) ≤ M := by
    intro z
    have e : (fun z' : ChaosF.Phase => |ChaosF.charge N * κ (z.1 - z'.1)|) =
        fun z' => ChaosF.charge N * κ (z.1 - z'.1) := by
      funext z'; rw [abs_of_nonneg (hg0 _)]
    rw [e]
    exact hrowg z.1
  have hcol : ∀ z' : ChaosF.Phase, ∫ z, |ChaosF.charge N * κ (z.1 - z'.1)|
      ∂(RepulsiveChaos.markLaw f t) ≤ M := by
    intro z'
    have e : (fun z : ChaosF.Phase => |ChaosF.charge N * κ (z.1 - z'.1)|) =
        fun z => ChaosF.charge N * κ (z'.1 - z.1) := by
      funext z; rw [abs_of_nonneg (hg0 _), hev z z']
    rw [e]
    exact hrowg z'.1
  have hmean : ∀ z : ChaosF.Phase, |∫ z', ChaosF.charge N * κ (z.1 - z'.1)
      ∂(RepulsiveChaos.markLaw f t)| ≤ M := fun z =>
    (abs_integral_le_integral_abs).trans (hrow z)
  have hKB : ∀ z z' : ChaosF.Phase, |ChaosF.charge N * κ (z.1 - z'.1)| ≤ B := fun z z' => by
    rw [abs_of_nonneg (hg0 _), hB]; exact hgB _
  obtain ⟨G, hG, hGb⟩ := hTrp N hN2 (RepulsiveChaos.markLaw f t)
    (fun z z' : ChaosF.Phase => ChaosF.charge N * κ (z.1 - z'.1)) hKm B M M hBpos hMpos hKB hrow hcol hmean
  have hN1' : (1 : ℝ) ≤ N := by linarith
  have hp0 : 0 ≤ ChaosF.likelihoodScale N := by unfold ChaosF.likelihoodScale; positivity
  have hpn : ChaosF.likelihoodScale N ≤ (N : ℝ) ^ (11 / 100 : ℝ) := by
    unfold ChaosF.likelihoodScale ChaosF.eta
    exact Real.rpow_le_rpow_of_exponent_le hN1' (by norm_num)
  refine ⟨G, ?_, fun Z hZ => ?_⟩
  · rw [hprod]; exact hG
  · have h1 := hGb Z hZ
    dsimp only at h1
    have hnum := trh_num (n := (N : ℝ)) (q := ChaosF.charge N) (D := trfD N) (M := M) (B := B) (c := c)
      (p := ChaosF.likelihoodScale N) (Ct := Ct) (Cm := Cm) hn hCt.le hCm0 hc hc1 hp0 hpn hq rfl hM hB
    exact le_trans (le_abs_self _) (h1.trans hnum)

end ChaosF.Proofs
