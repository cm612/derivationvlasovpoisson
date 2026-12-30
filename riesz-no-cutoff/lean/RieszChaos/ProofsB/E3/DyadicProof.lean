module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.SoftShellBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma dyadRadius_inv_eq_pow_two (j : ℕ) : (dyadRadius j)⁻¹ = (2 : ℝ) ^ j := by
  unfold dyadRadius
  rw [← inv_pow]
  norm_num

lemma dyadRadius_eq_inv_pow_two (j : ℕ) : dyadRadius j = ((2 : ℝ) ^ j)⁻¹ := by
  rw [← dyadRadius_inv_eq_pow_two j, inv_inv]

lemma sqrt2_eq_rpow : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2

lemma two_mul_sqrt2 : (2 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
  calc (2 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.rpow_one, sqrt2_eq_rpow]
    _ = (2 : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by norm_num

lemma dyadRadius_three_halves (j : ℕ) :
    (dyadRadius j) ^ (3 / 2 : ℝ) = (((2 : ℝ) * Real.sqrt 2) ^ j)⁻¹ := by
  rw [two_mul_sqrt2]
  have hbase : dyadRadius j = ((2 : ℝ) ^ j)⁻¹ := dyadRadius_eq_inv_pow_two j
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h1 : (dyadRadius j) ^ (3 / 2 : ℝ) = ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) := by
    rw [hbase, Real.inv_rpow (le_of_lt hpos), ← Real.rpow_neg (le_of_lt hpos)]
  have h2 : ((2 : ℝ) ^ j) ^ (-(3 / 2 : ℝ)) = ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ j := by
    rw [← Real.rpow_natCast (2 : ℝ) j]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 2 : ℝ))) j]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (j : ℝ) (-(3 / 2 : ℝ))]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (-(3 / 2 : ℝ)) (j : ℝ)]
    congr 1
    ring
  have h3 : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) = (((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (3 / 2 : ℝ)
  rw [h1, h2, h3, inv_pow]

lemma two_rpow_three_halves (j : ℕ) :
    ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ) = ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast (2 : ℝ) j]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) j]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (j : ℝ) (3 / 2 : ℝ)]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) (3 / 2 : ℝ) (j : ℝ)]
  congr 1
  ring

/-- Geometric sum of `q ^ j` over `Finset.range J`, for `q ≠ 1`. -/
lemma geom_sum_q_range {q : ℝ} (hq : q ≠ 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, q ^ j = (q ^ J - 1) / (q - 1) := geom_sum_eq hq J

/-- TeX 3146 shell summation: summing `min(√Δ/a, Δ a^{-3/2})` over the dyadic
radii `a ≥ d` gives `C d^{-1} min(√Δ, Δ / √d)`. -/
theorem eq_softgrad_dyadic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d Δ : ℝ), 0 < d → d < 1 → 0 ≤ Δ → Δ ≤ 1 →
      ∀ J : ℕ, dyadRadius J ≤ d → d < 2 * dyadRadius J →
        (∑ j ∈ Finset.range J,
            min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ))) ≤
          C * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
  refine ⟨128, by norm_num, ?_⟩
  intro d Δ hd0 hd1 hΔ0 hΔ1 J hJle hJge
  have hq2le : (2 : ℝ) ≤ 2 * Real.sqrt 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hqdef : (2 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := two_mul_sqrt2
  rcases hΔ0.eq_or_lt with rfl | hΔpos
  · have hzero : ∀ j ∈ Finset.range J,
        min (Real.sqrt (0 : ℝ) / dyadRadius j) (0 / (dyadRadius j) ^ (3 / 2 : ℝ)) = 0 := by
      intro j _; simp
    rw [Finset.sum_congr rfl hzero, Finset.sum_eq_zero (fun _ _ => rfl)]
    simp
  -- rewrite summands
  have hterm : ∀ j : ℕ,
      min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ)) =
        min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * ((2 : ℝ) * Real.sqrt 2) ^ j) := by
    intro j
    have hinv : (dyadRadius j)⁻¹ = (2 : ℝ) ^ j := dyadRadius_inv_eq_pow_two j
    have h32 : ((dyadRadius j) ^ (3 / 2 : ℝ))⁻¹ = ((2 : ℝ) * Real.sqrt 2) ^ j := by
      rw [dyadRadius_three_halves j, inv_inv]
    have h1 : Real.sqrt Δ / dyadRadius j = Real.sqrt Δ * (2 : ℝ) ^ j := by
      rw [div_eq_mul_inv, hinv]
    have h2 : Δ / (dyadRadius j) ^ (3 / 2 : ℝ) = Δ * ((2 : ℝ) * Real.sqrt 2) ^ j := by
      rw [div_eq_mul_inv, h32]
    rw [h1, h2]
  have hsum_eq : (∑ j ∈ Finset.range J,
        min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ))) =
      ∑ j ∈ Finset.range J,
        min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * ((2 : ℝ) * Real.sqrt 2) ^ j) :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum_eq]
  set q : ℝ := 2 * Real.sqrt 2 with hq
  have hqeq : q = (2 : ℝ) ^ (3 / 2 : ℝ) := hqdef
  have hq_gt1 : 1 < q := by
    rw [hq]
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hqpos : 0 < q := by linarith
  have hq_coef : q / (q - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hdpos : 0 < d := hd0
  have hd32 : d ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h2J_le : (2 : ℝ) ^ J ≤ 2 / d := by
    have h1 : dyadRadius J = ((2 : ℝ) ^ J)⁻¹ := dyadRadius_eq_inv_pow_two J
    rw [h1] at hJge
    have h2 : d * (2 : ℝ) ^ J < 2 := by
      have h1' : d * (2 : ℝ) ^ J < 2 * ((2 : ℝ) ^ J)⁻¹ * (2 : ℝ) ^ J :=
        mul_lt_mul_of_pos_right hJge (by positivity)
      rwa [mul_assoc, inv_mul_cancel₀ (by positivity : ((2 : ℝ) ^ J) ≠ 0), mul_one] at h1'
    refine (le_div_iff₀ hd0).mpr ?_
    linarith [mul_comm d ((2 : ℝ) ^ J)]
  have hsumB : ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ j ≤ q ^ n / (q - 1) := by
    intro n
    rw [geom_sum_eq (by linarith : q ≠ 1)]
    have h1 : (1 : ℝ) ≤ q ^ n := one_le_pow₀ (le_of_lt hq_gt1)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hminA : ∀ j, min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * q ^ j) ≤ Real.sqrt Δ * (2 : ℝ) ^ j :=
    fun j => min_le_left _ _
  have hminB : ∀ j, min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * q ^ j) ≤ Δ * q ^ j :=
    fun j => min_le_right _ _
  rcases lt_or_eq_of_le hΔ1 with hΔlt | hΔeq
  · -- 0 < Δ < 1
    set K := dyadCutoffIndex Δ hΔpos with hKdef
    have hKle : dyadRadius K ≤ Δ := dyadCutoffIndex_le Δ hΔpos
    have hKge : Δ < 2 * dyadRadius K := dyadCutoffIndex_ge Δ hΔpos hΔlt
    have hKpos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h0 | hpos
      · exfalso
        rw [h0] at hKle
        simp [dyadRadius] at hKle
        linarith
      · exact hpos
    have h2K_le : (2 : ℝ) ^ K ≤ 2 / Δ := by
      have h1 : dyadRadius K = ((2 : ℝ) ^ K)⁻¹ := dyadRadius_eq_inv_pow_two K
      rw [h1] at hKge
      have h2 : Δ * (2 : ℝ) ^ K < 2 := by
        have h1' : Δ * (2 : ℝ) ^ K < 2 * ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K :=
          mul_lt_mul_of_pos_right hKge (by positivity)
        rwa [mul_assoc, inv_mul_cancel₀ (by positivity : ((2 : ℝ) ^ K) ≠ 0), mul_one] at h1'
      refine (le_div_iff₀ hΔpos).mpr ?_
      linarith [mul_comm Δ ((2 : ℝ) ^ K)]
    have hqK_le : q ^ K ≤ q / Δ ^ (3 / 2 : ℝ) := by
      rw [hqeq]
      rw [← two_rpow_three_halves K]
      have h1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ K) h2K_le
        (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ))
      refine h1.trans_eq ?_
      rw [Real.div_rpow (by norm_num) hΔpos.le]
    have hΔ32 : Δ ^ (3 / 2 : ℝ) = Δ * Real.sqrt Δ := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hΔpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hΔne : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔpos).ne'
    have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔpos.le
    rcases le_or_gt K J with hKJ | hKJlt
    · -- K ≤ J
      have hsplit : ∑ j ∈ Finset.range J, min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * q ^ j) =
          (∑ j ∈ Finset.range K, min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * q ^ j)) +
            (∑ j ∈ Finset.Ico K J, min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * q ^ j)) := by
        rw [← Finset.sum_range_add_sum_Ico _ hKJ]
      have hfirst : ∑ j ∈ Finset.range K, min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * q ^ j) ≤
          (q / (q - 1)) * (1 / Real.sqrt Δ) := by
        refine (Finset.sum_le_sum (fun j _ => hminB j)).trans ?_
        have h1 : ∑ j ∈ Finset.range K, Δ * q ^ j = Δ * ∑ j ∈ Finset.range K, q ^ j := by
          rw [Finset.mul_sum]
        rw [h1]
        have h2 : Δ * ∑ j ∈ Finset.range K, q ^ j ≤ Δ * (q ^ K / (q - 1)) :=
          mul_le_mul_of_nonneg_left (hsumB K) hΔ0
        have h3 : Δ * (q ^ K / (q - 1)) ≤ Δ * ((q / Δ ^ (3 / 2 : ℝ)) / (q - 1)) := by
          apply mul_le_mul_of_nonneg_left _ hΔ0
          exact div_le_div_of_nonneg_right hqK_le (by linarith)
        have h4 : Δ * ((q / Δ ^ (3 / 2 : ℝ)) / (q - 1)) =
            (q / (q - 1)) * (Δ / Δ ^ (3 / 2 : ℝ)) := by
          field_simp
        have h5 : Δ / Δ ^ (3 / 2 : ℝ) = 1 / Real.sqrt Δ := by
          rw [hΔ32]
          field_simp [hΔpos.ne', hΔne]
        rw [h4, h5] at h3
        exact h2.trans h3
      have hsecond : ∑ j ∈ Finset.Ico K J, min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * q ^ j) ≤
          Real.sqrt Δ * (2 : ℝ) ^ J := by
        refine (Finset.sum_le_sum (fun j _ => hminA j)).trans ?_
        have hsplit2 : ∑ j ∈ Finset.Ico K J, Real.sqrt Δ * (2 : ℝ) ^ j =
            Real.sqrt Δ * ∑ j ∈ Finset.Ico K J, (2 : ℝ) ^ j := by rw [Finset.mul_sum]
        rw [hsplit2]
        have hgeo : ∑ j ∈ Finset.Ico K J, (2 : ℝ) ^ j = (2 : ℝ) ^ J - (2 : ℝ) ^ K := by
          rw [geom_sum_Ico (by norm_num : (2:ℝ) ≠ 1) hKJ]
          ring
        rw [hgeo]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg Δ)
        linarith [pow_pos (by norm_num : (0:ℝ) < 2) K]
      have hΔ_ge : d / 2 ≤ Δ := by
        have h1 : d / 2 ≤ dyadRadius J := by linarith
        have h2 : dyadRadius J ≤ dyadRadius K := dyadRadius_anti hKJ
        linarith
      rcases le_total Δ d with hΔd | hdΔ
      · -- Δ ≤ d: min = Δ/√d, target = 128 Δ/(d√d)
        have hd_le : d ≤ 2 * Δ := by linarith
        have hsqrtd_le : Real.sqrt d ≤ 2 * Real.sqrt Δ := by
          have h1 : Real.sqrt d ≤ Real.sqrt (2 * Δ) := Real.sqrt_le_sqrt hd_le
          have h2 : Real.sqrt (2 * Δ) = Real.sqrt 2 * Real.sqrt Δ := Real.sqrt_mul (by norm_num) Δ
          rw [h2] at h1
          have h3 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
          nlinarith [Real.sqrt_nonneg Δ]
        have hmin_eq : min (Real.sqrt Δ) (Δ / Real.sqrt d) = Δ / Real.sqrt d := by
          refine min_eq_right ?_
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hd0)]
          rw [← Real.sqrt_mul hΔ0]
          rw [Real.le_sqrt hΔ0 (by positivity)]
          nlinarith [hΔd, hΔpos]
        have htgt : (128 : ℝ) * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) =
            128 * (Δ / d ^ (3 / 2 : ℝ)) := by
          rw [hmin_eq, hd32]
          have hsqd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
          field_simp
        rw [htgt]
        have hpiece1 : (q / (q - 1)) * (1 / Real.sqrt Δ) ≤ 64 * (Δ / d ^ (3 / 2 : ℝ)) := by
          rw [hd32]
          have hstep1 : (q / (q - 1)) * (1 / Real.sqrt Δ) ≤ 2 * (1 / Real.sqrt Δ) :=
            mul_le_mul_of_nonneg_right hq_coef (by positivity)
          refine hstep1.trans ?_
          rw [show (2 : ℝ) * (1 / Real.sqrt Δ) = 2 / Real.sqrt Δ by ring]
          rw [show (64 : ℝ) * (Δ / (d * Real.sqrt d)) = (64 * Δ) / (d * Real.sqrt d) by ring]
          rw [le_div_iff₀ (by positivity : 0 < d * Real.sqrt d)]
          have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
          have hd_cub : d * Real.sqrt d ≤ 8 * (Δ * Real.sqrt Δ) := by
            have h3 : Real.sqrt d ^ 3 ≤ (2 * Real.sqrt Δ) ^ 3 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg d) hsqrtd_le 3
            have h4 : Real.sqrt d ^ 3 = d * Real.sqrt d := by
              rw [pow_succ, hsqd]
            have h5 : (2 * Real.sqrt Δ) ^ 3 = 8 * (Δ * Real.sqrt Δ) := by
              rw [show (2 * Real.sqrt Δ) ^ 3 = 8 * Real.sqrt Δ ^ 3 by ring,
                show Real.sqrt Δ ^ 3 = Real.sqrt Δ ^ 2 * Real.sqrt Δ by rw [pow_succ], hsqΔ]
            linarith
          have h1 : (2 / Real.sqrt Δ) * (d * Real.sqrt d) ≤
              (2 / Real.sqrt Δ) * (8 * (Δ * Real.sqrt Δ)) :=
            mul_le_mul_of_nonneg_left hd_cub (by positivity)
          have h2 : (2 / Real.sqrt Δ) * (8 * (Δ * Real.sqrt Δ)) = 16 * Δ := by
            field_simp [hΔne, hΔpos.ne']
            norm_num
          linarith
        have hpiece2 : Real.sqrt Δ * (2 : ℝ) ^ J ≤ 64 * (Δ / d ^ (3 / 2 : ℝ)) := by
          rw [hd32]
          have h1 : Real.sqrt Δ * (2 : ℝ) ^ J ≤ Real.sqrt Δ * (2 / d) :=
            mul_le_mul_of_nonneg_left h2J_le (Real.sqrt_nonneg Δ)
          refine h1.trans ?_
          rw [show Real.sqrt Δ * (2 / d) = 2 * Real.sqrt Δ / d by ring]
          rw [show (64 : ℝ) * (Δ / (d * Real.sqrt d)) = (64 * Δ) / (d * Real.sqrt d) by ring]
          rw [le_div_iff₀ (by positivity : 0 < d * Real.sqrt d)]
          have hle : 2 * Real.sqrt Δ * Real.sqrt d ≤ 2 * Real.sqrt Δ * (2 * Real.sqrt Δ) :=
            mul_le_mul_of_nonneg_left hsqrtd_le (by positivity)
          have h2 : 2 * Real.sqrt Δ * (2 * Real.sqrt Δ) = 4 * Δ := by
            rw [show 2 * Real.sqrt Δ * (2 * Real.sqrt Δ) = 4 * Real.sqrt Δ ^ 2 by ring, hsqΔ]
          have hsimp : (2 * Real.sqrt Δ / d) * (d * Real.sqrt d) =
              2 * Real.sqrt Δ * Real.sqrt d := by
            field_simp [hd0.ne']
          rw [hsimp]
          linarith
        rw [hsplit]
        linarith [hfirst, hsecond, hpiece1, hpiece2, hΔ0, hd0, hΔpos]
      · -- d ≤ Δ: min = √Δ, target = 128 √Δ/d
        have hmin_eq : min (Real.sqrt Δ) (Δ / Real.sqrt d) = Real.sqrt Δ := by
          refine min_eq_left ?_
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hd0)]
          rw [← Real.sqrt_mul hΔ0]
          rw [Real.sqrt_le_iff]
          constructor
          · linarith [hΔpos]
          · nlinarith [hdΔ, hd0, hsqΔ, Real.sq_sqrt hd0.le]
        have htgt : (128 : ℝ) * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) =
            128 * (Real.sqrt Δ / d) := by
          rw [hmin_eq]; field_simp
        rw [htgt]
        have hpiece1 : (q / (q - 1)) * (1 / Real.sqrt Δ) ≤ 64 * (Real.sqrt Δ / d) := by
          have hstep1 : (q / (q - 1)) * (1 / Real.sqrt Δ) ≤ 2 * (1 / Real.sqrt Δ) :=
            mul_le_mul_of_nonneg_right hq_coef (by positivity)
          refine hstep1.trans ?_
          rw [show (2 : ℝ) * (1 / Real.sqrt Δ) = 2 / Real.sqrt Δ by ring]
          rw [show (64 : ℝ) * (Real.sqrt Δ / d) = (64 * Real.sqrt Δ) / d by ring]
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hΔpos) hd0]
          nlinarith [hsqΔ, hdΔ]
        have hpiece2 : Real.sqrt Δ * (2 : ℝ) ^ J ≤ 64 * (Real.sqrt Δ / d) := by
          have h1 : Real.sqrt Δ * (2 : ℝ) ^ J ≤ Real.sqrt Δ * (2 / d) :=
            mul_le_mul_of_nonneg_left h2J_le (Real.sqrt_nonneg Δ)
          rw [show (2 : ℝ) / d = 2 * (1 / d) by ring] at h1
          have h2 : Real.sqrt Δ * (2 * (1 / d)) = 2 * (Real.sqrt Δ / d) := by ring
          rw [h2] at h1
          refine h1.trans ?_
          have : 0 ≤ Real.sqrt Δ / d := by positivity
          linarith
        rw [hsplit]
        linarith [hfirst, hsecond, hpiece1, hpiece2, hΔ0, hd0, hΔpos]
    · -- K > J
      have hK1 : 1 ≤ K := hKpos
      have hJK : J ≤ K - 1 := by
        have hlt : J < K := hKJlt
        omega
      have hΔlt_d : Δ < d := by
        have h1 : dyadRadius (K - 1) ≤ dyadRadius J := dyadRadius_anti hJK
        have h2 : Δ < dyadRadius (K - 1) := by
          have hK' : K = (K - 1) + 1 := by omega
          have h3 := hKge
          rw [hK'] at h3
          rw [dyadRadius_succ] at h3
          linarith
        exact lt_of_lt_of_le h2 (le_trans h1 hJle)
      have hmin_eq : min (Real.sqrt Δ) (Δ / Real.sqrt d) = Δ / Real.sqrt d := by
        refine min_eq_right ?_
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hd0)]
        rw [← Real.sqrt_mul hΔ0]
        rw [Real.le_sqrt hΔ0 (by positivity)]
        nlinarith [hΔlt_d.le, hΔpos]
      have htgt : (128 : ℝ) * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) =
          128 * (Δ / d ^ (3 / 2 : ℝ)) := by
        rw [hmin_eq, hd32]
        have hsqd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
        field_simp
      rw [htgt]
      have hsum_le : ∑ j ∈ Finset.range J, min (Real.sqrt Δ * (2 : ℝ) ^ j) (Δ * q ^ j) ≤
          Δ * (q ^ J / (q - 1)) := by
        refine (Finset.sum_le_sum (fun j _ => hminB j)).trans ?_
        have h1 : ∑ j ∈ Finset.range J, Δ * q ^ j = Δ * ∑ j ∈ Finset.range J, q ^ j := by
          rw [Finset.mul_sum]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hsumB J) hΔ0
      refine hsum_le.trans ?_
      have hqJ_le : q ^ J ≤ 2 * Real.sqrt 2 / d ^ (3 / 2 : ℝ) := by
        rw [hqeq]
        rw [← two_rpow_three_halves J]
        have h1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ J) h2J_le
          (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ))
        refine h1.trans_eq ?_
        rw [Real.div_rpow (by norm_num) hd0.le, ← hqeq, hq]
      have hstep : Δ * (q ^ J / (q - 1)) ≤ Δ * ((2 * Real.sqrt 2 / d ^ (3 / 2 : ℝ)) / (q - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hΔ0
        exact div_le_div_of_nonneg_right hqJ_le (by linarith)
      have hstep2 : Δ * ((2 * Real.sqrt 2 / d ^ (3 / 2 : ℝ)) / (q - 1)) ≤
          (2 * Real.sqrt 2) * (Δ / d ^ (3 / 2 : ℝ)) := by
        have hcoef1 : (1 : ℝ) / (q - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have hrew : Δ * ((2 * Real.sqrt 2 / d ^ (3 / 2 : ℝ)) / (q - 1)) =
            (2 * Real.sqrt 2) * (Δ / d ^ (3 / 2 : ℝ)) * ((1 : ℝ) / (q - 1)) := by
          field_simp
        rw [hrew]
        have hnn : 0 ≤ (2 * Real.sqrt 2) * (Δ / d ^ (3 / 2 : ℝ)) := by positivity
        have := mul_le_mul_of_nonneg_left hcoef1 hnn
        rwa [mul_one] at this
      have hconst : (2 * Real.sqrt 2) * (Δ / d ^ (3 / 2 : ℝ)) ≤ 128 * (Δ / d ^ (3 / 2 : ℝ)) := by
        have hnn : 0 ≤ Δ / d ^ (3 / 2 : ℝ) := by positivity
        have h1 : (2 : ℝ) * Real.sqrt 2 ≤ 128 := by
          have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
          linarith
        exact mul_le_mul_of_nonneg_right h1 hnn
      linarith
  · -- Δ = 1
    rw [hΔeq]
    have hmin_eq : ∀ j ∈ Finset.range J,
        min (Real.sqrt (1 : ℝ) * (2 : ℝ) ^ j) (1 * q ^ j) = (2 : ℝ) ^ j := by
      intro j _
      rw [Real.sqrt_one, one_mul, one_mul]
      refine min_eq_left ?_
      exact pow_le_pow_left₀ (by norm_num) (by linarith) j
    rw [Finset.sum_congr rfl hmin_eq]
    have hgeo : ∑ j ∈ Finset.range J, (2 : ℝ) ^ j = (2 : ℝ) ^ J - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num
    rw [hgeo]
    have hmin1 : min (Real.sqrt (1 : ℝ)) (1 / Real.sqrt d) = 1 := by
      rw [Real.sqrt_one]
      have : (1 : ℝ) ≤ 1 / Real.sqrt d := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hd0)]
        rw [one_mul]
        rw [Real.sqrt_le_iff]
        constructor <;> linarith [hd0, hd1]
      exact min_eq_left this
    rw [hmin1]
    have h2J_m1 : (2 : ℝ) ^ J - 1 ≤ 2 / d := by
      linarith [h2J_le, pow_pos (by norm_num : (0:ℝ) < 2) J]
    calc (2 : ℝ) ^ J - 1 ≤ 2 / d := h2J_m1
      _ = 2 * (1 / d) := by ring
      _ ≤ 128 * (1 / d) * 1 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end RieszChaos.ProofsB.E3
