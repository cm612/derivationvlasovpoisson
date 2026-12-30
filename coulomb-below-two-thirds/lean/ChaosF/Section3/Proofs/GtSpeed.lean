module

public import ChaosF.Section3.Proofs.GtAllExp
public import ChaosF.Section2.Proofs.LikSpeedCap
public import ChaosF.Gen.DensBasicD

/-! # The speed event of `gg_all` (`GtSpeed`)

A label violates `speed` only if its phase has `‖z.1‖ + ‖z.2‖ > min(L², N)`. The one-mark mass of this
set is bounded by the single-particle tail `repulsive_single_tail`, and `N` times the bound is small. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The finite constant of the tail bound (it depends on `cf` only). -/
noncomputable def gt_Ik (cf : ℝ) : ℝ :=
  (∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(cf / 2) * (‖z.1‖ + ‖z.2‖)))).toReal

lemma gt_norm_le_sum (z : Phase) : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  rw [Prod.norm_def]
  exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])

/-- The one-mark tail: the mass of `{R < ‖z.1‖+‖z.2‖}` is at most `|C| e^{-cR/2} I`. -/
lemma gt_tail_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (R : ℝ) :
    markLaw f t {z : Phase | R < ‖z.1‖ + ‖z.2‖} ≤
      ENNReal.ofReal (|Cf| * Real.exp (-(cf / 2) * R) * gt_Ik cf) := by
  have hIt : (∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(cf / 2) * (‖z.1‖ + ‖z.2‖)))) ≠ ⊤ := by
    have h := RepulsiveChaos.phase_exp_lintegral_lt_top (κ := cf / 2) (by linarith [hf.c_pos])
    simp only [← neg_mul] at h
    exact h.ne
  have ha : 0 ≤ |Cf| * Real.exp (-(cf / 2) * R) := mul_nonneg (abs_nonneg Cf) (Real.exp_pos _).le
  have h1 := dns_repulsive_single_tail (N := R) hf.toDensData ht
  have e : ENNReal.ofReal (|Cf| * Real.exp (-(cf / 2) * R) * gt_Ik cf)
      = ENNReal.ofReal (|Cf| * Real.exp (-(cf / 2) * R)) *
        (∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(cf / 2) * (‖z.1‖ + ‖z.2‖)))) := by
    unfold gt_Ik
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hIt]
  rw [e]
  exact h1

/-- The speed set: a label outside it has `‖z.2‖ ≤ L²` and `‖z‖ ≤ N`. -/
def gt_speedBad (N : ℕ) : Set Phase :=
  {z : Phase | (logScale N) ^ 2 < ‖z.1‖ + ‖z.2‖} ∪ {z : Phase | (N : ℝ) < ‖z.1‖ + ‖z.2‖}

lemma gt_speed_ok {N : ℕ} {z : Phase} (h : z ∉ gt_speedBad N) :
    ‖z.2‖ ≤ (logScale N) ^ 2 ∧ ‖z‖ ≤ N := by
  simp only [gt_speedBad, mem_union, mem_setOf_eq, not_or, not_lt] at h
  exact ⟨le_trans (le_add_of_nonneg_left (norm_nonneg _)) h.1,
    (gt_norm_le_sum z).trans h.2⟩

lemma gt_Ik_nonneg (cf : ℝ) : 0 ≤ gt_Ik cf := ENNReal.toReal_nonneg

/-- The mass of the speed set of one label. -/
lemma gt_speed_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (N : ℕ) :
    markLaw f t (gt_speedBad N) ≤
      ENNReal.ofReal (|Cf| * gt_Ik cf * (Real.exp (-(cf / 2) * (logScale N) ^ 2) +
        Real.exp (-(cf / 2) * (N : ℝ)))) := by
  unfold gt_speedBad
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (gt_tail_mass hf ht _) (gt_tail_mass hf ht _)).trans ?_
  have hA : 0 ≤ |Cf| * Real.exp (-(cf / 2) * (logScale N) ^ 2) * gt_Ik cf :=
    mul_nonneg (mul_nonneg (abs_nonneg Cf) (Real.exp_pos _).le) (gt_Ik_nonneg cf)
  have hB : 0 ≤ |Cf| * Real.exp (-(cf / 2) * (N : ℝ)) * gt_Ik cf :=
    mul_nonneg (mul_nonneg (abs_nonneg Cf) (Real.exp_pos _).le) (gt_Ik_nonneg cf)
  rw [← ENNReal.ofReal_add hA hB]
  apply le_of_eq
  congr 1
  ring

/-- For large `N` the speed bound times `N` is at most `1`. -/
lemma gt_speed_small (cf K : ℝ) (hc : 0 < cf) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      (N : ℝ) * (K * (Real.exp (-(cf / 2) * (logScale N) ^ 2) + Real.exp (-(cf / 2) * (N : ℝ)))) ≤ 1 := by
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, Real.exp (10 / cf) ≤ N₁ := ⟨⌈Real.exp (10 / cf)⌉₊, Nat.le_ceil _⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, K ≤ N₂ := ⟨⌈K⌉₊, Nat.le_ceil _⟩
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, 16 * K / cf ^ 2 ≤ N₃ := ⟨⌈16 * K / cf ^ 2⌉₊, Nat.le_ceil _⟩
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N hN hN2 => ?_⟩
  have hNa : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hKN : K ≤ (N : ℝ) := le_trans hN₂ (by exact_mod_cast hNb)
  have hcN : 16 * K / cf ^ 2 ≤ (N : ℝ) := le_trans hN₃ (by exact_mod_cast hNc)
  set L := logScale N with hL
  have hLdef : L = Real.log (2 * (N : ℝ)) := rfl
  have hexpL : Real.exp L = 2 * (N : ℝ) := by
    rw [hLdef, Real.exp_log (by linarith)]
  have hLbig : 10 / cf ≤ L := by
    rw [hLdef]
    have : Real.exp (10 / cf) ≤ 2 * (N : ℝ) := by
      have : (N : ℝ) ≥ Real.exp (10 / cf) := le_trans (by exact_mod_cast hN₁) (by exact_mod_cast hNa)
      linarith
    rw [← Real.log_exp (10 / cf)]
    exact Real.log_le_log (Real.exp_pos _) this
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLbig
  -- first term
  have t1 : Real.exp (-(cf / 2) * L ^ 2) ≤ 1 / (2 * (N : ℝ)) ^ 5 := by
    have h5 : -(cf / 2) * L ^ 2 ≤ -5 * L := by
      have : 5 ≤ cf / 2 * L := by
        have := mul_le_mul_of_nonneg_left hLbig (by linarith : (0 : ℝ) ≤ cf / 2 * 1)
        have e : cf / 2 * (10 / cf) = 5 := by field_simp; ring
        nlinarith
      nlinarith
    have he : Real.exp (-5 * L) = 1 / (2 * (N : ℝ)) ^ 5 := by
      rw [show -5 * L = -(((5 : ℕ) : ℝ) * L) by push_cast; ring, Real.exp_neg, Real.exp_natCast_mul,
        hexpL, one_div]
    rw [← he]
    exact Real.exp_le_exp.2 h5
  -- second term
  have t2 : Real.exp (-(cf / 2) * (N : ℝ)) ≤ 8 / (cf ^ 2 * (N : ℝ) ^ 2) := by
    have hx : 0 ≤ cf / 2 * (N : ℝ) := by positivity
    have hf := Real.pow_div_factorial_le_exp (cf / 2 * (N : ℝ)) hx 2
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac] at hf
    have hpos : 0 < cf / 2 * (N : ℝ) ^ 2 / 2 := by positivity
    rw [show -(cf / 2) * (N : ℝ) = -(cf / 2 * (N : ℝ)) by ring, Real.exp_neg]
    have hx2 : (cf / 2 * (N : ℝ)) ^ 2 / 2 > 0 := by positivity
    calc (Real.exp (cf / 2 * (N : ℝ)))⁻¹ ≤ ((cf / 2 * (N : ℝ)) ^ 2 / 2)⁻¹ :=
          inv_anti₀ hx2 hf
      _ = 8 / (cf ^ 2 * (N : ℝ) ^ 2) := by
          field_simp
          ring
  -- the two terms
  have A : (N : ℝ) * K * (1 / (2 * (N : ℝ)) ^ 5) ≤ 1 / 2 := by
    have h1 : (N : ℝ) * K * (1 / (2 * (N : ℝ)) ^ 5) ≤ (N : ℝ) * N * (1 / (2 * (N : ℝ)) ^ 5) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hKN hNpos.le
    refine h1.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have h25 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e : (2 * (N : ℝ)) ^ 5 = 32 * (N : ℝ) ^ 5 := by ring
    rw [e]
    nlinarith [h25]
  have Bn : (N : ℝ) * K * (8 / (cf ^ 2 * (N : ℝ) ^ 2)) ≤ 1 / 2 := by
    have e : (N : ℝ) * K * (8 / (cf ^ 2 * (N : ℝ) ^ 2)) = 8 * K / (cf ^ 2 * (N : ℝ)) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h16 : 16 * K ≤ cf ^ 2 * (N : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hcN
      linarith
    linarith
  have t1' : (N : ℝ) * (K * Real.exp (-(cf / 2) * L ^ 2)) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left t1 (by positivity : (0 : ℝ) ≤ (N : ℝ) * K)
    nlinarith [A]
  have t2' : (N : ℝ) * (K * Real.exp (-(cf / 2) * (N : ℝ))) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ (N : ℝ) * K)
    nlinarith [Bn]
  have : (N : ℝ) * (K * (Real.exp (-(cf / 2) * L ^ 2) + Real.exp (-(cf / 2) * (N : ℝ))))
      = (N : ℝ) * (K * Real.exp (-(cf / 2) * L ^ 2)) + (N : ℝ) * (K * Real.exp (-(cf / 2) * (N : ℝ))) := by
    ring
  rw [this]
  linarith

end ChaosF.Proofs
