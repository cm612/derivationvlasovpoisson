module

public import ChaosF.Section3.Proofs.MxLineA2

/-! # Part F, Section 3: line test of `mixed_impulse`, file B (statement b2; b1, b2x in MxLineC, b4 in MxLineD)

Standing hypotheses for every statement: `0 < U`, `0 < B'`, `1000 * B' ≤ hh`, `0 ≤ s2`.
`ℓ = hh / B'`. The indicator `1(supp)` is the closed condition of `mx_ga_supp`. -/

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- A function that vanishes near `y` has all iterated derivatives zero at `y`. -/
lemma mx_iter_norm_zero {f : Pos → ℝ} {y : Pos} (h : ∀ᶠ z in 𝓝 y, f z = 0) (i : ℕ) :
    ‖iteratedFDeriv ℝ i f y‖ = 0 := by
  have hev : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := h
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  cases i with
  | zero => simp
  | succ n =>
    rw [iteratedFDeriv_const_of_ne n.succ_ne_zero]
    simp

lemma mx_O_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) :=
  mx_h_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)

/-- Uniform bound on the derivatives of `y ↦ h(‖y‖²/50²)`. -/
lemma mx_O_bound : ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ y : Pos,
    ‖iteratedFDeriv ℝ i (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) y‖ ≤ K := by
  obtain ⟨Kh, hKh⟩ := mx_h_bound
  refine ⟨6 * |Kh|, fun i hi y => ?_⟩
  by_cases hy : ‖y‖ ≤ 100
  · have hq : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖ ^ 2 / 50 ^ 2) :=
      (contDiff_norm_sq ℝ).div_const _
    have hc := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := mx_h)
      (f := fun y : Pos => ‖y‖ ^ 2 / 50 ^ 2) mx_h_contDiff hq (n := i)
      (by exact_mod_cast le_top) y (C := Kh) (D := 1)
      (fun j hj => hKh j (hj.trans hi) _)
      (fun j h1 h2 => by
        have := mx_q_good (U := 50) (by norm_num) (v := y) (by linarith) (D := 1) zero_le_one
          (by norm_num) j h1 (h2.trans hi)
        simpa using this)
    have hc' : ‖iteratedFDeriv ℝ i (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) y‖ ≤
        (i.factorial : ℝ) * Kh * 1 ^ i := hc
    have hfac : (i.factorial : ℝ) ≤ 6 := by
      interval_cases i <;> norm_num [Nat.factorial]
    calc ‖iteratedFDeriv ℝ i (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) y‖
        ≤ (i.factorial : ℝ) * Kh * 1 ^ i := hc'
      _ ≤ 6 * |Kh| := by
          rw [one_pow, mul_one]
          calc (i.factorial : ℝ) * Kh ≤ (i.factorial : ℝ) * |Kh| :=
                mul_le_mul_of_nonneg_left (le_abs_self Kh) (Nat.cast_nonneg _)
            _ ≤ 6 * |Kh| := mul_le_mul_of_nonneg_right hfac (abs_nonneg Kh)
  · have hev : ∀ᶠ z in 𝓝 y, mx_h (‖z‖ ^ 2 / 50 ^ 2) = 0 := by
      have hlt : ∀ᶠ z in 𝓝 y, (100 : ℝ) < ‖z‖ :=
        continuousAt_const.eventually_lt continuous_norm.continuousAt (not_le.1 hy)
      filter_upwards [hlt] with z hz
      apply mx_h_zero
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [norm_nonneg z]
    rw [mx_iter_norm_zero hev i]
    have hK0 : 0 ≤ 6 * |Kh| := by positivity
    exact hK0

lemma mx_O_eq {B' : ℝ} (hB : 0 < B') (p : Pos) :
    ‖B'⁻¹ • p‖ ^ 2 / 50 ^ 2 = ‖p‖ ^ 2 / (50 * B') ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB.le)]
  field_simp

/-- Outside the support indicator, `mx_ga` vanishes near `v`. -/
lemma mx_ga_nS_zero {U hh B' s2 : ℝ} (hU : 0 < U) (hB : 0 < B') (hhB : 1000 * B' ≤ hh) (hs : 0 ≤ s2)
    {x v : Pos}
    (hns : ¬ (U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B')) :
    ∀ᶠ w in 𝓝 v, mx_ga U hh B' s2 x w = 0 := by
  have key2 : ∀ w : Pos, (‖w‖ < U / 4 ∨ 4 * U < ‖w‖ ∨ 100 * B' < ‖mx_p x w‖ ∨
      mx_sig x w < -2 * hh ∨ 60 * B' < mx_sig x w) → mx_ga U hh B' s2 x w = 0 := by
    intro w hw
    by_contra hne
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := mx_ga_supp U hh B' s2 x w hU hB hhB hs hne
    rcases hw with h | h | h | h | h <;> linarith
  have hev : ∀ᶠ w in 𝓝 v, (‖w‖ < U / 4 ∨ 4 * U < ‖w‖ ∨ 100 * B' < ‖mx_p x w‖ ∨
      mx_sig x w < -2 * hh ∨ 60 * B' < mx_sig x w) := by
    by_cases h1 : ‖v‖ < U / 4
    · exact ((continuous_norm.continuousAt (x := v)).eventually_lt continuousAt_const h1).mono
        fun w hw => Or.inl hw
    by_cases h2 : 4 * U < ‖v‖
    · exact (continuousAt_const.eventually_lt (continuous_norm.continuousAt (x := v)) h2).mono
        fun w hw => Or.inr (Or.inl hw)
    have hv1 : U / 4 ≤ ‖v‖ := not_lt.1 h1
    have hvne : v ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv1
      linarith
    have hp : ContinuousAt (fun w => ‖mx_p x w‖) v := (mx_p_contDiffAt x hvne).continuousAt.norm
    have hσ : ContinuousAt (fun w => mx_sig x w) v := (mx_sig_contDiffAt x hvne).continuousAt
    by_cases h3 : 100 * B' < ‖mx_p x v‖
    · exact (continuousAt_const.eventually_lt hp h3).mono fun w hw => Or.inr (Or.inr (Or.inl hw))
    by_cases h4 : mx_sig x v < -2 * hh
    · exact (hσ.eventually_lt continuousAt_const h4).mono
        fun w hw => Or.inr (Or.inr (Or.inr (Or.inl hw)))
    by_cases h5 : 60 * B' < mx_sig x v
    · exact (continuousAt_const.eventually_lt hσ h5).mono
        fun w hw => Or.inr (Or.inr (Or.inr (Or.inr hw)))
    exact absurd ⟨hv1, not_lt.1 h2, not_lt.1 h3, not_lt.1 h4, not_lt.1 h5⟩ hns
  exact hev.mono fun w hw => key2 w hw

/-- (b2) `v`-derivatives of order `≤ 3` of `mx_ga`. -/
theorem mx_ga_b2 : ∃ C : ℝ, ∀ (U hh B' s2 : ℝ) (x v : Pos), 0 < U → 0 < B' → 1000 * B' ≤ hh →
    0 ≤ s2 → ∀ m : ℕ, m ≤ 3 →
    ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_ga U hh B' s2 x v') v‖ ≤
      C * (s2 / U) * ((hh / B') / U) ^ m *
        (if U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B' then 1 else 0) := by
  obtain ⟨KO, hKO⟩ := mx_O_bound
  obtain ⟨Kr, hKr⟩ := mx_bdd_all mx_r_contDiff mx_r_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_r_bounds y).1]; exact (mx_r_bounds y).2)
  obtain ⟨K1, hK1⟩ := mx_bdd_all mx_t1_contDiff mx_t1_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_t1_bounds y).1]; exact (mx_t1_bounds y).2)
  obtain ⟨K2, hK2⟩ := mx_bdd_all mx_t2_contDiff mx_t2_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_t2_bounds y).1]; exact (mx_t2_bounds y).2)
  have hKr' : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_r y‖ ≤
      |Kr| + |K1| + |K2| + |KO| := fun i hi y =>
    (hKr i hi y).trans (by linarith [le_abs_self Kr, abs_nonneg K1, abs_nonneg K2, abs_nonneg KO])
  have hK1' : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_t1 y‖ ≤
      |Kr| + |K1| + |K2| + |KO| := fun i hi y =>
    (hK1 i hi y).trans (by linarith [le_abs_self K1, abs_nonneg Kr, abs_nonneg K2, abs_nonneg KO])
  have hK2' : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_t2 y‖ ≤
      |Kr| + |K1| + |K2| + |KO| := fun i hi y =>
    (hK2 i hi y).trans (by linarith [le_abs_self K2, abs_nonneg Kr, abs_nonneg K1, abs_nonneg KO])
  have hKO' : ∀ i : ℕ, i ≤ 3 → ∀ y : Pos,
      ‖iteratedFDeriv ℝ i (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) y‖ ≤
        |Kr| + |K1| + |K2| + |KO| := fun i hi y =>
    (hKO i hi y).trans (by linarith [le_abs_self KO, abs_nonneg Kr, abs_nonneg K1, abs_nonneg K2])
  obtain ⟨C₃, hC₃⟩ := mx_ln_base (|Kr| + |K1| + |K2| + |KO|) mx_r mx_t1 mx_t2
    (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) mx_r_contDiff mx_t1_contDiff mx_t2_contDiff
    mx_O_contDiff hKr' hK1' hK2' hKO'
  refine ⟨27 * |C₃|, fun U hh B' s2 x v hU hB hhB hs m hm => ?_⟩
  by_cases hS : U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
      -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B'
  · rw [if_pos hS, mul_one]
    obtain ⟨hv1, hv2, hp, hσ1, hσ2⟩ := hS
    have hB_hh : B' ≤ hh := by linarith
    have hh0 : 0 < hh := by linarith
    have hvne : v ≠ 0 := by
      intro h
      rw [h, norm_zero] at hv1
      linarith
    have hxR : ‖x‖ ≤ 3 * hh := by
      have hxdec : x = mx_p x v + mx_sig x v • mx_N v := by simp [mx_p]
      have hxn : ‖x‖ ≤ ‖mx_p x v‖ + |mx_sig x v| := by
        calc ‖x‖ = ‖mx_p x v + mx_sig x v • mx_N v‖ := by rw [← hxdec]
          _ ≤ ‖mx_p x v‖ + ‖mx_sig x v • mx_N v‖ := norm_add_le _ _
          _ = ‖mx_p x v‖ + |mx_sig x v| := by
              rw [norm_smul, mx_N_norm hvne, mul_one, Real.norm_eq_abs]
      have habs : |mx_sig x v| ≤ 2 * hh := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have hpOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_p x y) {w : Pos | w ≠ 0} :=
      fun w hw => (mx_p_contDiffAt x hw).contDiffWithinAt
    have hsOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_sig x y) {w : Pos | w ≠ 0} :=
      fun w hw => (mx_sig_contDiffAt x hw).contDiffWithinAt
    have hFA : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_r (‖y‖ ^ 2 / U ^ 2)) {w : Pos | w ≠ 0} :=
      (mx_r_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)).contDiffOn
    have hFB : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_h (‖B'⁻¹ • mx_p x y‖ ^ 2 / 50 ^ 2))
        {w : Pos | w ≠ 0} :=
      mx_O_contDiff.comp_contDiffOn (hpOn.const_smul B'⁻¹)
    have hFC : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_t1 (mx_sig x y / hh)) {w : Pos | w ≠ 0} :=
      mx_t1_contDiff.comp_contDiffOn (hsOn.div_const hh)
    have hFD : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => mx_t2 (mx_sig x y / B')) {w : Pos | w ≠ 0} :=
      mx_t2_contDiff.comp_contDiffOn (hsOn.div_const B')
    have hFs := ((hFA.mul hFB).mul hFC).mul hFD
    have hFa : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => mx_r (‖y‖ ^ 2 / U ^ 2) *
        mx_h (‖B'⁻¹ • mx_p x y‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x y / hh) *
        mx_t2 (mx_sig x y / B')) v :=
      hFs.contDiffAt (isOpen_ne.mem_nhds hvne)
    have hgeq : (fun v' : Pos => mx_ga U hh B' s2 x v') = fun v' : Pos =>
        (-(s2 / U)) • (mx_r (‖v'‖ ^ 2 / U ^ 2) * mx_h (‖B'⁻¹ • mx_p x v'‖ ^ 2 / 50 ^ 2) *
          mx_t1 (mx_sig x v' / hh) * mx_t2 (mx_sig x v' / B')) := by
      funext v'
      simp only [mx_ga, smul_eq_mul]
      rw [mx_O_eq hB]
      ring
    rw [hgeq, mx_smul_norm hFa, abs_neg, abs_of_nonneg (div_nonneg hs hU.le)]
    have hl3 := hC₃ U B' hh (3 * hh) hU hB hB_hh (by linarith) x v hxR hv1 hv2 m hm
    beta_reduce at hl3
    have hX0 : 0 ≤ 3 * hh / (B' * U) := div_nonneg (by linarith) (mul_pos hB hU).le
    have hX : (3 * hh / (B' * U)) ^ m ≤ 27 * ((hh / B') / U) ^ m := by
      have e : 3 * hh / (B' * U) = 3 * ((hh / B') / U) := by
        field_simp
      rw [e, mul_pow]
      have h3 : (3 : ℝ) ^ m ≤ 27 := by
        interval_cases m <;> norm_num
      have : 0 ≤ ((hh / B') / U) ^ m :=
        pow_nonneg (div_nonneg (div_nonneg hh0.le hB.le) hU.le) m
      nlinarith
    have hl3' : ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_r (‖v'‖ ^ 2 / U ^ 2) *
        mx_h (‖B'⁻¹ • mx_p x v'‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x v' / hh) *
        mx_t2 (mx_sig x v' / B')) v‖ ≤ |C₃| * (3 * hh / (B' * U)) ^ m :=
      hl3.trans (mul_le_mul_of_nonneg_right (le_abs_self C₃) (pow_nonneg hX0 m))
    calc (s2 / U) * ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_r (‖v'‖ ^ 2 / U ^ 2) *
          mx_h (‖B'⁻¹ • mx_p x v'‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x v' / hh) *
          mx_t2 (mx_sig x v' / B')) v‖
        ≤ (s2 / U) * (|C₃| * (27 * ((hh / B') / U) ^ m)) :=
          mul_le_mul_of_nonneg_left (hl3'.trans (mul_le_mul_of_nonneg_left hX (abs_nonneg _)))
            (div_nonneg hs hU.le)
      _ = 27 * |C₃| * (s2 / U) * ((hh / B') / U) ^ m := by ring
  · rw [if_neg hS, mul_zero]
    rw [mx_iter_norm_zero (f := fun w : Pos => mx_ga U hh B' s2 x w)
      (mx_ga_nS_zero hU hB hhB hs hS) m]

end ChaosF.Proofs
