module
public import RieszChaos.ProofsB.Mid.MidUniformExponent
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter Set
/-- Uniform replacement of all positive powers of any polynomially
bounded length, not just r. The entire loss is N^η, for arbitrarily
small η independent of shell parameter. -/
theorem mid_uniform_all_exponent_strong {K : Set ℝ} {sc : ℝ→MidScales}
    (h : ShellMidScaleData K sc) {α : ℝ} (hα : α≤2)
    (hdα : ∀ z∈K,(sc z).d≤2-α) {η : ℝ} (hη : 0<η) :
    ∃ d₀ C : ℝ,0≤d₀ ∧ d₀<1/2 ∧ d₀≤2-α ∧ 1≤C ∧ (∀ z∈K,(sc z).d-d₀≤η) ∧
    (∀ᶠ N : ℕ in atTop,∀ z∈K,
      (N:ℝ)^(-C)≤(sc z).r N ∧ (N:ℝ)^(-C)≤(sc z).h N ∧ (N:ℝ)^(-C)≤(sc z).c N ∧
      (N:ℝ)^(-C)≤(sc z).B N ∧ (N:ℝ)^(-C)≤(sc z).L N ∧ (N:ℝ)^(-C)≤(sc z).e N ∧ (N:ℝ)^(-C)≤(sc z).nu N) ∧
    (∀ N : ℕ,1≤N→∀ z∈K,∀ x : ℝ,(N:ℝ)^(-C)≤x→x≤1→
      x^(d₀-(sc z).d)≤(N:ℝ)^η) := by
  obtain ⟨C,HC⟩ := h.uniform_power_lower
  let A := max C 1
  have hA : 0<A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := min (η/A) (1/4)
  have hε : 0<ε := lt_min (div_pos hη hA) (by norm_num)
  have hε' : ε≤1/4 := min_le_right _ _
  have hAε : A*ε≤η := (mul_le_mul_of_nonneg_left (min_le_left (η/A) (1/4)) hA.le).trans_eq (by field_simp)
  let d₀ := min (2-α) (1/2-ε)
  have hd₀ : 0≤d₀ := le_min (by linarith) (by linarith)
  have hd₀half : d₀<1/2 := (min_le_right _ _).trans_lt (by linarith)
  have hd₀α : d₀≤2-α := min_le_left _ _
  refine ⟨d₀,A,hd₀,hd₀half,hd₀α,le_max_right _ _,?_,?_,?_⟩
  · intro z hz
    have H : (sc z).d-d₀≤ε := by
      unfold d₀
      rcases le_total (2-α) (1/2-ε) with H|H
      · rw [min_eq_left H]; linarith [hdα z hz]
      · rw [min_eq_right H]; linarith [h.d_lt_half z hz]
    exact H.trans ((le_mul_of_one_le_left hε.le (le_max_right C (1:ℝ))).trans hAε)
  · filter_upwards [HC,eventually_ge_atTop 1] with N hN hN1 z hz
    have hn : (1:ℝ)≤N := by exact_mod_cast hN1
    have H : (N:ℝ)^(-A)≤(N:ℝ)^(-C) := Real.rpow_le_rpow_of_exponent_le hn (by unfold A; linarith [le_max_left C (1:ℝ)])
    obtain ⟨hr,hh,hc,hB,hL,he,hν⟩ := hN z hz
    exact ⟨H.trans hr,H.trans hh,H.trans hc,H.trans hB,H.trans hL,H.trans he,H.trans hν⟩
  · intro N hN z hz x hx hx1
    have hn : (1:ℝ)≤N := by exact_mod_cast hN
    have hn0 : 0<(N:ℝ) := by linarith
    have hx0 : 0<x := (Real.rpow_pos_of_pos hn0 _).trans_le hx
    have hdif : (sc z).d-d₀≤ε := by
      unfold d₀
      rcases le_total (2-α) (1/2-ε) with H|H
      · rw [min_eq_left H]; linarith [hdα z hz]
      · rw [min_eq_right H]; linarith [h.d_lt_half z hz]
    by_cases hd : (sc z).d≤d₀
    · exact (Real.rpow_le_one hx0.le hx1 (by linarith)).trans (Real.one_le_rpow hn hη.le)
    · have hneg : d₀-(sc z).d≤0 := by linarith
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hx hneg).trans ?_
      rw [←Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith [mul_le_mul_of_nonneg_left hdif hA.le])
end RieszChaos.ProofsB
