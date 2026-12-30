module

public import RieszChaos.ProofsB.Mid.MidN9Budget

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Compact uniformity does not assume continuity of the shell
exponent d(z). Choose one fixed d₀ below 1/2, using at most an
arbitrarily small N^η in the radial factor. The proof uses precisely
the uniform polynomial lower bound in ShellMidScaleData. -/
theorem mid_uniform_exponent_loss {K : Set ℝ} {sc : ℝ → MidScales}
    (h : ShellMidScaleData K sc) {α : ℝ} (hα : α  ≤  2)
    (hdα : ∀ z∈K,(sc z).d  ≤  2-α) {η : ℝ} (hη : 0<η) :
    ∃ d₀ : ℝ,0 ≤ d₀ ∧ d₀<1/2 ∧ d₀ ≤ 2-α ∧
      ∀ᶠ N : ℕ in atTop,∀ z∈K,
      (sc z).r N^d₀  ≤  (N:ℝ)^η*(sc z).r N^(sc z).d := by
  obtain ⟨C,HC⟩ := h.uniform_power_lower
  let A := max C 1
  have hA : 0<A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := min (η/A) (1/4)
  have hε : 0<ε := lt_min (div_pos hη hA) (by norm_num)
  have hε' : ε ≤ 1/4 := min_le_right _ _
  have hAε : A*ε ≤ η := by
    exact (mul_le_mul_of_nonneg_left (min_le_left (η/A) (1/4)) hA.le).trans_eq (by field_simp)
  let d₀ := min (2-α) (1/2-ε)
  have hd₀ : 0 ≤ d₀ := le_min (by linarith) (by linarith)
  have hd₀half : d₀<1/2 := (min_le_right _ _).trans_lt (by linarith)
  have hd₀α : d₀ ≤ 2-α := min_le_left _ _
  refine ⟨d₀,hd₀,hd₀half,hd₀α,?_⟩
  obtain ⟨Ch,hCh,Hh⟩ := h.h_little
  have hlim : Tendsto (fun N : ℕ=>Ch*(N:ℝ)^(-h.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop h.delta_pos).comp tendsto_natCast_atTop_atTop))
  have hhs : ∀ᶠ N : ℕ in atTop,Ch*(N:ℝ)^(-h.delta) ≤ 1 := (hlim.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h=>h.le)
  filter_upwards [HC,Hh,hhs,h.r_le_h,h.positive_lengths,eventually_ge_atTop (1:ℕ)] with N hc hh hhs hrle hp hN z hz
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ)<N := by linarith
  have hr : 0<(sc z).r N := (hp z hz).1
  have hr1 : (sc z).r N ≤ 1 := (hrle z hz).trans ((hh z hz).trans (by simpa using hhs))
  have hrlow : (N:ℝ)^(-A) ≤ (sc z).r N :=
    (Real.rpow_le_rpow_of_exponent_le hn (by unfold A; linarith [le_max_left C (1:ℝ)])).trans (hc z hz).1
  have hdif : (sc z).d-d₀ ≤ ε := by
    unfold d₀
    rcases le_total (2-α) (1/2-ε) with H|H
    · rw [min_eq_left H]; linarith [hdα z hz]
    · rw [min_eq_right H]; linarith [h.d_lt_half z hz]
  have hfactor : (sc z).r N^(d₀-(sc z).d) ≤ (N:ℝ)^η := by
    by_cases hd : (sc z).d ≤ d₀
    · exact (Real.rpow_le_one hr.le hr1 (by linarith)).trans
        (Real.one_le_rpow hn hη.le)
    · have hneg : d₀-(sc z).d ≤ 0 := by linarith
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hrlow hneg).trans ?_
      rw [←Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith [mul_le_mul_of_nonneg_left hdif hA.le])
  rw [show d₀=(d₀-(sc z).d)+(sc z).d by ring,Real.rpow_add hr]
  exact mul_le_mul_of_nonneg_right hfactor (by positivity)

end RieszChaos.ProofsB
