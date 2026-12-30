module

public import RieszChaos.ProofsB.Mid.MidJointObservable
public import RieszChaos.Estimates.MidDefs

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- First source in the N9 choice, the shell B second norm. -/
noncomputable def midSourceB (sc : MidScales) (N : ℕ) : ℝ :=
  sc.r N^(-(1:ℝ)/2+sc.d)

/-- Second source in the N9 choice, the dominant term of ||T||₂. -/
noncomputable def midSourceT (sc : MidScales) (N : ℕ) : ℝ :=
  (N:ℝ)^(-(1:ℝ)/2)*midG sc N*sc.c N^(-(1:ℝ)/2+sc.d)

/-- If the B source is larger, use the separate truncation. The
additional sqrt(h)r^d term is included in the actual T norm. -/
noncomputable def midChosenSource (sc : MidScales) (N : ℕ) : ℝ :=
  if midSourceB sc N ≤ midSourceT sc N then midSourceB sc N
  else midSourceT sc N+Real.sqrt (sc.h N)*sc.r N^sc.d

/-- Compact-uniform N9 budget: no loss from choosing the smaller
source, including the extra first term in the T row. The same strict
power δ from the given scale data suffices. -/
theorem mid_uniform_cutoff_budget {K : Set ℝ} {sc : ℝ→MidScales}
    (h : ShellMidScaleData K sc) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,
      0 ≤ midU (sc z) N ∧ midU (sc z) N ≤ C*(N:ℝ)^(-h.delta)*(sc z).H N ∧
      0 ≤ midChosenSource (sc z) N ∧
      (sc z).L N*midChosenSource (sc z) N ≤ C*(N:ℝ)^(-h.delta) := by
  obtain ⟨Ch,hCh,Hh⟩ := h.h_little
  obtain ⟨CL,hCL,HL⟩ := h.L_little_h
  obtain ⟨C0,hC0,H0⟩ := h.mid0_second
  obtain ⟨CU,hCU,HU⟩ := h.mid2_first
  let C := CU+C0+CL*Ch*Real.sqrt Ch*max Ch 1
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [Hh,HL,H0,HU,h.positive_lengths,h.r_le_h,h.H_ge_one,eventually_ge_atTop (1:ℕ)] with N hh hL h0 hU hpos hrle hH hN z hz
  obtain ⟨hr,hhs,hc,hB,hLs,he,hν⟩ := hpos z hz
  have hd := h.d_nonneg z hz
  have hd' := h.d_lt_half z hz
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : (0:ℝ)<N := by linarith
  have hpow : 0<(N:ℝ)^(-h.delta) := Real.rpow_pos_of_pos (by linarith) _
  have hpow1 : (N:ℝ)^(-h.delta) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [h.delta_pos])
  have hh' : (sc z).h N ≤ Ch := by
    have H := hh z hz
    simp only [mul_one] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hpow1 hCh).trans_eq (mul_one _))
  have hhL : (sc z).L N ≤ CL*Ch*(N:ℝ)^(-h.delta) := by
    have H := hL z hz
    exact H.trans ((mul_le_mul_of_nonneg_left hh' (by positivity)).trans_eq (by ring))
  have hrd : (sc z).r N^(sc z).d ≤ max Ch 1 := by
    have hmax : (1:ℝ) ≤ max Ch 1 := le_max_right _ _
    have hrmax : (sc z).r N ≤ max Ch 1 := (hrle z hz).trans (hh'.trans (le_max_left _ _))
    refine (Real.rpow_le_rpow hr.le hrmax hd).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hmax (by linarith)).trans_eq (Real.rpow_one _)
  have hsqr : Real.sqrt ((sc z).h N) ≤ Real.sqrt Ch := Real.sqrt_le_sqrt hh'
  have hsmall : (sc z).L N*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) ≤
      CL*Ch*Real.sqrt Ch*max Ch 1*(N:ℝ)^(-h.delta) := by
    exact (mul_le_mul hhL (mul_le_mul hsqr hrd (by positivity) (Real.sqrt_nonneg _))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hSource : 0 ≤ midChosenSource (sc z) N := by
    unfold midChosenSource midSourceB midSourceT midG
    split_ifs <;> positivity
  have hsel : (sc z).L N*midChosenSource (sc z) N ≤
      mid0Second (sc z) N+(sc z).L N*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
    unfold midChosenSource
    by_cases hb:midSourceB (sc z) N ≤ midSourceT (sc z) N
    · rw [if_pos hb]
      have heq : mid0Second (sc z) N=(sc z).L N*midSourceB (sc z) N := by
        unfold mid0Second
        exact congrArg ((sc z).L N*·) (min_eq_left hb)
      rw [heq]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg hb]
      have heq : mid0Second (sc z) N=(sc z).L N*midSourceT (sc z) N := by
        unfold mid0Second
        exact congrArg ((sc z).L N*·) (min_eq_right (le_of_not_ge hb))
      rw [heq,mul_add]
  have hU0 : 0 ≤ midU (sc z) N := by simp only [midU,midG,midC2,midM2,midM1,midD]; positivity
  have hUle : midU (sc z) N ≤ mid2First (sc z) N := by
    unfold mid2First
    have h1 : 0 ≤ ((sc z).L N/(sc z).h N)*midG (sc z) N*(sc z).B N^(1+(sc z).d) := by unfold midG; positivity
    have h2 : 0 ≤ (N:ℝ)*(sc z).e N^(1+(sc z).d)*midM1 (sc z) N*
      (midC2 (sc z) N/Real.sqrt (N:ℝ)+midX (sc z) N) := by unfold midM1 midD midC2 midX; positivity
    linarith
  refine ⟨hU0,(hUle.trans (hU z hz)).trans ?_,hSource,hsel.trans ?_⟩
  · have hCH : 0 ≤ (sc z).H N := by
      linarith [hH z hz]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C; linarith [mul_nonneg (mul_nonneg (mul_nonneg hCL hCh) (Real.sqrt_nonneg Ch)) (le_trans zero_le_one (le_max_right Ch 1))] : CU ≤ C) hpow.le) hCH
  · have H := h0 z hz
    simp only [mul_one] at H
    refine (add_le_add H hsmall).trans ?_
    unfold C
    nlinarith only [mul_nonneg hCU hpow.le]

end RieszChaos.ProofsB
