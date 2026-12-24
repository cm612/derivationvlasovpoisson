module
public import ChaosF.Section5.Proofs.MidShellBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

/-- Dyadic time endpoints, with first lag [0,h] and final endpoint R. -/
noncomputable def midLagEnd (h R : ℝ) : ℕ → ℝ
  | 0=>0
  | k+1=>min R (h*(2:ℝ)^k)

lemma midLagEnd_admissible (h R : ℝ) (hh : 0<h) (hhR : h≤R) (K : ℕ)
    (hbefore : ∀ k<K,h*(2:ℝ)^k<R) (i : ℕ) (hi : i<K+1) :
    (midLagEnd h R i=0 ∧ midLagEnd h R (i+1)=h) ∨
      (h≤midLagEnd h R i ∧ midLagEnd h R i<midLagEnd h R (i+1) ∧
        midLagEnd h R (i+1)≤2*midLagEnd h R i ∧ midLagEnd h R (i+1)≤R) := by
  cases i with
  | zero => left; simp [midLagEnd,min_eq_right hhR]
  | succ k =>
    have hk : k<K := by omega
    have hlt := hbefore k hk
    rw [show midLagEnd h R (k+1)=h*(2:ℝ)^k by simp [midLagEnd,min_eq_right hlt.le]]
    right
    simp only [midLagEnd,pow_succ]
    refine ⟨?_,lt_min hlt ?_,?_,min_le_left _ _⟩
    · exact le_mul_of_one_le_right hh.le (one_le_pow₀ (by norm_num))
    · have hp : 0<h*(2:ℝ)^k := by positivity
      nlinarith
    · exact (min_le_right _ _).trans_eq (by ring)

lemma midLagEnd_mem (h R : ℝ) (hh : 0<h) (hhR : h≤R) (i : ℕ) :
    midLagEnd h R i∈Icc 0 R := by
  cases i with
  | zero => exact ⟨le_rfl,hh.le.trans hhR⟩
  | succ k => exact ⟨le_min (hh.le.trans hhR) (by positivity),min_le_left _ _⟩

theorem midLag_integral_sum (h R : ℝ) (hh : 0<h) (hhR : h≤R) (K : ℕ)
    (hend : R≤h*(2:ℝ)^K) (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 R)) :
    (∑ i ∈ Finset.range (K+1),∫ u in midLagEnd h R i..midLagEnd h R (i+1),F u) =
      ∫ u in (0:ℝ)..R,F u := by
  rw [intervalIntegral.sum_integral_adjacent_intervals]
  · simp [midLagEnd,min_eq_left hend]
  · intro i hi
    have h₁ := midLagEnd_mem h R hh hhR i
    have h₂ := midLagEnd_mem h R hh hhR (i+1)
    apply ContinuousOn.intervalIntegrable
    exact hF.mono (uIcc_subset_Icc h₁ h₂)

/-- The exact finite telescoping identity for radial dyadic shells. -/
theorem mid_shell_telescoping (χ : ℝ → ℝ) (K : Pos → Pos) (R : ℝ) (hR : 0<R)
    (J : ℕ) (x : Pos) :
    (∑ j ∈ Finset.range J,(χ (‖x‖/(R/(2:ℝ)^j))-χ (2*‖x‖/(R/(2:ℝ)^j))) • K x) +
      radialForce χ K (R/(2:ℝ)^J) x = radialForce χ K R x := by
  induction J with
  | zero => simp [radialForce]
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hRj : R/(2:ℝ)^J>0 := by positivity
    have he : 2*‖x‖/(R/(2:ℝ)^J)=‖x‖/(R/(2:ℝ)^(J+1)) := by
      rw [pow_succ]; field_simp
    rw [he]
    unfold radialForce at ih ⊢
    rw [sub_smul]
    calc
      _ = (∑ j ∈ Finset.range J,(χ (‖x‖/(R/(2:ℝ)^j))-χ (2*‖x‖/(R/(2:ℝ)^j))) • K x) + χ (‖x‖/(R/(2:ℝ)^J)) • K x := by abel
      _ = _ := ih

end ChaosF.Proofs
