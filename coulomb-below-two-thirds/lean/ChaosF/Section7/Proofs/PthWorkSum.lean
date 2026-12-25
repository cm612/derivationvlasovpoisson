module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Filter Finset

/-- An almost-everywhere choice of one nonnegative shell majorant can be integrated
by summing all shell and direction contributions. -/
theorem pth_work_sum (a b K : ℝ) (hab : a ≤ b) (hK : 0 ≤ K)
    (s : Finset ℝ) (hz : ∀ z ∈ s, 0 < z) (w : Bool → ℝ) (hw : ∀ i, 0 < w i)
    (D : ℝ → Bool → ℝ) (hD : ∀ z ∈ s, ∀ i, 0 ≤ D z i)
    (G : ℝ → Bool → ℝ → ℝ)
    (hG : ∀ z ∈ s, ∀ i, IntervalIntegrable (G z i) volume a b ∧
      (∀ t ∈ Icc a b, 0 ≤ G z i t) ∧ (∫ t in a..b, G z i t) ≤ 28*z/w i)
    (f g : ℝ → ℝ) (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (he : ∀ᵐ t ∂volume.restrict (Ioc a b), f t = g t ∨
      ∃ z ∈ s, ∃ i, |f t - g t| ≤ K*(w i/z)*D z i*G z i t) :
    |(∫ t in Icc a b, f t) - ∫ t in Icc a b, g t| ≤ 28*K * ∑ z ∈ s, ∑ i : Bool, D z i := by
  let J := Ioc a b
  let C := fun z i => K * (w i / z) * D z i
  let A := fun z i t => C z i * G z i t
  let B := fun t => ∑ z ∈ s, ∑ i : Bool, A z i t
  have hC (z : ℝ) (h : z ∈ s) (i : Bool) : 0 ≤ C z i :=
    mul_nonneg (mul_nonneg hK (div_nonneg (hw i).le (hz z h).le)) (hD z h i)
  have hA (z : ℝ) (h : z ∈ s) (i : Bool) (t : ℝ) (ht : t ∈ J) : 0 ≤ A z i t :=
    mul_nonneg (hC z h i) ((hG z h i).2.1 t (Ioc_subset_Icc_self ht))
  have hAi (z : ℝ) (h : z ∈ s) (i : Bool) : IntegrableOn (A z i) J volume :=
    (hG z h i).1.1.const_mul (C z i)
  have hrow (z : ℝ) (h : z ∈ s) : IntegrableOn (fun t => ∑ i : Bool, A z i t) J volume :=
    integrable_finsetSum Finset.univ (fun i _ => hAi z h i)
  have hBi : IntegrableOn B J volume := integrable_finsetSum s hrow
  have habs : ∀ᵐ t ∂volume.restrict J, |f t - g t| ≤ B t := by
    filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with t ht hJ
    rcases ht with heq | ⟨z, hzs, i, hi⟩
    · rw [heq, sub_self, abs_zero]
      exact Finset.sum_nonneg fun z hz' => Finset.sum_nonneg fun i _ => hA z hz' i t hJ
    · exact hi.trans ((Finset.single_le_sum (f := fun j : Bool => A z j t)
        (fun j _ => hA z hzs j t hJ) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun y => ∑ j : Bool, A y j t)
          (fun y hy => Finset.sum_nonneg fun j _ => hA y hy j t hJ) hzs))
  have heint (z : ℝ) (h : z ∈ s) (i : Bool) :
      (∫ t in J, A z i t) ≤ 28*K*D z i := by
    have hi : (∫ t in J, G z i t) ≤ 28*z/w i := by
      simpa only [intervalIntegral.integral_of_le hab, J] using (hG z h i).2.2
    unfold A
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hi (hC z h i)).trans_eq ?_
    dsimp [C]
    field_simp [(hz z h).ne', (hw i).ne']
    <;> ring
  have hBsum : (∫ t in J, B t) ≤ 28*K * ∑ z ∈ s, ∑ i : Bool, D z i := by
    unfold B
    rw [integral_finsetSum s hrow]
    calc
      _ ≤ ∑ z ∈ s, ∑ i : Bool, 28 * K * D z i := by
        apply Finset.sum_le_sum
        intro z hz'
        rw [integral_finsetSum Finset.univ (fun i _ => hAi z hz' i)]
        exact Finset.sum_le_sum fun i _ => heint z hz' i
      _ = _ := by simp only [Finset.mul_sum]
  have hfi := hf.mono_set Ioc_subset_Icc_self
  have hgi := hg.mono_set Ioc_subset_Icc_self
  simp only [integral_Icc_eq_integral_Ioc]
  change |(∫ t in J, f t) - ∫ t in J, g t| ≤ _
  rw [← integral_sub hfi hgi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (fun t => f t - g t)).trans ?_
  exact (integral_mono_ae (hfi.sub hgi).norm hBi
    (habs.mono fun t ht => by simpa only [Real.norm_eq_abs, Pi.sub_apply] using ht)).trans hBsum

end ChaosF.Proofs
