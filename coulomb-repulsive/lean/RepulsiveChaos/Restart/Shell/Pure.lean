module
public import RepulsiveChaos.Restart.Shell.Defs

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Deleting labels from a pair sum changes it by the rows of the deleted labels (VT9). -/
theorem deletion_robustness {N : ℕ} (X : Fin N → Fin N → ℝ) (S₀ S : Finset (Fin N)) (hS : S ⊆ S₀) :
    |(∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => i ≠ j), X i j) - ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), X i j| ≤
      ∑ i ∈ S₀ \ S, ∑ j ∈ S₀, (|X i j| + |X j i|) := by
  classical
  set g : Fin N → Fin N → ℝ := fun i j => if i ≠ j then X i j else 0 with hg
  have hF : ∀ T : Finset (Fin N), (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i ≠ j), X i j) =
      ∑ i ∈ T, ∑ j ∈ T, g i j := by
    intro T
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hF, hF]
  set D := S₀ \ S with hD
  have hsplit1 : ∀ i, ∑ j ∈ S₀, g i j = ∑ j ∈ S, g i j + ∑ j ∈ D, g i j := by
    intro i
    rw [hD, ← Finset.sum_sdiff hS]
    ring
  have hsplit2 : ∑ i ∈ S₀, ∑ j ∈ S₀, g i j = ∑ i ∈ S, ∑ j ∈ S, g i j +
      (∑ i ∈ S, ∑ j ∈ D, g i j + ∑ i ∈ D, ∑ j ∈ S₀, g i j) := by
    rw [← Finset.sum_sdiff hS (f := fun i => ∑ j ∈ S₀, g i j)]
    simp only [hsplit1, Finset.sum_add_distrib]
    rw [hD]
    ring
  rw [hsplit2]
  have hdiff : (∑ i ∈ S, ∑ j ∈ S, g i j + (∑ i ∈ S, ∑ j ∈ D, g i j + ∑ i ∈ D, ∑ j ∈ S₀, g i j)) -
      ∑ i ∈ S, ∑ j ∈ S, g i j = (∑ i ∈ S, ∑ j ∈ D, g i j + ∑ i ∈ D, ∑ j ∈ S₀, g i j) := by ring
  rw [add_sub_cancel_left]
  have hgX : ∀ i j, |g i j| ≤ |X i j| := by
    intro i j
    simp only [hg]
    split_ifs <;> simp
  have hA : |∑ i ∈ S, ∑ j ∈ D, g i j| ≤ ∑ i ∈ D, ∑ j ∈ S₀, |X j i| := by
    calc |∑ i ∈ S, ∑ j ∈ D, g i j| ≤ ∑ i ∈ S, ∑ j ∈ D, |g i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ j ∈ D, ∑ i ∈ S, |g i j| := Finset.sum_comm
      _ ≤ ∑ j ∈ D, ∑ i ∈ S₀, |X i j| := Finset.sum_le_sum fun j _ =>
          (Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => abs_nonneg _)).trans
            (Finset.sum_le_sum fun i _ => hgX i j)
      _ = ∑ i ∈ D, ∑ j ∈ S₀, |X j i| := rfl
  have hB : |∑ i ∈ D, ∑ j ∈ S₀, g i j| ≤ ∑ i ∈ D, ∑ j ∈ S₀, |X i j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hgX i j)
  refine (abs_add_le _ _).trans ((add_le_add hA hB).trans (le_of_eq ?_))
  simp only [Finset.sum_add_distrib]
  rw [add_comm]

/-- A random subset carries at least half of the norm of a sum (VT4). -/
theorem half_sum_dominates {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] (a : ι → E) :
    (2:ℝ)^(Fintype.card ι) ≤
      2*((Finset.univ.filter (fun T : Finset ι => ‖∑ k, a k‖/2 ≤ ‖∑ k ∈ T, a k‖)).card : ℝ) := by
  classical
  set F := Finset.univ.filter (fun T : Finset ι => ‖∑ k, a k‖/2 ≤ ‖∑ k ∈ T, a k‖) with hF
  have hcover : (Finset.univ : Finset (Finset ι)) ⊆ F ∪ F.image (fun T => (Finset.univ : Finset ι) \ T) := by
    intro T _
    by_cases h : ‖∑ k, a k‖/2 ≤ ‖∑ k ∈ T, a k‖
    · exact Finset.mem_union_left _ (by simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]; exact h)
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨Finset.univ \ T, ?_, by simp⟩
      have hsum : ∑ k ∈ (Finset.univ : Finset ι) \ T, a k + ∑ k ∈ T, a k = ∑ k, a k :=
        Finset.sum_sdiff (Finset.subset_univ T)
      have htri : ‖∑ k, a k‖ ≤ ‖∑ k ∈ T, a k‖ + ‖∑ k ∈ (Finset.univ : Finset ι) \ T, a k‖ := by
        rw [← hsum, add_comm]; exact norm_add_le _ _
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith [not_le.1 h]
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le F (F.image (fun T => (Finset.univ : Finset ι) \ T))
  have h3 := Finset.card_image_le (s := F) (f := fun T => (Finset.univ : Finset ι) \ T)
  rw [Finset.card_univ, Fintype.card_finset] at h1
  have h4 : (2:ℝ)^Fintype.card ι ≤ (F.card:ℝ) + (F.card:ℝ) := by
    exact_mod_cast (h1.trans (h2.trans (Nat.add_le_add_left h3 _)))
  linarith

/-- `logScale N ≥ 1` for `N ≥ 2`. -/
theorem logScale_ge_one' {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  unfold logScale
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hN' : (4:ℝ) ≤ 2 * (N:ℝ) := by
    have : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    linarith
  have := Real.log_le_log (by norm_num) hN'
  have := Real.log_two_gt_d9
  linarith

/-- Bookkeeping of the deletion budget (RT7). -/
theorem retained_list_bookkeeping (Cm Cvt Cstep Ccomp : ℝ) (K Kstep : ℕ) (hCm : 0 ≤ Cm) (hCvt : 0 ≤ Cvt)
    (hCstep : 0 ≤ Cstep) (hCcomp : 0 ≤ Ccomp) :
    ∃ Cdel : ℝ, 0 < Cdel ∧ ∃ Kdel : ℕ, ∀ (δ : ℝ) (N m : ℕ), 2 ≤ N → (m:ℝ) ≤ Cm*logScale N →
      (m:ℝ)*(Cvt*logScale N^K*likelihoodScale δ N) +
          Ccomp*logScale N*(Cstep*logScale N^Kstep*likelihoodScale δ N) ≤
        Cdel*logScale N^Kdel*likelihoodScale δ N := by
  refine ⟨Cm*Cvt + Ccomp*Cstep + 1, by positivity, max K Kstep + 1, fun δ N m hN hm => ?_⟩
  have hL1 : 1 ≤ logScale N := logScale_ge_one' hN
  have hL0 : 0 ≤ logScale N := by linarith
  have hθ : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
  have hpK : logScale N^(K+1) ≤ logScale N^(max K Kstep + 1) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hpKs : logScale N^(Kstep+1) ≤ logScale N^(max K Kstep + 1) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hP : 0 ≤ logScale N^(max K Kstep + 1) * likelihoodScale δ N := by positivity
  have t1 : (m:ℝ)*(Cvt*logScale N^K*likelihoodScale δ N) ≤
      (Cm*Cvt)*(logScale N^(K+1)*likelihoodScale δ N) := by
    have hc : 0 ≤ Cvt*logScale N^K*likelihoodScale δ N := by positivity
    calc (m:ℝ)*(Cvt*logScale N^K*likelihoodScale δ N)
        ≤ (Cm*logScale N)*(Cvt*logScale N^K*likelihoodScale δ N) :=
          mul_le_mul_of_nonneg_right hm hc
      _ = (Cm*Cvt)*(logScale N^(K+1)*likelihoodScale δ N) := by ring
  have t2 : Ccomp*logScale N*(Cstep*logScale N^Kstep*likelihoodScale δ N) =
      (Ccomp*Cstep)*(logScale N^(Kstep+1)*likelihoodScale δ N) := by ring
  have u1 : (Cm*Cvt)*(logScale N^(K+1)*likelihoodScale δ N) ≤
      (Cm*Cvt)*(logScale N^(max K Kstep + 1)*likelihoodScale δ N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpK hθ) (by positivity)
  have u2 : (Ccomp*Cstep)*(logScale N^(Kstep+1)*likelihoodScale δ N) ≤
      (Ccomp*Cstep)*(logScale N^(max K Kstep + 1)*likelihoodScale δ N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpKs hθ) (by positivity)
  rw [t2]
  calc (m:ℝ)*(Cvt*logScale N^K*likelihoodScale δ N) +
        (Ccomp*Cstep)*(logScale N^(Kstep+1)*likelihoodScale δ N)
      ≤ (Cm*Cvt)*(logScale N^(max K Kstep + 1)*likelihoodScale δ N) +
        (Ccomp*Cstep)*(logScale N^(max K Kstep + 1)*likelihoodScale δ N) := by linarith
    _ ≤ (Cm*Cvt + Ccomp*Cstep + 1)*logScale N^(max K Kstep + 1)*likelihoodScale δ N := by
        nlinarith

end RepulsiveChaos
