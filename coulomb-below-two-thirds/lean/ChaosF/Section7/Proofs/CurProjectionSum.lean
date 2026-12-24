module
public import ChaosF.Section7.Proofs.CurProjectionKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ChaosF.Setting.Scales

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Classical
open scoped ENNReal
/-- The time-integrated centring subtraction costs at most the uniform bound
per pair times N² q h, for every subset of labels. -/
lemma cur_projection_integral {N : ℕ} (S : Finset (Fin N)) (a b q H A : ℝ)
    (hab : a ≤ b) (hh : b-a ≤ H) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (U V : Fin N → Fin N → ℝ → ℝ)
    (hU : ∀ i j, ContinuousOn (U i j) (Icc a b))
    (hV : ∀ i j, ContinuousOn (V i j) (Icc a b))
    (hUV : ∀ i j t, t ∈ Icc a b → |U i j t-V i j t| ≤ A) :
    |(∫ t in a..b,q*∑ i∈S,∑ j∈S.filter (fun j=>i<j),U i j t) -
      ∑ i∈S,∑ j∈S.filter (fun j=>i<j),q*∫ t in a..b,V i j t| ≤
      q*(N:ℝ)^2*A*H := by
  classical
  let W := fun (i j : Fin N) (t : ℝ) => U i j t - V i j t
  have hUi (i j : Fin N) : IntervalIntegrable (U i j) volume a b := (hU i j).intervalIntegrable_of_Icc hab
  have hVi (i j : Fin N) : IntervalIntegrable (V i j) volume a b := (hV i j).intervalIntegrable_of_Icc hab
  have hWi (i j : Fin N) : IntervalIntegrable (W i j) volume a b := (hUi i j).sub (hVi i j)
  have hUrow (i : Fin N) : IntervalIntegrable (fun t => ∑ j∈S.filter (fun j=>i<j),U i j t) volume a b := by
    rw [show (fun t => ∑ j∈S.filter (fun j=>i<j), U i j t) = ∑ j∈S.filter (fun j=>i<j), U i j by
      funext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum (S.filter (fun j=>i<j)) fun j _ => hUi i j
  have hEq :
      (∫ t in a..b,q*∑ i∈S,∑ j∈S.filter (fun j=>i<j),U i j t) -
      ∑ i∈S,∑ j∈S.filter (fun j=>i<j),q*∫ t in a..b,V i j t =
      ∑ i∈S,∑ j∈S.filter (fun j=>i<j),q*∫ t in a..b,W i j t := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun i _ => hUrow i)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hUi _ j)]
    simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib,← mul_sub,
      ← intervalIntegral.integral_sub (hUi _ _) (hVi _ _)]
    rfl
  rw [hEq]
  have hbound (i j : Fin N) : |∫ t in a..b,W i j t| ≤ A*H := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f:=W i j) (a:=a) (b:=b) (C:=A)
      (fun t ht => by
        rw [uIoc_of_le hab] at ht
        simpa [W,Real.norm_eq_abs] using hUV i j t ⟨ht.1.le,ht.2⟩)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hh hA)
  have hH : 0 ≤ H := (sub_nonneg.mpr hab).trans hh
  have hc (i : Fin N) : ((S.filter fun j=>i<j).card:ℝ) ≤ N := by
    exact_mod_cast ((Finset.card_filter_le S (fun j=>i<j)).trans (Finset.card_le_univ S) |>.trans_eq (Fintype.card_fin N))
  have hs : (S.card:ℝ) ≤ N := by exact_mod_cast ((Finset.card_le_univ S).trans_eq (Fintype.card_fin N))
  calc
    _ ≤ ∑ i∈S, |∑ j∈S.filter (fun j=>i<j),q*∫ t in a..b,W i j t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈S, ∑ j∈S.filter (fun j=>i<j), |q*∫ t in a..b,W i j t| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈S, ∑ _j∈S.filter (fun j=>i<j),q*(A*H) := by
      apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (hbound i j) hq
    _ ≤ ∑ _i∈S, (N:ℝ)*(q*(A*H)) := by
      apply Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc i) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      calc
        _ ≤ (N:ℝ)*((N:ℝ)*(q*(A*H))) := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by ring


lemma cur_rho_small (N : ℕ) (hN : 2 ≤ N) : (N:ℝ)*scRho N^2 ≤ 1 := by
  have hn : 0 < (N:ℝ) := by positivity
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  unfold scRho powScale
  calc
    _ = (N:ℝ)*(N:ℝ)^(((-565751:ℤ):ℝ)*eta*2) := by
      rw [Real.rpow_mul hn.le (((-565751:ℤ):ℝ)*eta) 2,Real.rpow_two]
    _ = (N:ℝ)^(1+((-565751:ℤ):ℝ)*eta*2) := by
      rw [Real.rpow_add hn,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])

end ChaosF.Proofs
