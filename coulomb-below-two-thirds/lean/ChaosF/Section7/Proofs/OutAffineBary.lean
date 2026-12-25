module

public import ChaosF.Section7.Proofs.OutAffineCut
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Barycentre motion under exterior acceleration -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- The total internal force vanishes by antisymmetry, including at coincidences. -/
lemma out_affine_bary_cancel {n : ℕ} (K : Pos → Pos)
    (hrad : ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x)
    (X : Fin n → Pos) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, K (X i - X j) = 0 := by
  classical
  obtain ⟨g, _, hK⟩ := hrad
  let P := fun i j : Fin n => K (X i - X j)
  have hzero (i : Fin n) : P i i = 0 := by simp [P, hK]
  have hodd (i j : Fin n) : P j i = -P i j := by
    dsimp only [P]
    rw [← neg_sub (X i) (X j), hK (-(X i - X j)), norm_neg, smul_neg, hK (X i - X j)]
  have hrow (i : Fin n) : ∑ j ∈ Finset.univ.erase i, P i j = ∑ j, P i j := by
    have he := Finset.sum_erase_add Finset.univ (P i) (Finset.mem_univ i)
    rwa [hzero, add_zero] at he
  change ∑ i, ∑ j ∈ Finset.univ.erase i, P i j = 0
  simp only [hrow]
  set S := ∑ i, ∑ j, P i j
  have hneg : S = -S := by
    calc
      S = ∑ i, ∑ j, P j i := Finset.sum_comm
      _ = -S := by
        dsimp only [S]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => hodd i j
  have hz : (2 : ℝ) • S = 0 := by
    calc
      _ = S + S := two_smul ℝ S
      _ = -S + S := congrArg (fun v => v + S) hneg
      _ = _ := neg_add_cancel _
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The barycentre stays within the interval length times the total exterior
impulse of its free flight from the left endpoint. -/
theorem out_affine_bary {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 0 < q) (K : Pos → Pos)
    (hrad : ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x)
    {a b : ℝ} (hab : a ≤ b) (X V F : ℝ → Fin n → Pos)
    (hd : ∀ i, ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
      HasDerivWithinAt (fun u => V u i)
        (q • ∑ j ∈ Finset.univ.erase i, K (X u i - X u j) + F u i) (Icc a b) u)
    (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc a b)) :
    ∀ t ∈ Icc a b,
      ‖((n : ℝ)⁻¹ • ∑ i, X t i) -
        (((n : ℝ)⁻¹ • ∑ i, X a i) + (t - a) • ((n : ℝ)⁻¹ • ∑ i, V a i))‖ ≤
        (b - a) * (∫ u in a..b, ∑ i, ‖F u i‖) := by
  let c := (n : ℝ)⁻¹
  let P := fun t => c • ∑ i, X t i
  let W := fun t => c • ∑ i, V t i
  let G := fun t => c • ∑ i, F t i
  let J := fun t => ∑ i, ‖F t i‖
  let I := ∫ u in a..b, J u
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hc0 : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hPd (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt P (W u) (Icc a b) u :=
    HasDerivWithinAt.fun_const_smul c (HasDerivWithinAt.fun_sum fun i _ => (hd i u hu).1)
  have hWd (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt W (G u) (Icc a b) u := by
    have hh := HasDerivWithinAt.fun_const_smul c (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hd i u hu).2)
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, out_affine_bary_cancel K hrad (X u), smul_zero,
      zero_add] at hh
    exact hh
  have hGc : ContinuousOn G (Icc a b) := by
    have hc : ContinuousOn (fun t => ∑ i, F t i) (Icc a b) :=
      continuousOn_finsetSum _ fun i _ => hF i
    exact hc.const_smul c
  have hJc : ContinuousOn J (Icc a b) := continuousOn_finsetSum _ fun i _ => (hF i).norm
  have hJ0 (u : ℝ) : 0 ≤ J u := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hJint := hJc.intervalIntegrable_of_Icc (μ := volume) hab
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab (fun u _ => hJ0 u)
  have hV (u : ℝ) (hu : u ∈ Icc a b) : ‖W u - W a‖ ≤ I := by
    have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc le_rfl hu.2
    have hGi := (hGc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hu.1
    have hJi := (hJc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hu.1
    have hcont : ContinuousOn W (Icc a u) :=
      fun t ht => ((hWd t (hsub ht)).continuousWithinAt).mono hsub
    have hder (t : ℝ) (ht : t ∈ Ioo a u) : HasDerivAt W (G t) t :=
      (hWd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hu.2))
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont hder hGi]
    calc
      _ ≤ ∫ t in a..u, ‖G t‖ := intervalIntegral.norm_integral_le_integral_norm hu.1
      _ ≤ ∫ t in a..u, J t := by
        apply intervalIntegral.integral_mono_on hu.1 hGi.norm hJi
        intro t _
        dsimp only [G]
        rw [norm_smul, Real.norm_of_nonneg hc0]
        exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc0).trans
          (mul_le_of_le_one_left (hJ0 t) hc1)
      _ ≤ I := intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 (ae_of_all _ hJ0) hJint
  let Y := fun t => P t - (P a + (t - a) • W a)
  have hYd (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt Y (W u - W a) (Icc a b) u := by
    have hfree := (((hasDerivAt_id' u).sub_const a).smul_const (W a)).const_add (P a)
    have hfree' : HasDerivAt (fun t => P a + (t - a) • W a) (W a) u := by
      simpa only [one_smul] using hfree
    exact (hPd u hu).fun_sub hfree'.hasDerivWithinAt
  intro t ht
  have hy := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hYd hV ha ht
  have hYa : Y a = 0 := by simp [Y]
  rw [hYa, sub_zero, Real.norm_of_nonneg (sub_nonneg.mpr ht.1)] at hy
  change ‖Y t‖ ≤ (b - a) * I
  exact hy.trans (by rw [mul_comm (b - a) I]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hI0)

end ChaosF.Proofs
