module

public import ChaosF.Setting.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory

/-- The integrated exterior acceleration on a separated component fits within its budget. -/
theorem out_affine_external {n : ℕ} {q d h CK C₀ a b l r : ℝ}
    (hq : 0 < q) (hd : 0 < d) (hh : 0 < h) (hCK : 0 < CK)
    (ha : a ≤ l) (hl : l ≤ r) (hr : r ≤ b) (hlen : b - a ≤ h)
    (hsmall : ((n : ℝ)^2 * CK) * (q * h ^ 2) ≤ d ^ 3)
    (K : Pos → Pos) (hK : ∀ x, x ≠ 0 → ‖K x‖ ≤ CK / ‖x‖ ^ 2)
    (X F : ℝ → Fin n → Pos) (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc a b))
    (hI : (∫ u in a..b, ∑ i, ‖F u i‖) ≤ C₀ * d / h)
    (A : Finset (Fin n)) (e : Fin A.card ≃ ↥A)
    (hsep : ∀ t ∈ Icc l r, ∀ i ∈ A, ∀ j ∉ A, d ≤ ‖X t i - X t j‖) :
    let f := fun (t : ℝ) (i : Fin A.card) => F t (e i).val + q • ∑ j ∈ Aᶜ, K (X t (e i).val - X t j)
    (∀ i, ContinuousOn (fun u => f u i) (Icc l r)) →
      (∫ u in l..r, ∑ i, ‖f u i‖) ≤ (C₀ + 1) * d / h := by
  intro f hf
  let J := fun u => ∑ i, ‖F u i‖
  let B := (n : ℝ) ^ 2 * q * CK / d ^ 2
  let g := fun i : Fin A.card => (e i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have hcard : (A.card : ℝ) ≤ n := by
    exact_mod_cast (show A.card ≤ n by simpa only [Fintype.card_fin] using A.card_le_univ)
  have hcard' : (Aᶜ.card : ℝ) ≤ n := by
    exact_mod_cast (show Aᶜ.card ≤ n by simpa only [Fintype.card_fin] using Aᶜ.card_le_univ)
  have hsub (u : ℝ) : (∑ i : Fin A.card, ‖F u (g i)‖) ≤ J u := by
    calc
      _ = ∑ i ∈ Finset.univ.image g, ‖F u i‖ :=
        (Finset.sum_image (fun _ _ _ _ he => hg he)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => norm_nonneg _
  have hforce (u : ℝ) (hu : u ∈ Icc l r) (i : Fin A.card) :
      ‖f u i‖ ≤ ‖F u (g i)‖ + q * ((n : ℝ) * (CK / d ^ 2)) := by
    let H := fun j => K (X u (g i) - X u j)
    change ‖F u (g i) + q • ∑ j ∈ Aᶜ, H j‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg hq.le]
    apply mul_le_mul_of_nonneg_left _ hq.le
    calc
      _ ≤ ∑ j ∈ Aᶜ, ‖H j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Aᶜ, CK / d ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hs := hsep u hu (g i) (e i).property j (Finset.mem_compl.mp hj)
        have hn : X u (g i) - X u j ≠ 0 := by
          intro he
          rw [he, norm_zero] at hs
          exact hd.not_ge hs
        exact (hK _ hn).trans (div_le_div_of_nonneg_left hCK.le
          (pow_pos hd 2) (pow_le_pow_left₀ hd.le hs 2))
      _ = (Aᶜ.card : ℝ) * (CK / d ^ 2) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard' (by positivity)
  have hpoint (u : ℝ) (hu : u ∈ Icc l r) : (∑ i, ‖f u i‖) ≤ J u + B := by
    calc
      _ ≤ ∑ i : Fin A.card, (‖F u (g i)‖ + q * ((n : ℝ) * (CK / d ^ 2))) :=
        Finset.sum_le_sum fun i _ => hforce u hu i
      _ = (∑ i : Fin A.card, ‖F u (g i)‖) + A.card * (q * ((n : ℝ) * (CK / d ^ 2))) := by
        simp [Finset.sum_add_distrib, nsmul_eq_mul]
      _ ≤ J u + (n : ℝ) * (q * ((n : ℝ) * (CK / d ^ 2))) :=
        add_le_add (hsub u) (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = _ := by unfold B; ring
  have hj : ContinuousOn J (Icc a b) := continuousOn_finsetSum _ fun i _ => (hF i).norm
  have hj' : IntervalIntegrable J volume l r := (hj.mono (Icc_subset_Icc ha hr)).intervalIntegrable_of_Icc hl
  have hfc : ContinuousOn (fun u => ∑ i, ‖f u i‖) (Icc l r) :=
    continuousOn_finsetSum _ fun i _ => (hf i).norm
  have hJ : (∫ u in l..r, J u) ≤ C₀ * d / h :=
    (intervalIntegral.integral_mono_interval ha hl hr (ae_of_all _ fun u =>
      Finset.sum_nonneg fun i _ => norm_nonneg _) (hj.intervalIntegrable_of_Icc (ha.trans (hl.trans hr)))).trans hI
  have hB : 0 ≤ B := by unfold B; positivity
  have hweight : h * B ≤ d / h := by
    apply (le_div_iff₀ hh).mpr
    calc
      _ = (((n : ℝ) ^ 2 * CK) * (q * h ^ 2)) / d ^ 2 := by unfold B; ring
      _ ≤ d ^ 3 / d ^ 2 := div_le_div_of_nonneg_right hsmall (sq_nonneg d)
      _ = d := by field_simp [hd.ne']
  calc
    _ ≤ ∫ u in l..r, J u + B := intervalIntegral.integral_mono_on hl
      (hfc.intervalIntegrable_of_Icc hl) (hj'.add intervalIntegrable_const) hpoint
    _ = (∫ u in l..r, J u) + (r - l) * B := by
      rw [intervalIntegral.integral_add hj' intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ C₀ * d / h + d / h := add_le_add hJ
      ((mul_le_mul_of_nonneg_right (show r - l ≤ h by linarith) hB).trans hweight)
    _ = _ := by ring

end ChaosF.Proofs
