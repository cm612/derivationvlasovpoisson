module

public import ChaosF.Section7.Proofs.OutAffineBary
public import ChaosF.Section7.Proofs.OutAffineProjection

/-! # Uniform drift bounds for the barycentre and its projection correction -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

theorem out_affine_drift {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 0 < q) (K : Pos → Pos)
    (hrad : ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x)
    {a b : ℝ} (hab : a ≤ b) (X V F : ℝ → Fin n → Pos)
    (hd : ∀ i, ∀ u ∈ Icc a b,
      HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
      HasDerivWithinAt (fun u => V u i)
        (q • ∑ j ∈ Finset.univ.erase i, K (X u i - X u j) + F u i) (Icc a b) u)
    (hF : ∀ i, ContinuousOn (fun u => F u i) (Icc a b))
    {C₀ d h : ℝ} (_hC : 0 < C₀) (_hdp : 0 < d) (hh : 0 < h) (hlen : b - a ≤ h)
    (hi : (∫ u in a..b, ∑ i, ‖F u i‖) ≤ C₀ * d / h) :
    ∃ y w : Pos, ∀ t ∈ Icc a b, out_affine_G F a t ∈ Icc 0 (C₀ * d) ∧
      ‖((n : ℝ)⁻¹ • ∑ i, X t i) - (y + (t - a) • w)‖ ≤ C₀ * d := by
  let J := fun u => ∑ i, ‖F u i‖
  let P := fun t => ∫ u in a..t, J u
  let M := P b
  have hJ : ContinuousOn J (Icc a b) :=
    continuousOn_finsetSum _ (fun i _ => (hF i).norm)
  have hJ₀ (u : ℝ) : 0 ≤ J u := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hJint := hJ.intervalIntegrable_of_Icc (μ := volume) hab
  have hP : ContinuousOn P (Icc a b) := by
    simpa only [P, uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval' hJint left_mem_uIcc)
  have hP₀ (u : ℝ) (hu : u ∈ Icc a b) : 0 ≤ P u :=
    intervalIntegral.integral_nonneg hu.1 (fun v _ => hJ₀ v)
  have hPM (u : ℝ) (hu : u ∈ Icc a b) : P u ≤ M :=
    intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 (ae_of_all _ hJ₀) hJint
  have hM := hP₀ b (right_mem_Icc.mpr hab)
  have hbud : (b - a) * M ≤ C₀ * d := by
    calc
      _ ≤ h * M := mul_le_mul_of_nonneg_right hlen hM
      _ ≤ h * (C₀ * d / h) := mul_le_mul_of_nonneg_left hi hh.le
      _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hh.ne']
  refine ⟨(n : ℝ)⁻¹ • ∑ i, X a i, (n : ℝ)⁻¹ • ∑ i, V a i, fun t ht => ?_⟩
  refine ⟨⟨?_, ?_⟩, (out_affine_bary hn q hq K hrad hab X V F hd hF t ht).trans hbud⟩
  · exact intervalIntegral.integral_nonneg ht.1 (fun u hu => hP₀ u ⟨hu.1, hu.2.trans ht.2⟩)
  · change (∫ u in a..t, P u) ≤ C₀ * d
    calc
      _ ≤ ∫ _u in a..t, M :=
        intervalIntegral.integral_mono_on ht.1
          ((hP.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const (fun u hu => hPM u ⟨hu.1, hu.2.trans ht.2⟩)
      _ = (t - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (b - a) * M := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 _) hM
      _ ≤ _ := hbud

end ChaosF.Proofs
