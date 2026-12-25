module

public import ChaosF.Section9.Proofs.LngCSlowGates

/-! Integrating the two positive costs over a subinterval of the history. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 MeasureTheory Set Classical

lemma lngC_slow_integral {t σ τ U M Cp a k : ℝ} (hσ : 0 ≤ σ) (hst : σ ≤ τ)
    (ht : τ ≤ t) (hta : τ ≤ σ + a) (ha : 0 < a) (hk : 0 ≤ k)
    (hU : 0 < U) (hM : 0 ≤ M) (hp : 0 ≤ Cp)
    (Q B X Y : ℝ → ℝ) (hQ : IntervalIntegrable Q volume σ τ)
    (hB : IntervalIntegrable B volume σ τ) (hX : IntervalIntegrable X volume 0 t)
    (hY : IntervalIntegrable Y volume 0 t) (hx : ∀ u, 0 ≤ X u) (hy : ∀ u, 0 ≤ Y u)
    (hpoint : ∀ u ∈ Ioo σ τ,
      U/8 * Q u ≤ B u + (M * (400 * Cp * X u) + k * (Cp * (1/a)) + Cp * M / U * Y u)) :
    U/8 * (∫ u in σ..τ, Q u) ≤ (∫ u in σ..τ, B u) +
      (M * (400 * Cp * (∫ u in (0:ℝ)..t, X u)) + k * Cp +
        Cp * M / U * (∫ u in (0:ℝ)..t, Y u)) := by
  have hsub : uIcc σ τ ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst,uIcc_of_le (hσ.trans (hst.trans ht))]
    exact Icc_subset_Icc hσ ht
  have h1 := ((hX.mono_set hsub).const_mul (400*Cp)).const_mul M
  have h2 : IntervalIntegrable (fun _ => k * (Cp * (1/a))) volume σ τ := intervalIntegrable_const
  have h3 := (hY.mono_set hsub).const_mul (Cp*M/U)
  have hmain := intervalIntegral.integral_mono_on_of_le_Ioo hst (hQ.const_mul (U/8))
    (hB.add ((h1.add h2).add h3)) hpoint
  rw [intervalIntegral.integral_add hB ((h1.add h2).add h3),
    intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, smul_eq_mul] at hmain
  simp only [intervalIntegral.integral_const_mul] at hmain
  have hcost : (τ-σ) * (k * (Cp * (1/a))) ≤ k*Cp := by
    calc
      _ ≤ a * (k * (Cp * (1/a))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  have hxx := intervalIntegral.integral_mono_interval hσ hst ht (ae_of_all _ hx) hX
  have hyy := intervalIntegral.integral_mono_interval hσ hst ht (ae_of_all _ hy) hY
  exact hmain.trans (by gcongr)

lemma lngC_slow_costs {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (H : Entries N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    {c C₁ : ℝ} {m : ℕ} (hA : (par D).Admissible N c C₁ m) (hL3 : 3 ≤ logScale N ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 D.tf) (n : ℕ) (R : ℝ) :
    IntervalIntegrable (lngB_inh_enc_Xs D H n R) volume 0 t ∧
    IntervalIntegrable (lngC_slow_ext D H) volume 0 t ∧
    (∀ u, 0 ≤ lngB_inh_enc_Xs D H n R u) ∧ (∀ u, 0 ≤ lngC_slow_ext D H u) := by
  refine ⟨?_, lngB_extB_integrable hN D hD H ht, ?_, ?_⟩
  · have hsys := lngB_subsystem hN D hD (before D H n) ht
    have hs := sm_D hD.cut (par D) (before D H n) (entry D H) D.γ
      (lngB_exterior D (before D H n)) t c C₁ m hA hN hL3 ht.1
      (ht.2.trans hD.range.2) hsys R
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hs
  · intro u
    rw [← lngB_inh_T_sum_eq]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => ?_
    split
    · exact lngC_slow_T_nonneg D H hN n R u i l
    · exact le_rfl
  · exact fun u => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (ec_charge_nonneg N) (norm_nonneg _)

end ChaosF.Proofs
