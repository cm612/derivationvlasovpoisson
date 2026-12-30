module

public import RieszChaos.ProofsB.Lead.CovBasic

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

universe u

/-- A strong (Bochner) time integral of a family of Hilbert--Schmidt operators with
uniformly bounded HS norms is Hilbert--Schmidt, with norm at most `C * t`. -/
theorem cov_hs_strong_integral {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {G : ℝ → H →L[ℝ] H} {L : H →L[ℝ] H} {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hint : ∀ x, IntervalIntegrable (fun s => G s x) volume 0 t)
    (hL : ∀ x, L x = ∫ s in (0:ℝ)..t, G s x)
    (hG : ∀ s ∈ Icc (0:ℝ) t, ∃ h : IsHilbertSchmidt (G s), hsNorm (G s) h ≤ C)
    (hcont : ∀ x, ContinuousOn (fun s => G s x) (Icc (0:ℝ) t)) :
    ∃ h : IsHilbertSchmidt L, hsNorm L h ≤ C * t := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  have hsq_cont : ∀ i, ContinuousOn (fun s => ‖G s (b i)‖) (Icc (0:ℝ) t) :=
    fun i => (hcont (b i)).norm
  have hsq2_cont : ∀ i, ContinuousOn (fun s => ‖G s (b i)‖ ^ 2) (Icc (0:ℝ) t) :=
    fun i => (hsq_cont i).pow 2
  have hsq_int : ∀ i, IntervalIntegrable (fun s => ‖G s (b i)‖ ^ 2) volume 0 t :=
    fun i => (hsq2_cont i).intervalIntegrable_of_Icc ht
  have hpt : ∀ s ∈ Icc (0:ℝ) t, ∀ F : Finset ι, ∑ i ∈ F, ‖G s (b i)‖ ^ 2 ≤ C ^ 2 := by
    intro s hs F
    obtain ⟨h, hle⟩ := hG s hs
    have hsum : Summable fun i => ‖G s (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along h b
    have hnn : ∀ i, 0 ≤ ‖G s (b i)‖ ^ 2 := fun i => sq_nonneg _
    have h1 : ∑' i, ‖G s (b i)‖ ^ 2 = hsNorm (G s) h ^ 2 :=
      (hsNorm_sq_eq_tsum_basis b h).symm
    have h2 : hsNorm (G s) h ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (hsNorm_nonneg _ _) hle 2
    calc ∑ i ∈ F, ‖G s (b i)‖ ^ 2 ≤ ∑' i, ‖G s (b i)‖ ^ 2 :=
          Summable.sum_le_tsum F (fun i _ => hnn i) hsum
      _ ≤ C ^ 2 := by rw [h1]; exact h2
  have hfin : ∀ F : Finset ι, ∑ i ∈ F, ‖L (b i)‖ ^ 2 ≤ t * (t * C ^ 2) := by
    intro F
    calc ∑ i ∈ F, ‖L (b i)‖ ^ 2
        ≤ ∑ i ∈ F, t * ∫ s in (0:ℝ)..t, ‖G s (b i)‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : ‖L (b i)‖ ≤ ∫ s in (0:ℝ)..t, ‖G s (b i)‖ := by
            rw [hL (b i)]
            exact intervalIntegral.norm_integral_le_integral_norm ht
          have hcs := sq_intervalIntegral_le (f := fun s => ‖G s (b i)‖) ht (hsq_cont i)
            (fun s _ => norm_nonneg _)
          simp only [Real.rpow_two, sub_zero] at hcs
          calc ‖L (b i)‖ ^ 2 ≤ (∫ s in (0:ℝ)..t, ‖G s (b i)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ ≤ t * ∫ s in (0:ℝ)..t, ‖G s (b i)‖ ^ 2 := hcs
      _ = t * ∑ i ∈ F, ∫ s in (0:ℝ)..t, ‖G s (b i)‖ ^ 2 := by rw [Finset.mul_sum]
      _ = t * ∫ s in (0:ℝ)..t, ∑ i ∈ F, ‖G s (b i)‖ ^ 2 := by
          rw [intervalIntegral.integral_finsetSum (s := F) (fun i _ => hsq_int i)]
      _ ≤ t * (t * C ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ ht
          have hFint : IntervalIntegrable (fun s => ∑ i ∈ F, ‖G s (b i)‖ ^ 2) volume 0 t :=
            by simpa [Finset.sum_fn] using IntervalIntegrable.sum F (fun i _ => hsq_int i)
          calc ∫ s in (0:ℝ)..t, ∑ i ∈ F, ‖G s (b i)‖ ^ 2
              ≤ ∫ _s in (0:ℝ)..t, C ^ 2 :=
                intervalIntegral.integral_mono_on ht hFint intervalIntegrable_const
                  (fun s hs => hpt s hs F)
            _ = t * C ^ 2 := by simp
            _ = _ := by ring
  have hsum : Summable fun i => ‖L (b i)‖ ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) hfin
  have hLHS : IsHilbertSchmidt L := RieszChaos.Proofs.hl_isHilbertSchmidt_of_summable b hsum
  refine ⟨hLHS, ?_⟩
  have hsq : hsNorm L hLHS ^ 2 = ∑' i, ‖L (b i)‖ ^ 2 := hsNorm_sq_eq_tsum_basis b hLHS
  have htsum : ∑' i, ‖L (b i)‖ ^ 2 ≤ t * (t * C ^ 2) :=
    Real.tsum_le_of_sum_le (fun i => sq_nonneg _) hfin
  have hnn := hsNorm_nonneg L hLHS
  have hsq' : hsNorm L hLHS ^ 2 ≤ (C * t) ^ 2 := by
    rw [hsq]
    calc ∑' i, ‖L (b i)‖ ^ 2 ≤ t * (t * C ^ 2) := htsum
      _ = (C * t) ^ 2 := by ring
  nlinarith [hsq', hnn, mul_nonneg hC ht]

end RieszChaos.ProofsB
