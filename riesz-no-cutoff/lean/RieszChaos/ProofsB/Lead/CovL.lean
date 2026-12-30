module

public import RieszChaos.ProofsB.Lead.CovStrong
public import RieszChaos.ProofsB.Lead.FamDefs

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

universe u

/-- Negation preserves Hilbert--Schmidt-ness and does not increase the HS norm. -/
lemma cov_hs_neg_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : H →L[ℝ] H} (hX : IsHilbertSchmidt X) :
    ∃ h : IsHilbertSchmidt (-X), hsNorm (-X) h ≤ hsNorm X hX := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  have hsum : Summable fun i => ‖X (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hX b
  have heq : ∀ i, ‖(-X) (b i)‖ ^ 2 = ‖X (b i)‖ ^ 2 := by
    intro i; simp
  have hsum' : Summable fun i => ‖(-X) (b i)‖ ^ 2 := by
    simpa only [heq] using hsum
  have hN : IsHilbertSchmidt (-X) := RieszChaos.Proofs.hl_isHilbertSchmidt_of_summable b hsum'
  refine ⟨hN, ?_⟩
  have h1 : hsNorm (-X) hN ^ 2 = hsNorm X hX ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis b hN, hsNorm_sq_eq_tsum_basis b hX]
    exact tsum_congr heq
  nlinarith [h1, hsNorm_nonneg (-X) hN, hsNorm_nonneg X hX]

/-- Part (1b): the Volterra remainder `U_t - 1 + K_t` is Hilbert--Schmidt with norm `≤ M² t²`. -/
theorem cov_L_hs {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T U : ℝ → H →L[ℝ] H} {τ M K w : ℝ} (F : LeadFamily T U τ M K w)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    ∃ h : IsHilbertSchmidt ((U t - 1) + famK T t), hsNorm _ h ≤ M ^ 2 * t ^ 2 := by
  have hI : Icc (0:ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl htτ
  have hUc : ∀ x, ContinuousOn (fun s => U s x) (Icc (0:ℝ) t) :=
    fun x => (F.U_cont x).mono hI
  have hTc0 : ContinuousOn T (Icc (0:ℝ) t) := F.T_cont.mono hI
  have hsub : ∀ x, ContinuousOn (fun s => (U s - 1) x) (Icc (0:ℝ) t) := by
    intro x
    have h := (hUc x).sub (continuousOn_const (c := x))
    refine h.congr (fun s _ => ?_)
    simp
  have hTc : ∀ x, ContinuousOn (fun s => T s ((U s - 1) x)) (Icc (0:ℝ) t) :=
    fun x => hTc0.clm_apply (hsub x)
  have hcont : ∀ x, ContinuousOn (fun s => (-(T s ∘L (U s - 1))) x) (Icc (0:ℝ) t) := by
    intro x
    refine ((hTc x).neg).congr (fun s _ => ?_)
    simp
  have hint : ∀ x, IntervalIntegrable (fun s => (-(T s ∘L (U s - 1))) x) volume 0 t :=
    fun x => (hcont x).intervalIntegrable_of_Icc ht0
  have hC : 0 ≤ M ^ 2 * t := mul_nonneg (sq_nonneg _) ht0
  have hG : ∀ s ∈ Icc (0:ℝ) t, ∃ h : IsHilbertSchmidt (-(T s ∘L (U s - 1))),
      hsNorm (-(T s ∘L (U s - 1))) h ≤ M ^ 2 * t := by
    intro s hs
    have hsτ : s ∈ Icc (0:ℝ) τ := ⟨hs.1, hs.2.trans htτ⟩
    obtain ⟨hT, hTb⟩ := F.T_four s hsτ
    obtain ⟨hX, hXb⟩ := F.X_four s hsτ
    obtain ⟨hc, hcb⟩ := schatten4_comp_hs hT hX
    obtain ⟨hn, hnb⟩ := cov_hs_neg_le hc
    have hb1 := hcb hc
    have hTn := schatten4Norm_nonneg (T s) hT
    have hXn := schatten4Norm_nonneg (U s - 1) hX
    have hprod : schatten4Norm (T s) hT * schatten4Norm (U s - 1) hX ≤ M * (M * s) :=
      mul_le_mul hTb hXb hXn (le_trans hTn hTb)
    have hMs : M * (M * s) ≤ M ^ 2 * t := by
      have : M * (M * s) = M ^ 2 * s := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hs.2 (sq_nonneg M)
    exact ⟨hn, le_trans hnb (le_trans hb1 (le_trans hprod hMs))⟩
  have hL : ∀ x, ((U t - 1) + famK T t) x = ∫ s in (0:ℝ)..t, (-(T s ∘L (U s - 1))) x := by
    intro x
    have hopint : IntervalIntegrable T volume 0 t :=
      hTc0.intervalIntegrable_of_Icc ht0
    have hK : (famK T t) x = ∫ r in (0:ℝ)..t, T r x := by
      unfold famK
      rw [ContinuousLinearMap.intervalIntegral_apply hopint x]
    have hint1 : IntervalIntegrable (fun r => T r x) volume 0 t :=
      (hTc0.clm_apply continuousOn_const).intervalIntegrable_of_Icc ht0
    have hint2 : IntervalIntegrable (fun r => T r (U r x)) volume 0 t :=
      (hTc0.clm_apply (hUc x)).intervalIntegrable_of_Icc ht0
    have hU := F.U_eq t ⟨ht0, htτ⟩ x
    have hR : (fun s => (-(T s ∘L (U s - 1))) x) = fun s => T s x - T s (U s x) := by
      funext s
      simp [map_sub] <;> abel
    have hLx : ((U t - 1) + famK T t) x = (U t x - x) + famK T t x := by simp
    rw [hLx, hK, hR, intervalIntegral.integral_sub hint1 hint2, hU]
    abel
  obtain ⟨h, hb⟩ := cov_hs_strong_integral (G := fun s => -(T s ∘L (U s - 1)))
    (L := (U t - 1) + famK T t) ht0 hC hint hL hG hcont
  refine ⟨h, ?_⟩
  calc hsNorm _ h ≤ M ^ 2 * t * t := hb
    _ = M ^ 2 * t ^ 2 := by ring

end RieszChaos.ProofsB
