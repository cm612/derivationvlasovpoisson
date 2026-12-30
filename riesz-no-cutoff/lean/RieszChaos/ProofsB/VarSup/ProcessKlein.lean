module

public import RieszChaos.Proofs.BackwardTraceLog
public import RieszChaos.ProofsB.SchattenDuhamel

@[expose] public section

namespace RieszChaos.ProofsB

open Filter RieszChaos.Proofs
open scoped Topology InnerProductSpace

/-- The Klein inequalities give convergence of the trace-log under
Hilbert–Schmidt convergence and eventual control of the left inverses. -/
theorem varSup_klein_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (B : ℕ → E →L[ℝ] E)
    (a : HasSpectralResolution A) (b : ∀ r, HasSpectralResolution (B r))
    (M : E →L[ℝ] E) (N : ℕ → E →L[ℝ] E)
    (hM : M * (1 + A) = 1) (hN : ∀ r, N r * (1 + B r) = 1)
    (hbd : ∃ C : ℝ, ∀ᶠ r in atTop, ‖N r‖ ≤ C)
    (hA : IsHilbertSchmidt A) (hB : ∀ r, IsHilbertSchmidt (B r))
    (hd : ∀ r, IsHilbertSchmidt (B r - A))
    (hl : Tendsto (fun r => hsNorm _ (hd r)) atTop (𝓝 0))
    (hn : Tendsto (fun r => hsNorm _ (hB r) ^ 2) atTop (𝓝 (hsNorm _ hA ^ 2))) :
    Tendsto (fun r => RieszChaos.m (B r)) atTop (𝓝 (RieszChaos.m A)) := by
  let e := a.b
  let GA := (1 / 2 : ℝ) • (A ∘L M)
  let GB (r : ℕ) := (1 / 2 : ℝ) • (B r ∘L N r)
  have hGA : IsHilbertSchmidt GA :=
    hl_isHilbertSchmidt_smul (hl_isHilbertSchmidt_comp_right hA M) _
  have hGB (r : ℕ) : IsHilbertSchmidt (GB r) :=
    hl_isHilbertSchmidt_smul (hl_isHilbertSchmidt_comp_right (hB r) (N r)) _
  obtain ⟨C, hC⟩ := hbd
  have hnorm : Tendsto (fun r => hsNorm _ (hB r)) atTop (𝓝 (hsNorm _ hA)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (hsNorm_nonneg _ _)] using
      (Real.continuous_sqrt.tendsto (hsNorm A hA ^ 2)).comp hn
  let K := max ‖hlJ e GA‖ ((1 / 2 : ℝ) * ((hsNorm A hA + 1) * max C 0))
  have hGAK : ‖hlJ e GA‖ ≤ K := le_max_left _ _
  have hGBK : ∀ᶠ r in atTop, ‖hlJ e (GB r)‖ ≤ K := by
    filter_upwards [hC, hnorm.eventually_lt_const (lt_add_one (hsNorm A hA))] with r hCr hBr
    calc
      ‖hlJ e (GB r)‖ = (1 / 2 : ℝ) * ‖hlJ e (B r ∘L N r)‖ := by
        change ‖hlJ e ((1 / 2 : ℝ) • (B r ∘L N r))‖ = _
        rw [hl_smul (hl_isHilbertSchmidt_comp_right (hB r) (N r)), norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (hsNorm (B r) (hB r) * ‖N r‖) := by
        rw [← sd_norm_hlJ_eq_hsNorm e (hB r)]
        exact mul_le_mul_of_nonneg_left (hl_norm_comp_right (hB r) (N r) e) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((hsNorm A hA + 1) * max C 0) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hBr.le (hCr.trans (le_max_left _ _)) (norm_nonneg _)
            (add_nonneg (hsNorm_nonneg _ _) zero_le_one)) (by norm_num)
      _ ≤ K := le_max_right _ _
  have hbound : ∀ᶠ r in atTop, |RieszChaos.m (B r) - RieszChaos.m A| ≤ K * hsNorm _ (hd r) := by
    filter_upwards [hGBK] with r hGBKr
    obtain ⟨hlo, hhi⟩ := bt_sandwich A (B r) GA (GB r) a (b r) e
      hGA (hGB r) (hd r) (bt_G_eigen A M a hM) (bt_G_eigen (B r) (N r) (b r) (hN r))
    have hpair (G : E →L[ℝ] E) (hG : ‖hlJ e G‖ ≤ K) :
        |⟪hlJ e G, hlJ e (B r - A)⟫_ℝ| ≤ K * hsNorm _ (hd r) := by
      rw [← sd_norm_hlJ_eq_hsNorm e (hd r)]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
    exact abs_le.mpr ⟨((abs_le.mp (hpair GA hGAK)).1).trans hlo,
      hhi.trans ((abs_le.mp (hpair (GB r) hGBKr)).2)⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hbound
    (by simpa only [mul_zero] using hl.const_mul K)

end RieszChaos.ProofsB
