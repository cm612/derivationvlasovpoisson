module

public import RieszChaos.ProofsB.InfoGram.MixtureCost
public import RieszChaos.ProofsB.InfoGram.GapStable

/-! # The optional (1/N) mixture preserves the mesoscopic information gap -/

@[expose] public section
namespace RieszChaos

/-- In the posterior range, the squared mixture price is small relative to
the information signal even at (t=(\log m)^{-2}). -/
theorem infoGram_mixture_gap_budget (C c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m : ℕ, 2 ≤ m → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
      ∀ t : ℝ, ((Real.log m)^2)⁻¹ ≤ t →
        (C*(m:ℝ)^24/N)^2 ≤ (c*L^2*t*Real.log m)/4 := by
  let A := 4*C^2/(c*L^2)
  refine ⟨⌈A⌉₊+1,?_⟩
  intro N hN m hm hmN t ht
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : (0:ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hm1 : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmp : (0:ℝ) < m := by linarith
  have hlog := Real.log_pos hm1
  have hA : A ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈A⌉₊ ≤ N by omega))
  have hK : 4*C^2 ≤ (N:ℝ)*(c*L^2) := (div_le_iff₀ (by positivity)).mp hA
  have hp : (m:ℝ)^49 ≤ N := by
    calc
      _ ≤ ((N:ℝ)^((1:ℝ)/10000))^49 := pow_le_pow_left₀ hmp.le hmN 49
      _ = (N:ℝ)^((49:ℝ)/10000) := by rw [← Real.rpow_mul_natCast hNp.le]; norm_num
      _ ≤ (N:ℝ) := (Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num : (49:ℝ)/10000 ≤ 1)).trans_eq (Real.rpow_one _)
  have hf : (C*(m:ℝ)^24/N)^2 * m ≤ C^2/N := by
    rw [div_pow]
    apply (le_div_iff₀ hNp).mpr
    have H := mul_le_mul_of_nonneg_left hp (sq_nonneg C)
    rw [show (C*(m:ℝ)^24)^2/(N:ℝ)^2*(m:ℝ)*N = (C^2*(m:ℝ)^49)/N by field_simp <;> ring]
    exact (div_le_iff₀ hNp).mpr H
  have hmLog : Real.log m ≤ m := by linarith [Real.log_le_sub_one_of_pos hmp]
  have hmInv : (1/(m:ℝ)) ≤ 1/Real.log m := one_div_le_one_div_of_le hlog hmLog
  have hLogT : 1/Real.log m ≤ t*Real.log m := by
    have he : (1/Real.log m) = ((Real.log m)^2)⁻¹*Real.log m := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right ht hlog.le
  calc
    _ ≤ (C^2/N)/(m:ℝ) := (le_div_iff₀ hmp).mpr hf
    _ ≤ (c*L^2/4)/(m:ℝ) := div_le_div_of_nonneg_right (by
      apply (div_le_iff₀ hNp).mpr
      nlinarith) hmp.le
    _ = (c*L^2/4)*(1/(m:ℝ)) := by ring
    _ ≤ (c*L^2/4)*(t*Real.log m) :=
      mul_le_mul_of_nonneg_left (hmInv.trans hLogT) (by positivity)
    _ = _ := by ring

/-- The same information bound persists for a mixture with the quantified
entry error, using only the existing posterior cutoff on (m). -/
theorem infoGram_information_after_mixture {ell : ℕ}
    (A H B : Matrix (Fin ell) (Fin ell) ℝ) (K C c L : ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hL : 0 < L) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m : ℕ, 2 ≤ m → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
    ∀ t : ℝ, ((Real.log m)^2)⁻¹ ≤ t → (ell:ℝ) ≤ K*(m:ℝ)^6 →
      (∀ i j, |A i j-H i j| ≤ C*(m:ℝ)^18/N) →
      c*L^2*t*Real.log m ≤ matrixHSSq (H-B) →
      (c/4)*L^2*t*Real.log m ≤ matrixHSSq (A-B) := by
  obtain ⟨n,hn⟩ := infoGram_mixture_gap_budget (K*C) c L hc hL
  refine ⟨n+1,?_⟩
  intro N hN m hm hmN t ht hell he hGap
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcost := infoGram_mixture_HS_bound A H K C m N hK hC (Nat.cast_nonneg _) hNp hell he
  have hEq : A-B-(H-B) = A-H := by ext i j; simp only [Matrix.sub_apply]; ring
  have herr : matrixHSSq (A-B-(H-B)) ≤ (c*L^2*t*Real.log m)/4 := by
    rw [hEq]
    exact hcost.trans (hn N (by omega) m hm hmN t ht)
  have h := infoGram_gap_stable (A-B) (H-B) (c*L^2*t*Real.log m) hGap herr
  convert h using 1 <;> ring

end RieszChaos
