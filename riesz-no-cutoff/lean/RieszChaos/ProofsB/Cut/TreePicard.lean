module

public import RieszChaos.Estimates.SignDefsPart2

@[expose] public section

namespace RieszChaos.ProofsB

/-- A single fine background update costs its row target. Multiplication
by the coarse target absorbs this cost in the actual tested update. -/
theorem cut_tree_picard_error {n : ℕ} (hn : 0 < n) (bg test : ℕ → ℝ)
    {d a₀ a₁ : ℝ} (hd : 0 ≤ d) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hsmall : a₀ ≤ 1/4)
    (hbg0 : bg 0 ≤ 2*d) (htest0 : test 0 ≤ 2*d)
    (hbg : ∀ r, r + 1 < n → bg (r+1) ≤ d + 2*a₀*bg r)
    (hfine : bg n ≤ d + 2*a₁*bg (n-1))
    (htest : ∀ r, r < n → test (r+1) ≤ d + a₀*(test r + bg n)) :
    bg n ≤ (1+4*a₁)*d ∧ ∀ r ≤ n, test r ≤ (2+4*a₀*(1+4*a₁))*d := by
  have hbg' (r : ℕ) : r < n → bg r ≤ 2*d := by
    induction r with
    | zero => exact fun _ => hbg0
    | succ r ih =>
      intro hr
      have hp := ih (by omega)
      have h := hbg r hr
      have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*a₀ by positivity)
      have hsmall' := mul_le_mul_of_nonneg_right hsmall hd
      linarith only [h, hm, hsmall']
  have hbn := hbg' (n-1) (by omega)
  have hF : bg n ≤ (1+4*a₁)*d := by
    have hm := mul_le_mul_of_nonneg_left hbn (show 0 ≤ 2*a₁ by positivity)
    linarith only [hfine, hm]
  refine ⟨hF, ?_⟩
  intro r
  induction r with
  | zero =>
    intro _
    have hm : 0 ≤ 4*a₀*(1+4*a₁)*d := by positivity
    linarith only [htest0, hm]
  | succ r ih =>
    intro hr
    have h := htest r (by omega)
    have hp := ih (by omega)
    have hm := mul_le_mul_of_nonneg_left (add_le_add hp hF) ha₀
    have hE : 0 ≤ 4*a₀*(1+4*a₁)*d := by positivity
    have hs₁ := mul_le_mul_of_nonneg_right hsmall hd
    have hs₂ := mul_le_mul_of_nonneg_right hsmall hE
    have hcalc : a₀ * ((2 + 4*a₀*(1+4*a₁))*d + (1+4*a₁)*d) =
        2*(a₀*d) + a₀*(4*a₀*(1+4*a₁)*d) + (4*a₀*(1+4*a₁)*d)/4 := by ring
    rw [hcalc] at hm
    ring_nf at h hm hs₁ hs₂ hE ⊢
    linarith only [h, hm, hs₁, hs₂, hE, hd]

end RieszChaos.ProofsB
