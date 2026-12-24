module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scale arithmetic for the mixed impulse bound (MI5). Pure algebra on real numbers. -/

@[expose] public section
namespace RepulsiveChaos
open Set Classical

/-- (MI5) Scale arithmetic: with `k := blockBudget b`, `E ≤ Cext k H`, `P ≤ Cwork k² W s`, `λ = s²/W²`, the bracket of MI4 divided by `k H` is
`≤ C L^K (s²/(W H) + (1+k λ) s²/gR + λ + k λ s/H)` for `N ≥ N₀`. Pure algebra on real numbers. -/
theorem mixed_scale_arith (s W H gR k E P Cext Cwork : ℝ) (hCext : 0 ≤ Cext) (hCwork : 0 ≤ Cwork) (hs : 0 < s) (hW : 0 < W) (hH : 0 < H) (hgR : 0 < gR) (hk : 0 < k)
    (hE : E ≤ Cext*k*H) (hP : P ≤ Cwork*k^2*W*s) :
    s^2*k/W + s^2*k*H/gR + s^2*E/W^2 + s^2*P/W^3 + s^4*k^2*H/(gR*W^2) ≤
      (1+Cext+Cwork)*k*H*(s^2/(W*H) + (1+k*(s^2/W^2))*(s^2/gR) + s^2/W^2 + k*(s^2/W^2)*(s/H)) := by
  have hA : 0 < k*H := mul_pos hk hH
  have hP1 : 0 ≤ s^2/(W*H) := div_nonneg (sq_nonneg s) (mul_pos hW hH).le
  have hP2 : 0 ≤ (1+k*(s^2/W^2))*(s^2/gR) :=
    mul_nonneg (by have : 0 ≤ k*(s^2/W^2) := mul_nonneg hk.le (by positivity); linarith)
      (div_nonneg (sq_nonneg s) hgR.le)
  have hP3 : 0 ≤ s^2/W^2 := by positivity
  have hP4 : 0 ≤ k*(s^2/W^2)*(s/H) := mul_nonneg (mul_nonneg hk.le hP3) (div_nonneg hs.le hH.le)
  have hsE : s^2*E/W^2 ≤ Cext*(k*H)*(s^2/W^2) := by
    have h1 : s^2*E ≤ s^2*(Cext*k*H) := mul_le_mul_of_nonneg_left hE (sq_nonneg s)
    calc s^2*E/W^2 ≤ s^2*(Cext*k*H)/W^2 := div_le_div_of_nonneg_right h1 (sq_nonneg W)
      _ = Cext*(k*H)*(s^2/W^2) := by ring
  have hsP : s^2*P/W^3 ≤ Cwork*(k*H)*(k*(s^2/W^2)*(s/H)) := by
    have h1 : s^2*P ≤ s^2*(Cwork*k^2*W*s) := mul_le_mul_of_nonneg_left hP (sq_nonneg s)
    calc s^2*P/W^3 ≤ s^2*(Cwork*k^2*W*s)/W^3 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = Cwork*(k*H)*(k*(s^2/W^2)*(s/H)) := by
        field_simp
  have hsum : s^2*k/W + s^2*k*H/gR + s^2*E/W^2 + s^2*P/W^3 + s^4*k^2*H/(gR*W^2) =
      (k*H)*((s^2/(W*H)) + (1+k*(s^2/W^2))*(s^2/gR)) + s^2*E/W^2 + s^2*P/W^3 := by
    field_simp
    ring
  have hdiff : (1+Cext+Cwork)*k*H*((s^2/(W*H)) + (1+k*(s^2/W^2))*(s^2/gR) + s^2/W^2 + k*(s^2/W^2)*(s/H))
      - ((k*H)*((s^2/(W*H)) + (1+k*(s^2/W^2))*(s^2/gR)) + Cext*(k*H)*(s^2/W^2) + Cwork*(k*H)*(k*(s^2/W^2)*(s/H)))
      = (Cext+Cwork)*((k*H)*((s^2/(W*H)) + (1+k*(s^2/W^2))*(s^2/gR)))
        + (1+Cwork)*((k*H)*(s^2/W^2)) + (1+Cext)*((k*H)*(k*(s^2/W^2)*(s/H))) := by
    ring
  have hnn : 0 ≤ (Cext+Cwork)*((k*H)*((s^2/(W*H)) + (1+k*(s^2/W^2))*(s^2/gR)))
        + (1+Cwork)*((k*H)*(s^2/W^2)) + (1+Cext)*((k*H)*(k*(s^2/W^2)*(s/H))) := by
    have hCC : 0 ≤ Cext+Cwork := by linarith
    have hB : 0 ≤ (k*H)*((s^2/(W*H)) + (1+k*(s^2/W^2))*(s^2/gR)) := mul_nonneg hA.le (by linarith)
    have h3 : 0 ≤ (k*H)*(s^2/W^2) := mul_nonneg hA.le hP3
    have h4 : 0 ≤ (k*H)*(k*(s^2/W^2)*(s/H)) := mul_nonneg hA.le hP4
    have : 0 ≤ (Cext+Cwork)*((k*H)*((s^2/(W*H)) + (1+k*(s^2/W^2))*(s^2/gR))) := mul_nonneg hCC hB
    have h3' : 0 ≤ (1+Cwork)*((k*H)*(s^2/W^2)) := mul_nonneg (by linarith) h3
    have h4' : 0 ≤ (1+Cext)*((k*H)*(k*(s^2/W^2)*(s/H))) := mul_nonneg (by linarith) h4
    linarith
  rw [hsum]
  nlinarith [hsE, hsP, hdiff, hnn]

end RepulsiveChaos
