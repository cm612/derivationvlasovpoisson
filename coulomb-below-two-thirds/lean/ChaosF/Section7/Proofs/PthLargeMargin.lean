module

public import ChaosF.Section7.Proofs.PthLargeFixed

/-! # Price thresholds imply small displacement at one selected launch -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

theorem pth_large_margin (hE : F.E.Good pad Cf cf)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hd : L.I.d ≤ dPlus L.I.h N)
    (hΛ₀ : 0 ≤ Λ₀) (hΛ : 0 < Λ) (hτ : 0 < scTau N) (hR : 0 < scRf N)
    (e : ℝ) (he : 0 < e)
    (hbase : (1 + Real.exp (max 1 Cf)) * (Λ₀ * (L.I.h * (L.I.h + a0 L.I.d N))) ≤
      e/4 * (scRf N / scTau N))
    (hgain : (1 + Real.exp (max 1 Cf)) * Λ₀^2 ≤ e/4 * Λ)
    (b : Bool) (i : Fin N) (hi : i ∈ S) (Y : ℝ) (hY : scRf N ≤ Y)
    (hprice : ∀ k, Ne F L b (Z (L.I.from' b)) S₀ i k →
      Λ * scTau N * L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) k) ≤ Y) :
    scTau N * dvv F L Z i ≤ e/2 * Y := by
  let G := 1 + Real.exp (max 1 Cf)
  let B := Y / (Λ * scTau N)
  have hy := hR.trans_le hY
  have hb : 0 ≤ B := by unfold B; positivity
  have h₁ := hbase.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hY hτ.le) (by positivity))
  have h₂ : G * Λ₀^2 * B ≤ e/4 * (Y / scTau N) := by
    refine (mul_le_mul_of_nonneg_right hgain hb).trans_eq ?_
    unfold B
    field_simp
  have hbd : G * (Λ₀ * (L.I.h * (L.I.h + a0 L.I.d N) + Λ₀ * B)) ≤ e/2 * Y / scTau N := by
    calc
      _ = G * (Λ₀ * (L.I.h * (L.I.h + a0 L.I.d N))) + G * Λ₀^2 * B := by ring
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by ring)
  rw [mul_comm,← le_div_iff₀ hτ]
  by_contra! hv
  obtain ⟨k,hk,hk'⟩ := pth_large_fixed F L Z χ pad Cf cf hE h.sol ht hh hh₁ h.list
    hΛ₀ hd hb hbd b ((h.tests b).sub hi) hv
  exact (not_lt_of_ge (hprice k hk)) (by
    rw [mul_comm (Λ * scTau N)]
    exact (div_lt_iff₀ (mul_pos hΛ hτ)).mp hk')

end ChaosF.Proofs
