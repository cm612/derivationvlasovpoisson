module

public import ChaosF.Section7.Proofs.PthLargeMargin
public import ChaosF.Section7.Proofs.PthLargeThird
public import ChaosF.Section7.Proofs.PthLargeDirect
public import ChaosF.Section6.Proofs.PairCap

/-! # Both launch directions are regular outside the strong-edge tests -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

theorem pth_large_regular (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf K e : ℝ)
    (hP : P.Ok) (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hd : L.I.d ≤ dPlus L.I.h N)
    (hΛ₀ : 0 ≤ Λ₀) (hΛ : 0 < Λ) (he : 0 < e) (hg : (1 + Real.exp (max 1 Cf)) * e ≤ 1/2)
    (hc : (N : ℝ)^(-c₀) ≤ 1/2) (hK : 3*K ≤ Λ)
    (hbase : (1 + Real.exp (max 1 Cf)) * (Λ₀ * (L.I.h * (L.I.h + a0 L.I.d N))) ≤
      e/4 * (scRf N / scTau N))
    (hgain : (1 + Real.exp (max 1 Cf)) * Λ₀^2 ≤ e/4 * Λ)
    (b : Bool) (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) (hij : i ≠ j)
    (hm : 0 < S7.mk F L Z b i j)
    (hgood : ¬ pth_large_bad F L b (Z (L.I.from' b)) Λ S₀ S i j)
    (hgood' : ¬ pth_large_bad F L b (Z (L.I.from' b)) Λ S₀ S j i) :
    RegPair F L Z K e S i j := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hm' : 0 < S7.mk F L Z b j i := by
    unfold S7.mk
    rw [cap_mark_symm]
    exact hm
  have hp (r) (hr : r ∈ ({i,j} : Finset (Fin N))) : ∀ k, Ne F L b (Z (L.I.from' b)) S₀ r k →
      Λ * scTau N * L.I.pb F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) k) ≤ scRf N := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact pth_large_price F L Z P Bs T pad Cf cf Λ₀ Λ hN b (hF b) hP h.ok ht hh hm hgood
    · exact pth_large_price F L Z P Bs T pad Cf cf Λ₀ Λ hN b (hF b) hP h.ok ht hh hm' hgood'
  have hmarg := pth_large_margin F L Z χ (hF b).env h ht hh hh₁ hd hΛ₀ hΛ hτ hR e he hbase hgain b
  have hs (r) (hr : r ∈ S) (hr' : r ∈ ({i,j} : Finset (Fin N))) :=
    (hmarg r hr _ le_rfl (hp r hr')).trans
      (mul_le_mul_of_nonneg_right (show e/2 ≤ e by linarith) hR.le)
  exact ⟨⟨hs i hi (by simp),hs j hj (by simp)⟩,
    pth_large_direct F L Z χ h.list ht.order hN hc hK b i j ((h.tests b).sub hi) ((h.tests b).sub hj)
      hij hgood,
    pth_large_third F L Z P Bs T pad Cf cf Λ₀ Λ e hN b (hF false) h.ok h.sol hR.le he hg
      hgood hgood' hi hj hp hmarg⟩

end ChaosF.Proofs
