module

public import ChaosF.Section7.Proofs.ArrOmitIntegral
public import ChaosF.Section7.Proofs.PthOmitPoint
public import ChaosF.Section7.Proofs.PthOmitSelect
public import ChaosF.Section7.Proofs.PthOmitSum

/-! # Comparison of the forces of omitted sources on the retained pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
    (κ K e : ℝ) (S : Finset (Fin N)) (R : Finset ℝ)

theorem pth_omit_retained (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {χ : ℝ → ℝ} {c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ : Finset (Fin N)}
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hc : 0 < c) (he : (1 + Real.exp (max 1 Cf)) * e ≤ 1)
    (hR : ∀ r ∈ R, scRf N ≤ r ∧ r ≤ 2) (hone : 1 ∈ R)
    (hcover : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ r ∈ R, x ≤ r ∧ r ≤ 2 * max (scRf N) x)
    (b : Bool) (z : ℝ) (D : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hy : pth_total S (Kept F L Z K e S (pth_omit_Q F L Z U κ S R)) (fun i j =>
      pth_W F L Z U κ b z i j * pth_omit_Y F L Z S R b i) ≤ D) :
    pth_total S (Kept F L Z K e S (pth_omit_Q F L Z U κ S R)) (fun i j =>
      pth_W F L Z U κ b z i j * (L.ℓ * (sufDiff F L Z U Sᶜ i j + sufDiff F L Z U Sᶜ j i))) ≤
      2*scTau N*(charge N * scTau N * (64 * max 1 (Bs 0)))*D := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hpos (r) (hr : r ∈ R) := hRf.trans_le (hR r hr).1
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hv (i) (t) (ht : t ∈ Icc L.I.b L.T') : ‖U i t‖ ≤ scRf N := by
    refine (h.vary i t ht).trans ((mul_le_of_le_one_left
      (by unfold scRho powScale; positivity) (Real.rpow_le_one_of_one_le_of_nonpos hn
        (neg_nonpos.mpr hc.le))).trans ?_)
    unfold scRho scRf powScale
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  obtain ⟨hh,hhℓ,hℓτ,_⟩ := pth_regular_flow_scales hN L h.ok.level
  have hlen : L.T' - L.I.b ≤ scTau N := by linarith [h.ok.order,h.ok.suffix_len]
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hz₀ := hε.trans_le hz.1
  refine pth_omit_sum S _ (pth_W F L Z U κ b z) (sufDiff F L Z U Sᶜ)
    (pth_omit_Y F L Z S R b) _ _ _ _ _ (hh.le.trans hhℓ) hℓτ hq (by positivity)
    (pth_omit_kept_symm S (pth_omit_single F L Z U κ S R) F L Z K e)
    (pth_prop_weight_symm F L Z U κ z b) ?_ ?_ hy
  · intro i j
    unfold pth_W Ww
    split <;> positivity
  · intro i j hk
    refine ⟨mul_nonneg hq (Finset.sum_nonneg fun k _ =>
      intervalIntegral.integral_nonneg h.ok.suffix (fun _ _ => norm_nonneg _)),?_⟩
    refine arr_omit_integral F L Z U b R S _ (by positivity) h.ok.suffix hlen i j ?_
    intro k _ t ht
    exact pth_omit_point F L Z U P Bs T pad Cf cf _ e hN hF h.ok h.sol he b R hpos hone hcover
      i k hk.2.2.small.1 t ⟨h.ok.start.trans (h.ok.order.trans ht.1),ht.2.trans h.ok.stop⟩
      (hv i t ht) (hv k t ht)

end ChaosF.Proofs
