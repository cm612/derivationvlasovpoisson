module

public import ChaosF.Section7.Proofs.PthRegularFlow
public import ChaosF.Section7.Proofs.PthRegularGeometry
public import ChaosF.Section7.Proofs.PthRegularKernel
public import ChaosF.Section7.Proofs.PthSuffixError

/-! # Pointwise comparison of the two truncated accelerations on the suffix -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_suffix_point {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    {χ : ℝ → ℝ} {κ c₀ c Λ₀ Λ Λ₁ K c' : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (hN : 2 ≤ N) (hρ : 8 * scRho N ≤ scRf N)
    (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hdata : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hc : 0 < c) (hc' : c' ≤ 1 / (8 * (1 + Real.exp (max 1 Cf))))
    {i j k : Fin N} (hr : RegPair F L Z K c' S i j) (hk : k ∈ (S.erase i).erase j)
    (back : Bool) (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :
    ‖F.KR ((F.rel L.I.a (Z L.I.a) i k t).1 + U i t - U k t) -
      F.KR (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤
    (8 * max 1 (Bs 1)) * (L.ℓ * (err F L Z U i + err F L Z U k)) *
      ((scRf N + ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1‖) ^ 3)⁻¹ := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hp _
  have ht' : t ∈ Icc F.α F.θ :=
    ⟨hdata.ok.start.trans (hdata.ok.order.trans ht.1),ht.2.trans hdata.ok.stop⟩
  have hU (l : Fin N) : ‖U l t‖ ≤ scRf N / 8 := by
    refine (hdata.vary l t ht).trans ?_
    exact (mul_le_of_le_one_left (show 0 ≤ scRho N from Real.rpow_nonneg hp.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hc.le))).trans (by linarith)
  have hflow (l : Fin N) := pth_regular_flow F L Z P Bs T pad Cf cf Λ₀ hN
    (hsetup false) hdata.ok hdata.sol l t ⟨hdata.ok.order.trans ht.1,ht.2⟩
  have hsep := pth_regular_sep hR.le (by positivity) hc' hr hk back t ht' hflow
  let X := (F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1
  have hx : X = (F.rel L.I.a (Z L.I.a) i k t).1 ∨ X = (F.rel L.I.b (Z L.I.b) i k t).1 := by
    cases back
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hball := pth_regular_ball hR.le (hU i) (hU k) X hx hsep
  have hδ := pth_suffix_error F L Z U P Bs T pad Cf cf Λ₀ hN hsetup hdata.ok
    hdata.vary_cont i k t ht
  refine (pth_regular_kernel (hsetup back).ok.trunc hR _ _ X hball.1 hball.2).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (max_le_max_right (Bs 1) zero_le_one)
      (by norm_num)) hδ (norm_nonneg _) (by positivity)) (by positivity)

end ChaosF.Proofs
