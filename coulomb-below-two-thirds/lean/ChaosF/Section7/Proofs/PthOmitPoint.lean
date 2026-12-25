module

public import ChaosF.Section7.Proofs.ArrOmitMass
public import ChaosF.Section7.Proofs.PthOmitTransport
public import ChaosF.Section7.Proofs.PthLargeFlow

/-! # Pointwise control of an omitted source from either launch -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_omit_point {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ e : ℝ) (hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ)
    (hZ : F.E.Solution Z) (he : (1 + Real.exp (max 1 Cf)) * e ≤ 1)
    (b : Bool) (R : Finset ℝ) (hpos : ∀ r ∈ R, 0 < r) (hone : 1 ∈ R)
    (hcover : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ r ∈ R, x ≤ r ∧ r ≤ 2 * max (scRf N) x)
    (i k : Fin N) (hi : scTau N * dvv F L Z i ≤ e * scRf N)
    (t : ℝ) (ht : t ∈ Icc F.α F.θ) (hui : ‖U i t‖ ≤ scRf N) (huk : ‖U k t‖ ≤ scRf N) :
    ‖F.KR ((F.rel L.I.a (Z L.I.a) i k t).1 + U i t - U k t) -
      F.KR (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤
      (64 * max 1 (Bs 0)) *
        ∑ a : Bool, pth_omit_mass F L b (Z (L.I.from' b)) R (pth_omit_launch F L Z b a k) i := by
  let X := fun a l => (F.path (L.I.from' a) (Z (L.I.from' a)) l t).1
  let v₀ := X false i - X false k + U i t - U k t
  let v₁ := X true i - X true k
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hflow : ‖X true i - X false i‖ ≤ scRf N := by
    have h := pth_large_flow_one F L Z P Bs T pad Cf cf Λ hN (hF false) ho hZ i t ht
    refine h.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hR.le he
  have hmove (a : Bool) : ‖X b i - X a i‖ ≤ scRf N := by
    cases b <;> cases a
    · simpa using hR.le
    · rwa [norm_sub_rev]
    · exact hflow
    · simpa using hR.le
  have hmass (a : Bool) (v : Pos) (hv : ‖(X b i - X a k) - v‖ ≤ 3 * scRf N) :=
    arr_omit_mass F L b (Z (L.I.from' b)) (pth_omit_launch F L Z b a k) R
      (hF b).ok.trunc hR hpos hone hcover i t ht v (by
        rw [(pth_omit_transport F L Z P Bs T pad Cf cf Λ hN hF ho b a k).1 t ht]
        exact hv)
  have hv₀ : ‖(X b i - X false k) - v₀‖ ≤ 3 * scRf N := by
    rw [show X b i - X false k - v₀ = (X b i - X false i) - U i t + U k t by dsimp only [v₀]; abel]
    have ha := norm_add_le (X b i - X false i - U i t) (U k t)
    have hb := norm_sub_le (X b i - X false i) (U i t)
    linarith [hmove false]
  have hv₁ : ‖(X b i - X true k) - v₁‖ ≤ 3 * scRf N := by
    rw [show X b i - X true k - v₁ = X b i - X true i by dsimp only [v₁]; abel]
    linarith [hmove true, hR.le]
  change ‖F.KR v₀ - F.KR v₁‖ ≤ _
  refine (norm_sub_le _ _).trans ((add_le_add (hmass false v₀ hv₀) (hmass true v₁ hv₁)).trans_eq ?_)
  rw [Fintype.sum_bool]
  ring

end ChaosF.Proofs
