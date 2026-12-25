module

public import ChaosF.Section7.Proofs.PthOmitTransport
public import ChaosF.Section7.Proofs.PthOmitGroup

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

/-- All shell terms in the omitted-source mass are nonnegative. -/
theorem arr_omit_mass_nonneg {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (X : Config N) (R : Finset ℝ) (w : Phase) (i : Fin N) :
    0 ≤ pth_omit_mass F L b X R w i := by
  classical
  unfold pth_omit_mass
  exact Finset.sum_nonneg fun r _ => by
    split
    · exact inv_nonneg.mpr (sq_nonneg r)
    · exact le_rfl

/-- Integrating the pointwise omitted-source bound costs at most one suffix length. -/
theorem arr_omit_integral {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (b : Bool) (R : Finset ℝ) (S : Finset (Fin N))
    (C : ℝ) (hC : 0 ≤ C) (hb : L.I.b ≤ L.T') (ht : L.T' - L.I.b ≤ scTau N)
    (i j : Fin N)
    (h : ∀ k ∈ Sᶜ, ∀ t ∈ Icc L.I.b L.T',
      ‖F.KR ((F.rel L.I.a (Z L.I.a) i k t).1 + U i t - U k t) -
          F.KR (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤
        C * ∑ a : Bool, pth_omit_mass F L b (Z (L.I.from' b)) R
          (pth_omit_launch F L Z b a k) i) :
    sufDiff F L Z U Sᶜ i j ≤ charge N * scTau N * C *
      pth_omit_load F L b (Z (L.I.from' b))
        (Finset.univ ×ˢ Sᶜ : Finset (Bool × Fin N)) (fun p => pth_omit_launch F L Z b p.1 p.2) R i := by
  let mass := fun (a : Bool) (k : Fin N) =>
    pth_omit_mass F L b (Z (L.I.from' b)) R (pth_omit_launch F L Z b a k) i
  let G := fun k => ∑ a : Bool, mass a k
  let f := fun (k : Fin N) (t : ℝ) =>
    ‖F.KR ((F.rel L.I.a (Z L.I.a) i k t).1 + U i t - U k t) -
      F.KR (F.rel L.I.b (Z L.I.b) i k t).1‖
  have hm (a : Bool) (k : Fin N) : 0 ≤ mass a k := arr_omit_mass_nonneg F L b _ R _ i
  have hG (k : Fin N) : 0 ≤ G k := Finset.sum_nonneg fun a _ => hm a k
  have hτ : 0 ≤ scTau N := (sub_nonneg.mpr hb).trans ht
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hInt (k : Fin N) (hk : k ∈ Sᶜ) : (∫ t in L.I.b..L.T', f k t) ≤
      scTau N * (C * G k) := by
    by_cases hf : IntervalIntegrable (f k) volume L.I.b L.T'
    · calc
        _ ≤ ∫ _t in L.I.b..L.T', C * G k :=
          intervalIntegral.integral_mono_on hb hf intervalIntegrable_const (h k hk)
        _ = (L.T' - L.I.b) * (C * G k) := by
          rw [intervalIntegral.integral_const]
          rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (mul_nonneg hC (hG k))
    · rw [intervalIntegral.integral_undef hf]
      exact mul_nonneg hτ (mul_nonneg hC (hG k))
  have hsub : ((Sᶜ.erase i).erase j) ⊆ Sᶜ :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  change charge N * (∑ k ∈ (Sᶜ.erase i).erase j, ∫ t in L.I.b..L.T', f k t) ≤ _
  calc
    _ ≤ charge N * ∑ k ∈ (Sᶜ.erase i).erase j, scTau N * (C * G k) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hInt k (hsub hk)) hq
    _ ≤ charge N * ∑ k ∈ Sᶜ, scTau N * (C * G k) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
          mul_nonneg hτ (mul_nonneg hC (hG k)))) hq
    _ = charge N * scTau N * C * ∑ k ∈ Sᶜ, G k := by
      simp only [← Finset.mul_sum, mul_assoc]
    _ = _ := by
      unfold pth_omit_load G mass
      rw [Finset.sum_product, Finset.sum_comm]

end ChaosF.Proofs
