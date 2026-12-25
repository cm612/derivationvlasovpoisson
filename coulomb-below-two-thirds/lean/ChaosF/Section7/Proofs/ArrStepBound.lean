module

public import ChaosF.Section7.Proofs.PthShortPair
public import ChaosF.Section4.Proofs.PointwiseDev

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

/-- The same full-force differences bound the omitted step remainders and the exterior miss. -/
theorem arr_step_bound {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    {U : Fin N → ℝ → Pos} {C : Finset Pos}
    (Bs : ℕ → ℝ) (hE : F.E.Good pad Cf cf) (hχ : RadialCutoff χ)
    (hK : IsTrunc Bs (scRf N) F.KR) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hd : 0 < L.I.d) (hdh : L.I.d ≤ L.I.h)
    (hed : F.E.ε N ≤ L.I.d / 4) (hr : scRf N ≤ L.I.h)
    (hδ : (N : ℝ) ^ (-c₀) * L.I.d ≤ L.I.h)
    (hlog : 2 + logScale N ^ 2 + Cf ≤ logScale N ^ 3 / 8)
    (hM : 8 ≤ logScale N ^ 3)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hcov : ∀ k ∈ Sᶜ, ∀ u ∈ Icc L.I.a L.I.b,
      (∃ v ∈ C, ‖(Z u k).1 - v‖ ≤ L.I.h) ∧
      ∀ a, ∃ v ∈ C, ‖(L.I.ref F.E Z a u k).1 - v‖ ≤ L.I.h)
    (b a : Bool) (i : Fin N) (hi : i ∈ S) (hf : pth_short_far L Z C i)
    (j : Fin N) (hj : j ∈ S) :
    let Y := ∑ r : Bool, ∑ k ∈ Sᶜ, L.I.fdiff F.E Z (F.E.K N) r i k
    stepRem F L Z a Sᶜ i j + pastDiff F L Z Sᶜ i j ≤ 2 * Y ∧
      (∑ r : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) r S₀ i) ≤ 2 * Y := by
  intro Y
  let A := fun (k : Fin N) (t : ℝ) => (Z t i).1 - (Z t k).1
  let B := fun (r : Bool) (k : Fin N) (t : ℝ) =>
    (L.I.ref F.E Z r t i).1 - (L.I.ref F.E Z r t k).1
  let K := F.E.K N
  let D := fun r k t => ‖K (A k t) - K (B r k t)‖
  let W := fun r k => L.I.fdiff F.E Z K r i k
  let Q := fun r => ∑ k ∈ Sᶜ, W r k
  have hpair (r : Bool) (k : Fin N) (hk : k ∈ Sᶜ) (t : ℝ) (htt : t ∈ Icc L.I.a L.I.b) :=
    pth_short_pair F L Z χ Bs hE hχ hK hN ht hh hh₁ hd hdh hed hr hδ hlog hM h hcov b r i hi hf k hk t htt
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hW (r k) : 0 ≤ W r k :=
    intervalIntegral.integral_nonneg ht.order (fun _ _ => mul_nonneg hq (norm_nonneg _))
  have hQ (r) : 0 ≤ Q r := Finset.sum_nonneg fun k _ => hW r k
  have hY : Y = Q false + Q true := by
    dsimp only [Y, Q, W, K]
    rw [Fintype.sum_bool]
    exact add_comm _ _
  have hWeq (r k) : W r k = charge N * (∫ t in L.I.a..L.I.b, D r k t) := by
    unfold W Step.fdiff D A B
    rw [intervalIntegral.integral_const_mul]
  have hei : Sᶜ.erase i = Sᶜ := Finset.erase_eq_of_notMem (by simpa using hi)
  have hej : Sᶜ.erase j = Sᶜ := Finset.erase_eq_of_notMem (by simpa using hj)
  have hstep : stepRem F L Z a Sᶜ i j = Q a := by
    unfold stepRem Q
    rw [hei, hej, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hWeq]
    congr 1
    apply intervalIntegral.integral_congr
    intro t htt
    have hti : t ∈ Icc L.I.a L.I.b := by simpa only [uIcc_of_le ht.order] using htt
    change ‖K (A k t) - F.KR (B a k t)‖ = D a k t
    have hkr : F.KR (B a k t) = K (B a k t) := (hpair a k hk t hti).1
    rw [hkr]
  have hcont (r k) := pointwise_pair_cont hE hN L.I ht Z h.sol r i k
  have hDi (r k) : IntervalIntegrable (D r k) volume L.I.a L.I.b :=
    ((hcont r k).1.sub (hcont r k).2).norm.intervalIntegrable_of_Icc ht.order
  have hpast : pastDiff F L Z Sᶜ i j ≤ Q false + Q true := by
    unfold pastDiff Q
    rw [hei, hej, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    rw [hWeq, hWeq, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hq
    have heq : (∫ t in L.I.a..L.I.b,
        ‖F.KR (F.rel L.I.a (Z L.I.a) i k t).1 - F.KR (F.rel L.I.b (Z L.I.b) i k t).1‖) =
        ∫ t in L.I.a..L.I.b, ‖K (B false k t) - K (B true k t)‖ := by
      apply intervalIntegral.integral_congr
      intro t htt
      have hti : t ∈ Icc L.I.a L.I.b := by simpa only [uIcc_of_le ht.order] using htt
      change ‖F.KR (B false k t) - F.KR (B true k t)‖ = _
      have hkr (r : Bool) : F.KR (B r k t) = K (B r k t) := (hpair r k hk t hti).1
      rw [hkr, hkr]
    rw [heq, ← intervalIntegral.integral_add (hDi false k) (hDi true k)]
    refine intervalIntegral.integral_mono_on ht.order
      (((hcont false k).2.sub (hcont true k).2).norm.intervalIntegrable_of_Icc ht.order)
      ((hDi false k).add (hDi true k)) ?_
    intro t _
    change ‖K (B false k t) - K (B true k t)‖ ≤ D false k t + D true k t
    unfold D
    rw [show K (B false k t) - K (B true k t) =
      (K (A k t) - K (B true k t)) - (K (A k t) - K (B false k t)) by abel]
    simpa only [add_comm] using
      norm_sub_le (K (A k t) - K (B true k t)) (K (A k t) - K (B false k t))
  have hsub : S₀ᶜ.erase i ⊆ Sᶜ :=
    (Finset.erase_subset _ _).trans (Finset.compl_subset_compl.mpr (h.tests b).sub)
  have hmiss (r : Bool) : L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) r S₀ i ≤ Q r := by
    unfold Step.miss Q
    calc
      _ = ∑ k ∈ S₀ᶜ.erase i, W r k := by
        apply Finset.sum_congr rfl
        intro k hk
        unfold W Step.fdiff
        apply intervalIntegral.integral_congr
        intro t htt
        have hti : t ∈ Icc L.I.a L.I.b := by simpa only [uIcc_of_le ht.order] using htt
        have hp := hpair r k (hsub hk) t hti
        let Ko := outForce χ F.E.ζ (F.E.ε N) L.I.d
        have hp₁ : Ko (A k t) = K (A k t) := hp.2.1
        have hp₂ : Ko (B r k t) = K (B r k t) := hp.2.2.1
        change charge N * ‖Ko (A k t) - Ko (B r k t)‖ =
          charge N * ‖K (A k t) - K (B r k t)‖
        rw [hp₁, hp₂]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hW r k)
  constructor
  · rw [hstep, hY]
    cases a <;> linarith only [hpast, hQ false, hQ true]
  · calc
      _ ≤ ∑ r : Bool, Q r := Finset.sum_le_sum fun r _ => hmiss r
      _ ≤ 2 * Y := by
        rw [Fintype.sum_bool, hY]
        linarith only [hQ false, hQ true]

end ChaosF.Proofs
