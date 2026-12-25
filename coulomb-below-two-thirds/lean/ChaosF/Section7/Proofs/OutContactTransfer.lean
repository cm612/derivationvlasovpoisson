module

public import ChaosF.Section7.Proofs.OutContactTests
public import ChaosF.Section4.Proofs.RegularContactGraph
public import ChaosF.Section4.Proofs.RegularSeeds

/-! Transfer of contact allowances and exceptions at the longer step scales. -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset Classical

theorem out_contact_transfer {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (δ Λ A : ℝ) (m : ℕ) (S : Finset (Fin N)) (hΛ : 0 ≤ Λ) (hA : 1 ≤ A)
    (hh : 0 ≤ I.h) (hd : 0 < I.d) (hp : likelihoodScale N + (I.touched Z).card ≤ A * I.P)
    (hs : ({I with P := likelihoodScale N + (I.touched Z).card} : Step N).IsContactList E Z δ Λ m S) :
    I.IsContactList E Z δ (Λ * A) m S := by
  have hcoef : Λ ≤ Λ * A := le_mul_of_one_le_right hΛ hA
  have hpay : Λ * (likelihoodScale N + (I.touched Z).card) ≤ Λ * A * I.P := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hΛ
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hrow := mul_le_mul_of_nonneg_right hcoef
    (div_nonneg (mul_nonneg hh hq) (pow_nonneg hd.le 3))
  refine ⟨⟨hs.list.closed, hs.list.avoid, hs.list.bounded, hs.list.speed, hs.list.missing.trans hpay⟩,
    hs.error, hs.visit, ?_, ?_, ?_, hs.omitted.trans hpay⟩
  · intro u hu x
    have h := hs.ball u hu x
    exact ⟨h.1.trans hcoef, fun b => (h.2 b).trans hcoef⟩
  · intro u hu x
    have h := hs.small_ball u hu x
    exact ⟨h.1.trans hcoef, fun b => (h.2 b).trans hcoef⟩
  · intro i hi
    have h := hs.rows i hi
    exact ⟨h.1.trans hrow, fun b => (h.2 b).trans hrow⟩

theorem out_contact_exceptions {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (R Λ : ℝ) (m : ℕ) (ht : I.InTime E.T) (hN : 2 ≤ N) (hh : 0 < I.h) (hh1 : I.h ≤ 1)
    (hd : 0 < I.d) (hsc : (N : ℝ) * I.h * I.d ^ 2 ≤ 1) (hΛ : 1 ≤ Λ)
    (hdata : out_ContactData (Z I.a) I.h I.d R Λ m)
    (hpos : ∀ i ∉ I.J, ∀ u ∈ Set.Icc I.a I.b,
      ‖(Z u i).1 - ((Z I.a i).1 + (u - I.a) • (Z I.a i).2)‖ ≤ I.d)
    (hv : ∀ i, i ∉ I.J → ‖(Z I.a i).2‖ ≤ logScale N ^ 2 →
      ∀ u ∈ Set.Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2) :
    ∃ Ex : Finset (Fin N), (Ex.card : ℝ) ≤ (2 + 5 * (m : ℝ)) * Λ ^ 2 * likelihoodScale N ∧
      ∀ i, i ∉ I.J → i ∉ Ex → (I.regComp Z i).card ≤ m ∧
        ∀ u ∈ Set.Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2 := by
  obtain ⟨D, hD, hTube⟩ := hdata.tube
  unfold out_ContactTube at hTube
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨hFast, hSeed⟩ := regular_seed_count I.h I.d hN hh hh1 hd (Z I.a) D Λ Λ 0
    hΛ₀ hΛ₀ hdata.box hdata.fast (by simpa only [pow_zero, mul_one] using hD)
    hsc (by simpa only [pow_zero, mul_one] using hTube)
  rw [pow_zero, mul_one] at hSeed
  obtain ⟨Ex, hEx, hGood⟩ := regular_contact_exceptions I Z ht hd D m hpos
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hΛ₂ : Λ ≤ Λ ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hΛ₀.le hΛ
  have hFast' := hFast.trans (mul_le_mul_of_nonneg_right hΛ₂ hp)
  have hBig' := hdata.big.trans (le_mul_of_one_le_left hp (hΛ.trans hΛ₂))
  have hSeed' : ((regularSeeds I.h I.d (Z I.a) D).card : ℝ) ≤ 5 * Λ ^ 2 * likelihoodScale N :=
    hSeed.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hΛ₂]) hp)
  refine ⟨Ex, ?_, ?_⟩
  · have hEx' : (Ex.card : ℝ) ≤ ((regularFast (Z I.a)).card : ℝ) +
        ((univ.filter fun i => m < (regGraphGroup (S4.flightGraph (50 * I.d) (-I.h) I.h (Z I.a)) i).card).card : ℝ) +
          (m : ℝ) * ((regularSeeds I.h I.d (Z I.a) D).card : ℝ) := by exact_mod_cast hEx
    exact hEx'.trans ((add_le_add (add_le_add hFast' hBig')
      (mul_le_mul_of_nonneg_left hSeed' (Nat.cast_nonneg m))).trans_eq (by ring))
  · intro i hi hExi
    obtain ⟨hc, hspeed⟩ := hGood i hExi
    exact ⟨hc, hv i hi (hspeed i (by simp [Step.regComp]))⟩

end ChaosF.Proofs
