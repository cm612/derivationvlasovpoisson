module

public import ChaosF.Section7.Proofs.HatErrE7
public import ChaosF.Section7.Proofs.HatErrE2
public import ChaosF.Section7.Proofs.HatErrD4

/-! # hat_error piece (E6): the mean field for back = true, and the shift of the mean field

No side hypotheses are added beyond `InTime` and `0 < h ≤ 1`, which hold in the situation of `hte_hat`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- (E6) mean field for back = true: the external force along the physical path against the Vlasov path from `a`
(`C h² dvv_i`), and the shift of the marks at `a` (`C h R`). -/
theorem hte_E6 (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (c₀ Cl : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ c Λ Λ₁ : ℝ) (Zh : Config N) (ξ : Fin N → Pos),
      0 < c → N₀ ≤ N → (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) → L.Outer →
      PathData F L Z U χ κ c₀ c (Cl * logScale N ^ ml) Λ Λ₁ m₁ S₀ S → (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ →
      U = Uhat F L χ Zh (Z L.I.a) → L.I.InTime F.E.T → 0 < L.I.h → L.I.h ≤ 1 → ∀ i ∈ S,
      (∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path (L.I.from' true) (Z (L.I.from' true)) i u).1 -
          ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1‖ ≤ K * (L.I.h ^ 2 * dvv F L Z i)) ∧
      (∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
          ChaosF.E F.E.f u (F.path L.I.a Zh i u).1‖ ≤ K * (L.I.h * scRf N)) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * |Cf| + |Cf| * (1 + Real.exp (max 1 Cf)) + 1 := ⟨_, rfl⟩
  have hCs0 : 0 < 1 + Real.exp (max 1 Cf) := by linarith [Real.exp_pos (max 1 Cf)]
  have hKpos : 0 < K := by
    rw [hKdef]
    have := mul_nonneg (abs_nonneg Cf) hCs0.le
    linarith [abs_nonneg Cf]
  have hK2 : 2 * |Cf| ≤ K := by rw [hKdef]; nlinarith [mul_nonneg (abs_nonneg Cf) hCs0.le]
  have hK1 : |Cf| * (1 + Real.exp (max 1 Cf)) ≤ K := by rw [hKdef]; linarith [abs_nonneg Cf]
  refine ⟨K, hKpos, 0, ?_⟩
  intro N F L Z U S₀ S κ c Λ Λ₁ Zh ξ hc hN hF hLo hPD hξ hZa hU hI hh hh1 i hi
  have hE : F.E.Good pad Cf cf := (hF false).env
  have hsol : F.E.Solution Z := hPD.sol
  have hlen : L.I.b - L.I.a ≤ L.I.h := hPD.ok.len
  have hab := hI.order
  have ha := hI.start
  have hb := hI.stop
  have hp := hE.data.pad_pos
  have hCf : 0 < Cf := hE.data.C_pos
  have hR0 : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  refine ⟨?_, ?_⟩
  · have h1 := hte_mean F L Z hE hsol hI hh hlen i true
    have e : ∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path (L.I.from' true) (Z (L.I.from' true)) i u).1 -
          ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1‖ =
        ∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
          ChaosF.E F.E.f u (F.path (L.I.from' true) (Z (L.I.from' true)) i u).1‖ :=
      intervalIntegral.integral_congr fun u _ => norm_sub_rev _ _
    rw [e]
    have hd : 0 ≤ L.I.h ^ 2 * dvv F L Z i := mul_nonneg (sq_nonneg _) (hte_dvv_nonneg F L Z i)
    calc _ ≤ 2 * Cf * L.I.h ^ 2 * dvv F L Z i := h1
      _ = (2 * Cf) * (L.I.h ^ 2 * dvv F L Z i) := by ring
      _ ≤ K * (L.I.h ^ 2 * dvv F L Z i) := mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cf]) hd
  · have hwin : ∀ u ∈ Icc L.I.a L.I.b, u ∈ paddedWindow F.E.T pad := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hK' : 0 ≤ Cf * (1 + Real.exp (max 1 Cf)) := mul_nonneg hCf.le hCs0.le
    have hpt : ∀ u ∈ Icc L.I.a L.I.b, ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
          ChaosF.E F.E.f u (F.path L.I.a Zh i u).1‖ ≤ Cf * ((1 + Real.exp (max 1 Cf)) * scRf N) := by
      intro u hu
      have hl := dns_E_lip hE.data (hwin u hu) (F.path L.I.a (Z L.I.a) i u).1 (F.path L.I.a Zh i u).1
      have hd1 : ∀ k : Fin N, ‖((Zh k).1 - scRf N • ξ k) - (Zh k).1‖ ≤ scRf N := fun k => by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hR0]
        exact mul_le_of_le_one_right hR0 (hξ k)
      have hk : ‖(Z L.I.a i).1 - (Zh i).1‖ ≤ scRf N := by
        have hsk : Z L.I.a i = ((Zh i).1 - scRf N • ξ i, (Zh i).2) := by rw [hZa]; rfl
        rw [hsk]
        exact hd1 i
      have h2 : ‖Z L.I.a i - Zh i‖ ≤ scRf N := by
        have hsk : Z L.I.a i = ((Zh i).1 - scRf N • ξ i, (Zh i).2) := by rw [hZa]; rfl
        rw [hsk, Prod.norm_def]
        apply max_le
        · exact hd1 i
        · simp [hR0]
      have hs := hte_shift_path F.E hE L.I.a u (scRf N) ha hu.1 (by linarith [hu.2, hlen, hh1])
        (le_trans hu.2 hb) (le_trans hab hb) hR0 (Z L.I.a i) (Zh i) hk h2
      calc _ ≤ Cf * ‖(F.path L.I.a (Z L.I.a) i u).1 - (F.path L.I.a Zh i u).1‖ := hl
        _ ≤ Cf * ((1 + Real.exp (max 1 Cf)) * scRf N) := mul_le_mul_of_nonneg_left hs hCf.le
    have hint := hte_int_mono hab (continuousOn_const) (fun u _ => norm_nonneg _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    calc _ ≤ _ := hint
      _ ≤ L.I.h * (Cf * ((1 + Real.exp (max 1 Cf)) * scRf N)) := by
          exact mul_le_mul_of_nonneg_right hlen (mul_nonneg hCf.le (mul_nonneg hCs0.le hR0))
      _ = (Cf * (1 + Real.exp (max 1 Cf))) * (L.I.h * scRf N) := by ring
      _ ≤ K * (L.I.h * scRf N) := mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (le_abs_self Cf) hCs0.le) hK1) (mul_nonneg hh.le hR0)

end S7

end ChaosF
