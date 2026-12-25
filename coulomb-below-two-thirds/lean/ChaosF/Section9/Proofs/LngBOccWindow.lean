module

public import ChaosF.Section9.Proofs.LngBOccBound
public import ChaosF.Section9.Proofs.LngBOccScale
public import ChaosF.Section9.Proofs.LngBVariation

/-! # Part F, Section 9: velocity variation on a short occupation window (L10100–10150) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Physical Pm LaunchTests xT xD xo)
open Set

theorem lngB_occ_window (P : Pm) (hp : 0 < P.C) (hcr : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (D : Block N), LaunchTests P D →
      ∀ {T pad : ℝ} {f : ℝ → Phase → ℝ}, Physical D T pad f → BetaRange D.β →
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ D.tf → b ≤ 3 * sc xT N → 0 < D.ε →
      ∀ S : Finset (Fin N), (∀ j ∈ S, j ∉ D.O) →
      (∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.bar t j).1‖ ≤ 3 * sc xT N * S9.guard D j) →
      (Sᶜ.card : ℝ) ≤ P.CR * likelihoodScale N → b - a ≤ sc (-(3 / 5)) N →
      ∀ i : Fin N, ‖(D.γ b i).2 - (D.γ a i).2‖ ≤ sc xo N / 8 := by
  obtain ⟨N₀, hN₀⟩ := lngB_occ_scale P hp hcr
  refine ⟨N₀, ?_⟩
  intro N hlarge hN D hL T pad f hD hβ a b ha hab hb hb' he S hs hd hc hlen i
  let R := sc (xT + xD) N
  let M := 10000 * P.Lc N * N
  obtain ⟨hfar, hsmall, _, _⟩ := hN₀ N hlarge hN D.β hβ
  have hocc (u : ℝ) (hu : u ∈ Icc a b) :
      ∑ j ∈ S, ((1 + D.r u i j / D.ε) ^ 2)⁻¹ ≤ M * R ^ 3 + 1 := by
    have h := (lngB_occ_bound hN D P hp hL he ⟨ha.trans hu.1, hu.2.trans hb'⟩ S hs
      (fun j hj => hd j hj u hu) i).2
    exact h.trans (add_le_add le_rfl hfar)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hM : 0 ≤ M * R ^ 3 + 1 := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hLc : 0 ≤ P.Lc N := mul_nonneg hp.le
      (pow_nonneg (zero_le_one.trans (st_logScale_one hN)) _)
    have hR : 0 ≤ R := Real.rpow_nonneg hN'.le _
    dsimp only [M]
    positivity
  have hA : 0 ≤ 16 * charge N / D.ε ^ 2 := by positivity
  have hC : 0 ≤ (Sᶜ.card : ℝ) + (M * R ^ 3 + 1) :=
    add_nonneg (Nat.cast_nonneg _) hM
  calc
    _ ≤ (16 * charge N / D.ε ^ 2) * ((Sᶜ.card : ℝ) + (M * R ^ 3 + 1)) * (b - a) :=
      lngB_variation hN D hD ha hab hb i S hocc
    _ ≤ (16 * charge N / D.ε ^ 2) * (P.CR * likelihoodScale N + (M * R ^ 3 + 1)) *
        sc (-(3 / 5)) N :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) hA) hlen
        (sub_nonneg.mpr hab) (mul_nonneg hA (hC.trans (add_le_add hc le_rfl)))
    _ ≤ _ := hsmall

#print axioms lngB_occ_window

end ChaosF.Proofs
