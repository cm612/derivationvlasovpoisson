module

public import ChaosF.Section7.Proofs.PthCompareUnpack
public import ChaosF.Section7.Proofs.PthCompareDirect

/-! # Five contributions to the displacement on a visited shell -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
  (S : Finset (Fin N))

noncomputable def pth_x_omit_suf : Bool → ℝ → Fin N → Fin N → ℝ :=
  fun _ _ i j => L.ℓ * (sufDiff F L Z U Sᶜ i j + sufDiff F L Z U Sᶜ j i)

noncomputable def pth_x_omit_step : Bool → ℝ → Fin N → Fin N → ℝ :=
  fun back _ i j => L.ℓ * (stepRem F L Z back Sᶜ i j + stepRem F L Z back Sᶜ j i + pastDiff F L Z Sᶜ i j + pastDiff F L Z Sᶜ j i)

noncomputable def pth_x_prop : Bool → ℝ → Fin N → Fin N → ℝ :=
  fun back _ i j => L.Ltime * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k) + Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) j k * (dvv F L Z j + dvv F L Z k))

noncomputable def pth_x_err : Bool → ℝ → Fin N → Fin N → ℝ :=
  fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k))

noncomputable def pth_x_cost (κ Λ : ℝ) (b : Bool) (z : ℝ) (i j : Fin N) : ℝ :=
  pth_x_omit_suf F L Z U S b z i j + pth_x_omit_step F L Z S b z i j +
  Λ * pth_x_prop F L Z S b z i j + Λ * pth_x_err F L Z U S b z i j +
  2 * pth_direct_sup F L Z U b κ z i j

end ChaosF.Proofs
