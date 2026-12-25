module

public import ChaosF.Section7.Proofs.PthOmitGroup
public import ChaosF.Section7.Proofs.PthOmitLaunchSum
public import ChaosF.Section7.Proofs.PthOmitSymm
public import ChaosF.Section7.Proofs.PthRegularFlow

/-! # The common exceptional set for both orientations and both arrays -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
    (κ K e : ℝ) (S : Finset (Fin N)) (R : Finset ℝ)

def pth_omit_single (b : Bool) :=
  pth_omit_out F L b (Z (L.I.from' b)) (yv F L Z U b) κ
    (Finset.univ ×ˢ Sᶜ : Finset (Bool × Fin N))
    (fun p => pth_omit_launch F L Z b p.1 p.2) R

def pth_omit_Q := pth_omit_both (pth_omit_single F L Z U κ S R)

noncomputable def pth_omit_Y (b : Bool) :=
  pth_omit_load F L b (Z (L.I.from' b))
    (Finset.univ ×ˢ Sᶜ : Finset (Bool × Fin N))
    (fun p => pth_omit_launch F L Z b p.1 p.2) R

theorem pth_omit_select (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {χ : ℝ → ℝ} {c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ : Finset (Fin N)}
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ₁) (hR : ∀ r ∈ R, scRf N ≤ r ∧ r ≤ 2) :
    let B := 4 * (1 + |Cf|) * Λ₁ ^ 2 * L.I.P
    let Q := pth_omit_Q F L Z U κ S R
    pth_total S Q (fun _ _ => 1) ≤ 4 * (2 * R.card * B) ∧
    ∀ b, ∀ z ∈ Icc (F.E.ε N) (scRho N),
      pth_total S (Kept F L Z K e S Q) (fun i j =>
        pth_W F L Z U κ b z i j * pth_omit_Y F L Z S R b i) ≤
          4 * R.card * N * scTau N * B := by
  intro B Q
  obtain ⟨hh,_,_,hτ₁⟩ := pth_regular_flow_scales hN L h.ok.level
  have hab := h.ok.start.trans (h.ok.order.trans (h.ok.suffix.trans h.ok.stop))
  have hg (b : Bool) := pth_omit_group F L b (Z (L.I.from' b)) (yv F L Z U b) κ S
    (Finset.univ ×ˢ Sᶜ : Finset (Bool × Fin N))
    (fun p => pth_omit_launch F L Z b p.1 p.2) R hN (h.tests b).tubes (h.tests b).visits
    hΛ hκ hτ₁ hab (hF b).ok.length hR
    (pth_omit_launch_sum F L Z P Bs T pad Cf cf Λ hN hF h hΛ hh b)
  refine ⟨pth_omit_both_count S (pth_omit_single F L Z U κ S R) (fun b => (hg b).1),?_⟩
  exact fun b => (hg b).2 _ (fun i j hk hex => hk.1 ⟨b,.inl hex⟩)

end ChaosF.Proofs
