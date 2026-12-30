module

public import ChaosF.Section7.Proofs.HatPropPartnerBound
public import ChaosF.Section7.Proofs.ArrDirectBound
public import ChaosF.Section7.Proofs.HatStrongBoundaryFine

/-! # Direct partner: reuse the ordinary weighted test on the small shells -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- On all shells up to the coarse radius, the actual translated fine hit
can be tested at κ+1 without changing either the weight or the past radius.
This works for both pair and three-label direct prices. -/
theorem w2_hat_partner_bound_small (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0 ≤ κ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ N₀, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ k, ‖ξ k‖ ≤ 1) →
      ∀ (S₁ S : Finset (Fin N)), S ⊆ S₁ → F.Coarse L.I.a Zh 20 (Cc*logScale N^mc) S₁ →
      let Z := shift Zh ξ
      let Y := arr_hat_y F L χ Zh Z
      ∀ {n : ℕ} (X : (Fin (n+2) → Phase) → ℝ) (M C : ℝ),
      arr_DBound F L false Z (κ+1) C S X M →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ U : Finset (Fin (n+2) → Fin N),
        (∀ e ∈ U, Function.Injective e ∧ (∀ i, e i ∈ S) ∧
          Fine F L false Z Y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
          L.I.pr F.E false (Z (e 0)) (Z (e 1)) ∈ Icc (scRdir N) (dPlus L.I.h N) ∧
          L.I.pr F.E false (Z (e 0)) (Z (e 1)) ≤ scRf N ∧
          X (fun i => Z (e i)) ∈ Icc (scTau N^2) 1) →
        ∀ D : ℕ, (∀ w, (U.filter fun e => ∃ i, e i = w).card ≤ D) →
        charge N/z^2 * ∑ e ∈ U, L.I.pb F.E false (Z (e 0)) (Z (e 1)) * X (fun i => Z (e i)) ≤
          C*M*D := by
  obtain ⟨N₀,H⟩ := w2_hat_strong_boundary_eventual P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  refine ⟨N₀,?_⟩
  intro F N L hN hF hOut Zh ξ hξ S₁ S hSS hC Z Y n X M C hBound z hz U hU D hD
  apply hBound z hz U ?_ D hD
  intro e he
  obtain ⟨hi,hmem,hfine,hpast,hco,hX⟩ := hU e he
  exact ⟨hi,hmem,H F N L hN hF hOut Zh ξ hξ S₁ hC (e 0) (hSS (hmem 0)) (e 1) (hSS (hmem 1))
    _ ⟨hpast.1,hco⟩ z hz le_rfl hfine,hpast,hX⟩

end ChaosF.Proofs
