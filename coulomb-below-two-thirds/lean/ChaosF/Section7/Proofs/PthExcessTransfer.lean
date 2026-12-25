module

public import ChaosF.Section7.Proofs.PthLargeFlow
public import ChaosF.Section7.Proofs.PthExcessFlow

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

/-- A third-label encounter within four cutoff radii remains within five on the other launch. -/
theorem pth_excess_transfer {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ₀) (hz : F.E.Solution Z)
    (S : Finset (Fin N)) (K e : ℝ) (he : 0 ≤ e)
    (hs : (1 + Real.exp (max 1 Cf)) * e ≤ 1 / 8)
    (i j : Fin N) (hr : RegPair F L Z K e S i j) (k : Fin N)
    (hk : k ∈ (S.erase i).erase j) (a b : Bool) (t : ℝ) (ht : t ∈ Icc F.α F.θ)
    (hx : ‖(F.rel (L.I.from' a) (Z (L.I.from' a)) i k t).1‖ ≤ 4 * scRf N) :
    ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i k t).1‖ ≤ 5 * scRf N ∧
      scTau N * (dvv F L Z i + dvv F L Z k) ≤ 6 * e * scRf N := by
  obtain ⟨hkj, hki, hkS⟩ := (Finset.mem_erase.mp hk).imp_right Finset.mem_erase.mp
  let C := 1 + Real.exp (max 1 Cf)
  let R := scRf N
  let τ := scTau N
  let D := dvv F L Z i + dvv F L Z k
  have hR : 0 ≤ R := (powScale_pos _ (by omega : 0 < N)).le
  have hC : 0 ≤ C := by unfold C; positivity
  have hk' := hr.third i (by simp) k hkS hki hkj a t ht
  have hD : τ * D ≤ 6 * e * R := by
    calc
      _ = τ * dvv F L Z i + τ * dvv F L Z k := by unfold D; ring
      _ ≤ e * R + e * (R + ‖(F.rel (L.I.from' a) (Z (L.I.from' a)) i k t).1‖) :=
        add_le_add hr.small.1 hk'
      _ ≤ e * R + e * (R + 4 * R) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) he)
      _ = _ := by ring
  refine ⟨?_, hD⟩
  calc
    _ ≤ ‖(F.rel (L.I.from' a) (Z (L.I.from' a)) i k t).1‖ +
        C * (τ * dvv F L Z i + τ * dvv F L Z k) :=
      pth_large_flow F L Z P Bs T pad Cf cf Λ₀ hN h hok hz i k b a t ht
    _ = ‖(F.rel (L.I.from' a) (Z (L.I.from' a)) i k t).1‖ + C * (τ * D) := by
      unfold D
      ring
    _ ≤ 4 * R + C * (6 * e * R) := add_le_add hx (mul_le_mul_of_nonneg_left hD hC)
    _ = 4 * R + (C * e) * (6 * R) := by ring
    _ ≤ 4 * R + (1 / 8 : ℝ) * (6 * R) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (show 0 ≤ 6 * R by positivity))
    _ ≤ _ := by linarith

/-- The marker support controls the relative mismatch by the short marker time. -/
theorem pth_excess_short {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ₀) (hz : F.E.Solution Z)
    (i k : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ) (hm : L.Em t ≠ 0) :
    ‖(F.rel L.I.a (Z L.I.a) i k t).1 - (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤
      4 * L.h' * ((1 + Real.exp (max 1 Cf)) * (dvv F L Z i + dvv F L Z k)) := by
  rw [norm_sub_rev]
  simp only [Pred.rel, Prod.fst_sub]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add
    (pth_excess_local F L Z P Bs T pad Cf cf Λ₀ hN h hok hz i t ht hm)
    (pth_excess_local F L Z P Bs T pad Cf cf Λ₀ hN h hok hz k t ht hm)).trans_eq (by ring))

end ChaosF.Proofs
