module

public import ChaosF.Section7.Proofs.OutOImpSum

/-! # The complete outer tail, with both derivatives and both impulse excesses -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set

theorem out_o_tail_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ _ _ _ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), scTau L.nn *
        out_o_sum F L b Z (ypos F L b Z) κ z S (fun i _ k =>
          max 0 (‖jimp F L χ (L.I.from' b) Z i‖ - T0 L) +
          max 0 (‖jimp F L χ (L.I.from' b) Z k‖ - T0 L) + Drow F L b Z i + Drow F L b Z k)
          ≤ tiny L eta := by
  have hi := out_o_imp_test P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  have hd := out_o_drow_test P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc,m,n,hgood⟩ := arr_collect hi hd Cl ml Ct mt
  obtain ⟨n',hsc⟩ := out_o_scale (C+C) m (by positivity)
  refine ⟨C,c,hC,hc,m,n+n',?_⟩
  intro F N L b hn h hok
  obtain ⟨G,hG,hret⟩ := hgood F N L b (by omega) h hok
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hpr hr
  obtain ⟨O,hO,ht⟩ := hret Z hZ S₀ hpr hr
  refine ⟨O,hO,?_⟩
  intro S hS ho z hz
  obtain ⟨⟨A,hA,_,_,h₁⟩,B,hB,_,_,h₂⟩ := ht S hS
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hu : 0 ≤ out_o_budget L := by unfold out_o_budget; positivity
  refine le_trans ?_ (hsc (by omega) L ho)
  apply mul_le_mul_of_nonneg_left _ hτ
  let I := fun i => max 0 (‖jimp F L χ (L.I.from' b) Z i‖ - T0 L)
  have he (i k) : I i + I k + Drow F L b Z i + Drow F L b Z k =
      I i + I k + (Drow F L b Z i + Drow F L b Z k) := add_assoc _ _ _
  change out_o_sum F L b Z _ κ z S (fun i _ k =>
    I i + I k + Drow F L b Z i + Drow F L b Z k) ≤ _
  simp_rw [he]
  rw [out_o_sum_add,add_mul C C,add_mul]
  exact add_le_add ((h₁ ho z hz).trans (mul_le_mul_of_nonneg_right hA.2 hu))
    ((h₂ ho z hz).trans (mul_le_mul_of_nonneg_right hB.2 hu))

end ChaosF.Proofs
