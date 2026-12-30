module

public import ChaosF.Section7.Proofs.OutOTailTest
public import ChaosF.Section7.Proofs.OutOConstant
public import ChaosF.Section7.Proofs.OutONear
public import ChaosF.Section7.Proofs.PdoA

/-! # A common array witness for the outer tests -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

def out_o_Matrix (κ : ℝ) : arr_Query :=
  fun F L b Z Λ _ c S₀ S => L.Outer → RList F L b Z Λ S₀ →
    ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), ∀ sl : Fin L.nn → ℝ, DevBound F L b Z Λ S₀ sl →
      scTau L.nn * ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E b (Z i) (Z j)),
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j,
          Tw F L b Z (Icc L.I.b L.T') i k *
          (matT F L b Z (rr L) S₀ sl i + matT F L b Z (rr L) S₀ sl k) ≤ tiny L c

theorem out_o_assemble (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hmat : OnArray P Bs T pad Cf cf (a+1) (out_o_Matrix κ)) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ _ c S₀ S => L.Outer → RList F L b Z Λ S₀ →
      OutTests F L χ b Z (ypos F L b Z) κ Λ c S₀ S := by
  have ht := out_o_tail_test P hP Bs T pad Cf cf κ (a+1+1+1) χ hχ hκ (by linarith)
  have hn := out_o_near_test P hP Bs T pad Cf cf κ (a+1+1+1) hκ (by linarith)
  have hu := out_o_unit P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  have hrest : OnArray P Bs T pad Cf cf (a+1) fun F L b Z Λ _ c S₀ S =>
      c = eta ∧ (L.Outer → ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        scTau L.nn * out_o_sum F L b Z (ypos F L b Z) κ z S (fun i _ k =>
          max 0 (‖jimp F L χ (L.I.from' b) Z i‖ - T0 L) +
          max 0 (‖jimp F L χ (L.I.from' b) Z k‖ - T0 L) + Drow F L b Z i + Drow F L b Z k) ≤ tiny L c ∧
        scTau L.nn * out_o_sum F L b Z (ypos F L b Z) κ z S (fun _ _ _ => L.I.h*scRf L.nn) ≤ tiny L c ∧
        scTau L.nn * ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E b (Z i) (Z j)),
          Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
            ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k *
              out_o_near_term F L b Z S₀ Λ i j k ≤ tiny L c) := by
    intro Cl ml Ct mt
    obtain ⟨C,_,hC,_,m,n,hgood⟩ := arr_collect (arr_collect ht hn) hu Cl ml Ct mt
    obtain ⟨n',hconst⟩ := out_o_constant C m
    refine ⟨C,eta,hC,by norm_num [eta],m,n+n',?_⟩
    intro F N L b hN h hok
    obtain ⟨G,hG,hret⟩ := hgood F N L b (by omega) h hok
    refine ⟨G,hG,?_⟩
    intro Z hZ S₀ hpr hr
    obtain ⟨O,hO,hkeep⟩ := hret Z hZ S₀ hpr hr
    refine ⟨O,hO,?_⟩
    intro S hS
    obtain ⟨⟨_,_,_,_,⟨_,_,_,_,h₁⟩,_,_,_,_,h₂⟩,_,hB,_,_,h₃⟩ := hkeep S hS
    refine ⟨rfl,?_⟩
    intro ho z hz
    refine ⟨h₁ ho z hz, hconst (by omega) F L b Z _ κ S ho ?_ z hz, h₂ ho z hz⟩
    intro v hv
    have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (h₃ v hv).trans (mul_le_mul_of_nonneg_right hB.2 (by positivity))
  refine arr_join hrest hmat ?_
  intro N hN F L b Z Λ A B C c d S₀ S _ hh _ _ _ _ _ _ _ _ _ hr hm ho hl
  have h₁ := pdo_tiny_mono L (min_le_left c d) hN hh
  have h₂ := pdo_tiny_mono L (min_le_right c d) hN hh
  exact ⟨fun z hz => (hr.2 ho z hz).1.trans h₁, fun z hz => (hr.2 ho z hz).2.1.trans h₁,
    fun z hz => (hr.2 ho z hz).2.2.trans h₁,
    fun z hz sl hs => (hm ho hl z hz sl hs).trans h₂⟩

end ChaosF.Proofs
