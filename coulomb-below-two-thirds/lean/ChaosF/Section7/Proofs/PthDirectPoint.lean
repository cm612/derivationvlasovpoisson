module

public import ChaosF.Section7.Proofs.PthDirectForce
public import ChaosF.Section7.Proofs.PthDirectImpact
public import ChaosF.Section7.Proofs.PthDirectVisit

/-! # Direct contribution restricted to the visits of one array -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

noncomputable def pth_direct_sup (b : Bool) (κ z : ℝ) (i j : Fin N) :=
  sSup (insert 0 ((fun t => dirImp F L Z i j t) ''
    {t ∈ Icc L.I.b L.T' | ‖yv F L Z U b i j t‖ ≤ κ*z}))

lemma pth_direct_price_nonneg (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (b : Bool)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hok : L.Ok F Λ) (i j : Fin N) :
    0 ≤ pth_direct_price F L b (Z (L.I.from' b)) i j := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have he : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hr := he.trans_le (pth_direct_impact F L (Z (L.I.from' b)) P Bs T pad Cf cf Λ b h hok i j).1
  have hw : 0 ≤ spd F L b (Z (L.I.from' b)) i j := norm_nonneg _
  have hh := (pth_regular_flow_scales h.two L hok.level).1
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  dsimp only [pth_direct_price]
  positivity

theorem pth_direct_point (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    {χ : ℝ → ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (hd : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (b : Bool) (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hs : 2 * Cf * scTau N ≤ scBf N/4) (hκ : 0 ≤ κ)
    (hsm : (κ+3)*scRf N ≤ L.I.h*(scBf N/2)) (hr : (N:ℝ)^(-c₀) ≤ 1/4)
    {z : ℝ} (hz : z ≤ scRho N)
    (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hq : ∀ t ∈ Icc L.I.b L.T', ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N)
    (hw : Ww F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j ≠ 0) :
    pth_direct_sup F L Z U b κ z i j ≤ 576 * pth_direct_price F L b (Z (L.I.from' b)) i j := by
  have hf : Fine F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j := by
    by_contra he
    exact hw (by simp [Ww,he])
  have hspeed : scBf N/2 ≤ pth_work_speed F L Z i j b := hf.2.1
  have hp := pth_direct_price_nonneg F L Z P Bs T pad Cf cf Λ₀ b h hd.ok i j
  refine csSup_le (insert_nonempty _ _) ?_
  rintro x (rfl|⟨t,⟨ht,hy⟩,rfl⟩)
  · exact mul_nonneg (by norm_num) hp
  have hv := pth_direct_visit F L Z U P Bs T pad Cf cf Λ₀ κ z b h hd.ok i j
    hκ hz hsm hspeed t ht hy (hq t ht)
  refine pth_direct_force F L Z P Bs T pad Cf cf Λ₀ b h hd.ok hd.sol i j hij hs hspeed t ht hv
    (pth_direct_impact F L (Z (L.I.from' b)) P Bs T pad Cf cf Λ₀ b h hd.ok i j) ?_
  intro u hu
  have hsub := (hd.tests b).sub
  refine (hd.list.relative b i (hsub hi) j (hsub hj) hij u hu).trans ?_
  exact mul_le_mul_of_nonneg_right hr ((norm_nonneg _).trans (le_max_right _ _))

end ChaosF.Proofs
