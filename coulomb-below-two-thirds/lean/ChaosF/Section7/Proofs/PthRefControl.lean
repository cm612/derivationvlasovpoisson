module

public import ChaosF.Section7.Proofs.PthRefRow
public import ChaosF.Section7.Proofs.PthRefDevBound

/-! # The annular contribution is already paid by the near edges -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

theorem pth_ref_control
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hc : (N : ℝ)^(-c₀) ≤ 1/8) (b : Bool) (i : Fin N) (hi : i ∈ S)
    (hdw : ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j))
    (hh₁ : L.I.h ≤ 1) (A : ℝ) (hA : (1 + Real.exp (max 1 Cf)) * 192 ≤ A)
    (e : ℝ) (he : 0 ≤ e) :
    let X := Z (L.I.from' b)
    dvv F L Z i ≤ A * (extA F L χ b X i + e + matT F L b X L.I.d S₀ (dvv F L Z) i +
      ∑ j ∈ S₀.erase i, bn F L b X S₀ i j +
      ∑ a : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ i) := by
  intro X
  let B := ∑ j ∈ S₀.erase i, bn F L b X S₀ i j
  let Y := matT F L b X L.I.d S₀ (dvv F L Z) i
  let H := ∑ a : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ i
  let E := extA F L χ b X i
  have hv (t) (ht' : t ∈ Icc L.I.a L.I.b) :
      ‖(Z t i).2 - (L.I.ref F.E Z b t i).2‖ ≤ E + (192*B + 32*Y + H) := by
    refine (pth_ref_force F L Z χ hE hN ht hh h.sol hχ b i t ht').trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (pth_ref_row F L Z χ hE hN ht hh hχ h hd hed hdD hc b i hi hdw)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hB : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro j _
    unfold bn
    split
    · exact (pointwise_price_positive L.I F.E ht hh hε hN b (X i) (X j)).2.2
    · exact le_rfl
  have hdvv (l) : 0 ≤ dvv F L Z l :=
    (norm_nonneg _).trans (step_dvv_ge F L Z pad Cf cf hE h.sol ht.start ht.order ht.stop
      l b L.I.a ⟨le_rfl,ht.order⟩)
  have hY : 0 ≤ Y :=
    mul_nonneg (sq_nonneg _) (add_nonneg (hdvv i) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (pointwise_Bker_nonneg L.I ht hh hd b (X i) (X j)) (add_nonneg (hdvv i) (hdvv j))))
  have hH : 0 ≤ H := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg ht.order
      (fun _ _ => mul_nonneg (by unfold charge; positivity) (norm_nonneg _))
  have hE₀ : 0 ≤ E := by
    apply Real.sSup_nonneg
    rintro _ ⟨t,_,rfl⟩
    exact norm_nonneg _
  have hmul : E + (192*B + 32*Y + H) ≤ 192 * (E + e + Y + B + H) := by
    linarith only [hE₀,he,hY,hH]
  refine (pth_ref_velocity F L Z pad Cf cf hE h.sol ht hh hh₁ b i _ hv).trans ?_
  refine (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 + Real.exp (max 1 Cf))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ E + e + Y + B + H)

end ChaosF.Proofs
