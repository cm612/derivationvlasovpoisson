module

public import ChaosF.Section6.Proofs.RestoreBeta
public import ChaosF.Section6.Proofs.RestoreCorrection
public import ChaosF.Section6.Proofs.RestoreClip

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
set_option backward.isDefEq.respectTransparency false

theorem restore_predictor_endpoint {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ξ' : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hξ' : ∀ l, ‖ξ' l‖ ≤ 1) (i j : Fin N)
    (U : Finset (Fin N)) (hi : ξ i = ξ' i) (hU : ∀ k ∉ U, ξ k = ξ' k)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖(F.pred s (shift Zh ξ) i j t).1-(F.pred s (shift Zh ξ') i j t).1‖ ≤
      (3000*max 0 (Bs 1)+728)*scRf N * (∑ k ∈ U, F.Bw s Zh (Icc F.α F.θ) i k) := by
  let Z := shift Zh ξ
  let Z' := shift Zh ξ'
  let W := ∑ k ∈ U, F.Bw s Zh (Icc F.α F.θ) i k
  let D := 1000*max 0 (Bs 1)*scRf N*W
  let B := 728*W
  have hW : 0 ≤ W := by
    unfold W Pred.Bw
    apply Finset.sum_nonneg
    intro k _
    have hq : 0 ≤ charge N := by unfold charge; positivity
    exact mul_nonneg (mul_nonneg hq hτ.le) (setIntegral_nonneg measurableSet_Icc fun u _ => by positivity)
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hb : |F.beta s Z i j-F.beta s Z' i j| ≤ B :=
    restore_beta_majorant s Zh ξ ξ' P Bs T pad Cf cf h hexp hξ hξ' i j U hi hU hR hτ
  have hc (u : ℝ) (hu : u ∈ Icc s F.θ) :=
    restore_corr_majorant s Zh ξ ξ' P Bs T pad Cf cf h hexp hξ hξ' i j U hi hU hR hτ u hu
  have hpath : F.path s Z i t = F.path s Z' i t := by simp only [Pred.path,Z,Z',shift,hi]
  change ‖(F.pred s Z i j t).1-(F.pred s Z' i j t).1‖ ≤ _
  unfold Pred.pred
  rw [hpath]
  simp only [Prod.fst_add,Prod.smul_fst,add_sub_add_left_eq_sub]
  exact (restore_clipped_of_corr s Z Z' P Bs T pad Cf cf D B h i j hR hτ hB hD hb hc t ht).trans_eq
    (by unfold D B W; ring)

theorem restore_predictor_relative {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ξ' : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hξ' : ∀ l, ‖ξ' l‖ ≤ 1) (i j : Fin N)
    (U : Finset (Fin N)) (hi : ξ i = ξ' i) (hj : ξ j = ξ' j)
    (hU : ∀ k ∉ U, ξ k = ξ' k) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) :
    ‖(F.dz s (shift Zh ξ) i j t).1-(F.dz s (shift Zh ξ') i j t).1‖ ≤
      (3000*max 0 (Bs 1)+728)*scRf N *
        (∑ k ∈ U, (F.Bw s Zh (Icc F.α F.θ) i k + F.Bw s Zh (Icc F.α F.θ) j k)) := by
  let x := (F.pred s (shift Zh ξ) i j t).1
  let y := (F.pred s (shift Zh ξ) j i t).1
  let x' := (F.pred s (shift Zh ξ') i j t).1
  let y' := (F.pred s (shift Zh ξ') j i t).1
  have ha := restore_predictor_endpoint s Zh ξ ξ' P Bs T pad Cf cf h hexp hξ hξ' i j U hi hU hR hτ t ht
  have hb := restore_predictor_endpoint s Zh ξ ξ' P Bs T pad Cf cf h hexp hξ hξ' j i U hj hU hR hτ t ht
  change ‖(x-y)-(x'-y')‖ ≤ _
  rw [show (x-y)-(x'-y') = (x-x')-(y-y') by abel]
  exact ((norm_sub_le _ _).trans (add_le_add ha hb)).trans_eq (by rw [Finset.sum_add_distrib]; ring)

end ChaosF.S6
