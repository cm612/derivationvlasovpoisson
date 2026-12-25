module

public import ChaosF.Section7.Proofs.ArrRepeatGrid
public import ChaosF.Section7.Proofs.ArrRepeatTw
public import ChaosF.Section7.Proofs.ArrRepeatPast
public import ChaosF.Section7.Proofs.ArrVisitProbe

/-! # The repeated-source majorant under a shift of the second mark -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

theorem arr_rep_dPlus_le {N : ℕ} (hn : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    (hlow : ((N:ℝ)^10)⁻¹ ≤ h) : dPlus h N ≤ (N:ℝ)^6 := by
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hbase : (N:ℝ)^(-10:ℝ) ≤ N*h := by
    rw [Real.rpow_neg hn₀.le]
    norm_num
    exact hlow.trans (le_mul_of_one_le_left hh.le hn₁)
  calc
    dPlus h N ≤ ((N:ℝ)^(-10:ℝ))^(-(1/2:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn₀ _) hbase (by norm_num)
    _ = (N:ℝ)^5 := by rw [← Real.rpow_mul hn₀.le]; norm_num
    _ ≤ (N:ℝ)^6 := pow_le_pow_right₀ hn₁ (by norm_num)

theorem arr_rep_shift {N : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hw : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (ht : L.I.InTime F.E.T)
    (hh : 0<L.I.h) (_hhi : L.I.h ≤ 1) (hlow : ((N:ℝ)^10)⁻¹ ≤ L.I.h)
    (hp : L.I.h ≤ pad) (hs : Cf*(2*L.I.h)^2 ≤ 1/4)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hr : 16 * scRf N ≤ scBf N)
    {G J : Finset ℝ} (hg : arr_RepGrid N G J) (j : Fin 3) (hj : j ≠ 2)
    (w : Fin 3 → Phase) (ξ : Pos) (hξ : ‖ξ‖ ≤ 3) (hw' : 0 < arr_rep_weight F L b j w) :
    let w' := Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)
    arr_rep_speed F L b (n:=1) (8*logScale N^2) w' ∧
      ENNReal.ofReal (arr_rep_weight F L b j w) ≤ arr_rep_majorant F L b j G J w' := by
  intro w'
  let s := L.I.from' b
  have hgood : arr_rep_speed F L b (n:=1) (4*logScale N^2) w ∧
      L.I.near F.E b (w 0) (w 2) ∧
      ∀ t ∈ Icc F.α F.θ, ‖(F.E.φ t (L.I.from' b) (w j)-F.E.φ t (L.I.from' b) (w 2)).1‖ ≤ (N:ℝ)^6 := by
    by_contra hc
    exact (lt_irrefl (0:ℝ)) (by simpa only [arr_rep_weight,ite_eq_right hc] using hw')
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hL := st_logScale_one h.two
  have hB : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hU : scBf N/4 ≤ 2*logScale N^2 := by nlinarith [sq_nonneg (logScale N-1)]
  let p : Fin 2 → Phase := ![w 0,w 1]
  have hv : ‖(F.E.φ F.α s (p 0) - F.E.φ F.α s (p 1)).2‖ ≤ 2*(2*logScale N^2) := by
    change ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ _
    exact hgood.1.trans_eq (by ring)
  have hshift := arr_visit_speed_shift P Bs T pad Cf cf s h hexp hr
    (2*logScale N^2) hU p ξ hξ hv
  dsimp only at hshift
  have hzero : w' 0 = w 0 := Function.update_of_ne (by decide) _ _
  have htwo : w' 2 = w 2 := Function.update_of_ne (by decide) _ _
  have hone : w' 1 = ((w 1).1 + scRf N • ξ,(w 1).2) := Function.update_self _ _ _
  constructor
  · unfold arr_rep_speed
    rw [hzero,hone]
    rw [Function.update_of_ne (by decide : (0:Fin 2) ≠ 1),Function.update_self] at hshift
    change ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s ((w 1).1+scRf N • ξ,(w 1).2)).2‖ ≤ _ at hshift
    exact hshift.trans_eq (by ring)
  · let r₀ := L.I.pr F.E b (w 0) (w 2)
    have hr₀ : F.E.ε N ≤ r₀ := (ratio_price_min L.I F.E h.env ht h.two b (w 0) (w 2)).1
    -- The core radius is larger than the smallest grid radius.
    have hlow₀ : ((N:ℝ)^10)⁻¹ ≤ F.E.ε N := by
      rw [← Real.rpow_natCast,← Real.rpow_neg hn₀.le]
      change (N:ℝ)^(-10:ℝ) ≤ (N:ℝ)^(-F.E.β)
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [h.env.beta.2])
    have hhigh : r₀ ≤ (N:ℝ)^6 := hgood.2.1.trans (arr_rep_dPlus_le h.two hh hlow)
    obtain ⟨r,hG,hlr,hrr⟩ := hg.cover r₀ ⟨hlow₀.trans hr₀,hhigh⟩
    have hPast := arr_repeat_past h.two L.I F.E h.env ht hh hp hs b (w 0) (w 2) r hlr hrr
    have hPast' : ENNReal.ofReal (L.I.pb F.E b (w 0) (w 2)) ≤
        ∑ r∈G, ENNReal.ofReal (32*charge N/r^2) *
          signedOcc F.E.φ s L.I.a (L.I.b+L.I.h) (w' 0) (4*r) (w' 2) := by
      rw [hzero,htwo]
      exact hPast.trans (Finset.single_le_sum
        (f := fun r => ENNReal.ofReal (32*charge N/r^2) *
          signedOcc F.E.φ s L.I.a (L.I.b+L.I.h) (w 0) (4*r) (w 2))
        (fun _ _ => bot_le) hG)
    let i : Fin N := ⟨0,by have := h.two; omega⟩
    let k : Fin N := ⟨1,h.two⟩
    let Z : Config N := fun l => if l = i then w j else w 2
    have hki : k ≠ i := fun he => Nat.one_ne_zero (congrArg Fin.val he)
    have hZi : Z i = w j := by simp [Z]
    have hZk : Z k = w 2 := by simp [Z,hki]
    have hxj : ‖w j - w' j‖ ≤ 3*scRf N := by
      fin_cases j
      · change ‖w 0-w' 0‖ ≤ _
        rw [hzero,sub_self,norm_zero]; positivity
      · change ‖w 1-w' 1‖ ≤ _
        rw [hone,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
        rw [show (w 1).1-((w 1).1+scRf N • ξ) = -(scRf N • ξ) by abel,norm_neg,norm_smul,
          Real.norm_of_nonneg hR.le]
        exact max_le (by nlinarith [mul_le_mul_of_nonneg_left hξ hR.le]) (by positivity)
      · exact (hj rfl).elim
    have hbox (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
        ‖(F.rel s Z i k t).1‖ ≤ (N:ℝ)^6 := by
      simpa only [Pred.rel,Pred.path,hZi,hZk] using hgood.2.2 t ht
    have hTw := arr_repeat_tw hw Z i k (w' j) (by rw [hZi]; exact hxj) hbox J hg.matrix hg.cover'
    have hTw' : ENNReal.ofReal (arr_rep_tw F L b (w j) (w 2)) ≤
        ∑ v∈J, ENNReal.ofReal (8*charge N*scTau N/v^3) *
          signedOcc F.E.φ s F.α (F.θ+scTau N) (w' j) (8*v) (w' 2) := by
      refine (by simpa only [Tw,Pred.Bw,Pred.rel,Pred.path,hZi,hZk,arr_rep_tw] using hTw :
        ENNReal.ofReal (arr_rep_tw F L b (w j) (w 2)) ≤ _).trans ?_
      rw [htwo]
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ bot_le
      unfold signedOcc
      exact lintegral_mono_set (Icc_subset_Icc le_rfl (le_add_of_nonneg_right hτ))
    rw [arr_rep_weight,ite_eq_left hgood,ENNReal.ofReal_mul (by
      unfold Step.pb Step.pu charge
      have hpr := (ratio_price_min L.I F.E h.env ht h.two b (w 0) (w 2)).2.1
      positivity)]
    exact mul_le_mul' hPast' hTw'

end ChaosF.Proofs
