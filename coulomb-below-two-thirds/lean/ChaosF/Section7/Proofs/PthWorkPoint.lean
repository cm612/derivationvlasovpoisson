module

public import ChaosF.Section7.Proofs.PthWorkKernel
public import ChaosF.Section7.Proofs.PthWorkWeight
public import ChaosF.Section7.Proofs.PthWorkShell

/-! # Charge the pointwise difference to one visit at the nearer endpoint -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

noncomputable def pth_work_cost (A B H : ℝ) := (8*A+4*B)*H

lemma pth_work_charge (a b X Y : Pos) {A B H d G r z w δ q : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hd : 0 ≤ d) (hG : 1 ≤ G)
    (hr : 0 < r) (hz : 0 < z) (hw : 0 < w) (hδ : 0 ≤ δ) (hzr : z ≤ 2*r)
    (hab : ‖a-b‖ ≤ A*d*G*(r^3)⁻¹) (ha : ‖a‖ ≤ B/r^2)
    (hY : ‖Y‖ ≤ H*w) (hXY : ‖X-Y‖ ≤ H*δ) (hq : 0 ≤ q) :
    |q*inner ℝ a X - q*inner ℝ b Y| ≤
      pth_work_cost A B H*(w/z)*(q/z^2*d + q/z/min 1 w*δ)*G := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_left
    (pth_work_kernel a b X Y hA hB hH hd hG hr hz hw hδ hzr hab ha hY hXY) hq).trans_eq ?_
  unfold pth_work_cost
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
  (i j : Fin N)

noncomputable def pth_work_c (back : Bool) (t : ℝ) : Pos :=
  F.coef (L.I.from' back) (Z (L.I.from' back)) i j t

noncomputable def pth_work_mass (G : Bool → ℝ → ℝ) (z : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  if ‖yv F L Z U b i j t‖ ≤ 2*z then G b t else 0

theorem pth_work_point {Bs : ℕ → ℝ} {κ A H : ℝ} (hN : 2 ≤ N) (hij : i ≠ j)
    (hκ : 2 ≤ κ) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hβ : BetaRange F.E.β) (hζ : Cutoff F.E.ζ)
    (hs : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (hδ : 0 ≤ dvv F L Z i + dvv F L Z j)
    (hy : ∀ b, ContinuousOn (yv F L Z U b i j) (Icc L.I.b L.T'))
    (hk : ∀ x y : Pos, y ≠ 0 → ‖y‖ ≤ ‖x‖ →
      ‖fineK F.E F.Kt N x - fineK F.E F.Kt N y‖ ≤
        A * ‖x-y‖ * pth_work_profile (F.E.ε N) ‖y‖ * ((max (F.E.ε N) ‖y‖)^3)⁻¹)
    (t : ℝ) (ht : t ∈ Icc L.I.b L.T') (G : Bool → ℝ → ℝ)
    (b : Bool) (hw : scBf N/2 ≤ pth_work_speed F L Z i j b)
    (hw' : 0 < pth_work_speed F L Z i j b)
    (hn : ‖yv F L Z U b i j t‖ ≤ ‖yv F L Z U (!b) i j t‖)
    (hne : yv F L Z U b i j t ≠ 0)
    (hg : pth_work_profile (F.E.ε N) ‖yv F L Z U b i j t‖ ≤ G b t)
    (hc : ‖yv F L Z U b i j t‖ ≤ scRho N →
      ‖pth_work_c F L Z i j b t‖ ≤ H*pth_work_speed F L Z i j b ∧
      ‖pth_work_c F L Z i j (!b) t - pth_work_c F L Z i j b t‖ ≤ H*(dvv F L Z i + dvv F L Z j)) :
    pth_work_fn F L Z U i j false t = pth_work_fn F L Z U i j true t ∨
      ∃ z ∈ shells F.E N, ∃ a, |pth_work_fn F L Z U i j false t - pth_work_fn F L Z U i j true t| ≤
        pth_work_cost A (2 + max 0 (Bs 0)) H*(pth_work_speed F L Z i j a/z)*
          pth_work_weight F L Z U i j κ z a*pth_work_mass F L Z U i j G z a t := by
  let x := yv F L Z U (!b) i j t
  let y := yv F L Z U b i j t
  let B := 2 + max 0 (Bs 0)
  have hB : 0 ≤ B := by unfold B; positivity
  rcases le_total (scRho N) ‖y‖ with ho|ho
  · left
    have h1 := cap_fine_support hζ hs hε hρ ho
    have h2 := cap_fine_support hζ hs hε hρ (ho.trans hn)
    unfold y at h1
    cases b <;> simp only [Bool.not_false,Bool.not_true] at h2 <;> simp [pth_work_fn,h1,h2]
  obtain ⟨z,hz,hyz,hzr⟩ := pth_work_shell F hN hβ ‖y‖ (norm_nonneg _) (by linarith)
  have hz' := hε.trans_le (pth_work_shell_range F hN hβ z hz).1
  have hyκ := hyz.trans (mul_le_mul_of_nonneg_right hκ hz'.le)
  have hf : Fine F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j :=
    ⟨hij,hw,t,ht,hyκ⟩
  obtain ⟨hd,hd'⟩ := pth_work_sup_bound F L Z U i j κ z b hy
  have hdxy : ‖x-y‖ ≤ pth_work_sup F L Z U i j κ z b := by
    have h := hd' t ht hyκ
    cases b
    · exact (norm_sub_rev _ _).le.trans h
    · exact h
  have hr := hε.trans_le (le_max_left (F.E.ε N) ‖y‖)
  have hJ := pth_work_profile_one (F.E.ε N) ‖y‖
  have hJ₀ := zero_le_one.trans hJ
  have hG := hJ.trans hg
  have hG₀ := zero_le_one.trans hG
  have hab : ‖fineK F.E F.Kt N x - fineK F.E F.Kt N y‖ ≤
      A*pth_work_sup F L Z U i j κ z b*G b t*((max (F.E.ε N) ‖y‖)^3)⁻¹ := by
    refine (hk x y hne hn).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hdxy hA)
      hg hJ₀ (by positivity)) (by positivity)
  have ha : ‖fineK F.E F.Kt N x‖ ≤ B/(max (F.E.ε N) ‖y‖)^2 :=
    (cap_fine_bound hζ hs hε hρ x).trans (div_le_div_of_nonneg_left hB (by positivity)
      (pow_le_pow_left₀ hr.le (max_le_max_left _ hn) 2))
  obtain ⟨hY,hXY⟩ := hc ho
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have h := pth_work_charge _ _ _ _ hA hB hH hd hG hr hz' hw' hδ hzr hab ha hY hXY hq
  right
  refine ⟨z,hz,b,?_⟩
  unfold y at hyz
  simp only [pth_work_weight,Ww,Uw,ite_eq_left hf,pth_work_mass,ite_eq_left hyz]
  cases b
  · exact (abs_sub_comm _ _).le.trans h
  · exact h

end ChaosF.Proofs
