module
public import ChaosF.Section6.Proofs.GuardWeights

@[expose] public section
namespace ChaosF.Proofs
open Set
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem guard_KR_norm {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos} (h : IsTrunc Bs R KR) (hR : 0 < R) (x : Pos) :
    ‖KR x‖ ≤ max 0 (Bs 0)/ (R+‖x‖)^2 := by
  have hp : 0 < R+‖x‖ := by positivity
  have hh := h.bounds 0 x
  simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,Real.rpow_neg hp.le,Real.rpow_two] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : 0 ≤ ((R+‖x‖)^2)⁻¹)).trans_eq (by ring))

theorem guard_KR_difference {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos} (h : IsTrunc Bs R KR) (hR : 0 < R)
    (x X : Pos) (hx : ‖x-X‖ ≤ 4*R) :
    ‖KR x-KR X‖ ≤ 500*max 0 (Bs 1)*R*((R+‖X‖)^3)⁻¹ := by
  let S := Metric.closedBall X (4*R)
  have hXS : X  ∈  S := by unfold S; simp [Metric.mem_closedBall,dist_self,hR.le]
  have hxS : x  ∈  S := by unfold S; rwa [Metric.mem_closedBall,dist_eq_norm]
  have hbound (y : Pos) (hy : y  ∈  S) : ‖fderiv ℝ KR y‖ ≤ 125*max 0 (Bs 1)*((R+‖X‖)^3)⁻¹ := by
    have hpos : 0 < R+‖y‖ := by positivity
    have hh := h.bounds 1 y
    rw [norm_iteratedFDeriv_one] at hh
    norm_num at hh
    have h := guard_inv_cube_compare R hR y X (by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hy)
    calc
      _  ≤  Bs 1*((R+‖y‖)^3)⁻¹ := hh
      _  ≤  max 0 (Bs 1)*((R+‖y‖)^3)⁻¹ := by gcongr; exact le_max_right _ _
      _  ≤  max 0 (Bs 1)*(125*((R+‖X‖)^3)⁻¹) := mul_le_mul_of_nonneg_left h (le_max_left _ _)
      _ = _ := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := KR) (s := S) (fun y hy => h.smooth.differentiable (by simp) y) hbound (convex_closedBall X (4*R)) hXS hxS
  exact hmv.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring))

theorem guard_single_shift {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1) (i : Fin N)
    (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    ‖F.path s (shift Zh ξ) i t-F.path s Zh i t‖ ≤ 2*scRf N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have htime : |t-s| ≤ scTau N := abs_le.mpr ⟨by linarith [ht.1,h.mem.2,h.ok.length],by linarith [ht.2,h.mem.1,h.ok.length]⟩
  have ht' : t ∈ Icc 0 T := ⟨h.ok.start.trans ht.1,by rw [←h.time]; exact ht.2.trans h.ok.stop⟩
  have hs' : s ∈ Icc 0 T := ⟨h.ok.start.trans h.mem.1,by rw [←h.time]; exact h.mem.2.trans h.ok.stop⟩
  have h1 : ‖(shift Zh ξ) i-Zh i‖ ≤ scRf N := by
    rw [Prod.norm_def]
    simp only [shift,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
    exact max_le (mul_le_of_le_one_right hR.le (hξ i)) hR.le
  have hh := nc_phase_propagation T pad Cf cf F.E h.env h.time s t hs' ht' ((shift Zh ξ) i) (Zh i)
  refine hh.trans ?_
  have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ max 1 Cf))).trans hexp
  exact (mul_le_mul h1 he (by positivity) hR.le).trans_eq (by ring)

end ChaosF.Proofs
