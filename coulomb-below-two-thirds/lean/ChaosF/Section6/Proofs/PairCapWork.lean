module
public import ChaosF.Section6.Proofs.PairCapKernel
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section6.Proofs.PairCapOccupation

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped RealInnerProductSpace
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem cap_scalar_weight (ε r g : ℝ) (hε : 0 < ε) (hg : |g| ≤ r) :
    1 / (max ε r)^2 ≤ 4/ε^2 * (1+|g|/ε)^(-(2:ℝ)) := by
  have hm : 0 < max ε r := hε.trans_le (le_max_left _ _)
  have hsum : 0 < ε+|g| := by positivity
  have hl : ε+|g| ≤ 2*max ε r := by linarith [le_max_left ε r,le_max_right ε r]
  have h2 : 0 ≤ 1+|g|/ε := by positivity
  rw [Real.rpow_neg h2,Real.rpow_two]
  have he : 1+|g|/ε = (ε+|g|)/ε := by field_simp
  rw [he]
  have hsq : (ε+|g|)^2 ≤ (2*max ε r)^2 := by gcongr
  calc
    _ ≤ 4/(ε+|g|)^2 := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hm) (sq_pos_of_pos hsum)).mpr
      nlinarith
    _ = _ := by field_simp; <;> ring

/-- Every pair integral, even for an arbitrary array, has the exact q/epsilon cap. -/
theorem cap_work_abs {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (i j : Fin N)
    (hε : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hρR : scRho N ≤ scRf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ F.θ) :
    |F.work s Z (Icc t₁ t₂) i j| ≤ 32 * max 1 Cf * (2+max 0 (Bs 0)) * sStar2 F.E N := by
  let w := ‖(F.rel s Z i j F.α).2‖
  let B := 2+max 0 (Bs 0)
  let ε := F.E.ε N
  have hε' : 0 < ε := hε
  have hB : 0 < B := by dsimp [B]; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hcf := h.env.data.C_pos
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hN _
  by_cases hw : scBf N < w
  swap
  · have hω : F.P.ω (w/scBf N) = 0 := hP.ω.2.2.1 _ (div_le_one_of_le₀ (le_of_not_gt hw) hb.le)
    have hcoef (t : ℝ) : F.coef s Z i j t = 0 := by unfold Pred.coef; change F.P.ω (w/scBf N) • _ = _; rw [hω,zero_smul]
    simp [Pred.work,Pred.workAt,hcoef,sStar2]
    positivity
  have hw0 : 0 < w := hb.trans hw
  obtain ⟨e,he,hd,hc,hcoef⟩ := cap_fast_projection s Z P Bs T pad Cf cf h hP i j hs hspace hρR hw
  let g := fun t => inner ℝ e (F.dz s Z i j t).1
  let g' := fun t => inner ℝ e (F.dz s Z i j t).2
  let f := fun t => inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t)
  let M := 2*Cf*w*B*4/ε^2
  have hM : 0 ≤ M := by unfold M; positivity
  have hsub : Icc t₁ t₂ ⊆ Icc s F.θ := Icc_subset_Icc h₁ h₂
  have hocc : ∫ t in Icc t₁ t₂, (1+|g t|/ε)^(-(2:ℝ)) ≤ 4*ε/w := by
    have hh := pi_projection_occupation ε (w/2) t₁ t₂ hε (by positivity) h₁₂ g g'
      (fun t ht => (hd t (hsub ht)).1) (hc.mono hsub) (fun t ht => (hd t (hsub ht)).2)
    convert hh using 1 <;> ring
  have hpt (t : ℝ) (ht : t ∈ Icc t₁ t₂) : ‖f t‖ ≤ M*(1+|g t|/ε)^(-(2:ℝ)) := by
    by_cases htρ : scRho N ≤ ‖(F.dz s Z i j t).1‖
    · unfold f
      rw [cap_fine_support h.env.cut h.ok.smoothed hε heρ htρ,inner_zero_left,norm_zero]
      positivity
    · have hc' := hcoef t (hsub ht) (le_of_not_ge htρ)
      have he' := cap_fine_bound h.env.cut h.ok.smoothed hε heρ (F.dz s Z i j t).1
      have hp := abs_real_inner_le_norm e (F.dz s Z i j t).1
      rw [he,one_mul] at hp
      have hscalar := cap_scalar_weight ε ‖(F.dz s Z i j t).1‖ (g t) hε hp
      calc
        _ ≤ ‖fineK F.E F.Kt N (F.dz s Z i j t).1‖ * ‖F.coef s Z i j t‖ := by
          simpa [f,Real.norm_eq_abs] using abs_real_inner_le_norm (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t)
        _ ≤ (B/(max ε ‖(F.dz s Z i j t).1‖)^2)*(2*Cf*w) :=
          mul_le_mul he' hc' (norm_nonneg _) (by positivity)
        _ = (B*(2*Cf*w))*(1/(max ε ‖(F.dz s Z i j t).1‖)^2) := by ring
        _ ≤ (B*(2*Cf*w))*(4/ε^2*(1+|g t|/ε)^(-(2:ℝ))) :=
          mul_le_mul_of_nonneg_left hscalar (by positivity)
        _ = _ := by unfold M; ring
  have hf : ContinuousOn f (Icc t₁ t₂) := (pi_work_integrand_cont s Z P Bs T pad Cf cf h i j).mono hsub
  have hg : ContinuousOn g (Icc t₁ t₂) := fun t ht => (hd t (hsub ht)).1.continuousAt.continuousWithinAt
  have hg' : ContinuousOn (fun t => (1+|g t|/ε)^(-(2:ℝ))) (Icc t₁ t₂) := by
    apply ContinuousOn.rpow_const (((continuousOn_const.add (hg.abs.div_const ε))))
    intro t ht
    left
    change 1+|g t|/ε ≠ 0
    exact ne_of_gt (by linarith [div_nonneg (abs_nonneg (g t)) hε'.le])
  have hmi := (continuousOn_const.mul hg' : ContinuousOn (fun t => M*(1+|g t|/ε)^(-(2:ℝ))) (Icc t₁ t₂)).integrableOn_Icc (μ := volume)
  have hint := setIntegral_mono_on (hf.norm.integrableOn_Icc (μ := volume)) hmi measurableSet_Icc hpt
  have hnorm : |∫ t in Icc t₁ t₂, f t| ≤ M*(4*ε/w) := by
    calc
      _ ≤ ∫ t in Icc t₁ t₂, ‖f t‖ := by rw [←Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ _ := hint
      _ = M*(∫ t in Icc t₁ t₂, (1+|g t|/ε)^(-(2:ℝ))) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hocc hM
  calc
    |F.work s Z (Icc t₁ t₂) i j| = charge N * |∫ t in Icc t₁ t₂, f t| := by
      unfold Pred.work Pred.workAt
      rw [abs_mul,abs_of_nonneg hq]
    _ ≤ charge N * (M*(4*ε/w)) := mul_le_mul_of_nonneg_left hnorm hq
    _ = 32*Cf*B*(charge N/ε) := by unfold M; field_simp [hw0.ne',hε.ne']; ring
    _ ≤ _ := by unfold sStar2; gcongr; exact le_max_right _ _

/-- Nonzero work forces an uncorrected visit to the coarse graph. -/
theorem cap_work_support {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N)
    (hε : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hρR : scRho N ≤ scRf N)
    (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₂ ≤ F.θ)
    (hwork : F.work s Z (Icc t₁ t₂) i j ≠ 0) :
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ A*scRf N := by
  by_contra hn
  apply hwork
  unfold Pred.work Pred.workAt
  have hzero : EqOn (fun t => inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t)) (fun _ => 0) (Icc t₁ t₂) := by
    intro t ht
    have hw : t ∈ Icc s F.θ := ⟨h₁.trans ht.1,ht.2.trans h₂⟩
    have hα : t ∈ Icc F.α F.θ := ⟨h.mem.1.trans hw.1,hw.2⟩
    have hh := cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t hw
    have hnorm : ‖(F.rel s Z i j t).1‖ ≤ ‖(F.dz s Z i j t).1‖+2*scRf N := by
      have h := norm_sub_le (F.dz s Z i j t).1 ((F.dz s Z i j t).1-(F.rel s Z i j t).1)
      rw [sub_sub_cancel] at h
      linarith [hh.1]
    have ho : scRho N ≤ ‖(F.dz s Z i j t).1‖ := by
      by_contra! hlt
      have hp : 0 ≤ scRf N := (hε.le.trans heρ).trans hρR
      apply hn
      refine ⟨t,hα,?_⟩
      nlinarith [mul_nonneg (show 0 ≤ A-3 by linarith) hp]
    change inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t) = 0
    rw [cap_fine_support h.env.cut h.ok.smoothed hε heρ ho,inner_zero_left]
  rw [setIntegral_congr_fun measurableSet_Icc hzero]
  simp
end ChaosF.Proofs
