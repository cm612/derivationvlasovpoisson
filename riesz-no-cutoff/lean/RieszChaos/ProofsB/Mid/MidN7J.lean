module

public import RieszChaos.ProofsB.Mid.MidN7I

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- N7 j-column, conditional on i,k: after the velocity integration
by parts the p difference costs its first row and the score is bounded.
The force row is taken in m first. In the g case the j-projection
is zero instead; the displayed identity is the tilde-g case. -/
theorem mid_N7_j {μ : Measure Phase} [IsProbabilityMeasure μ]
    (p : Phase→Phase→ℝ) (ψ : Phase→Pos) (F : Phase→Phase→Pos)
    (i : Phase) (t : Pos) (V : Phase→Phase→ℝ)
    (hpm : Measurable (Function.uncurry p)) (hψm : Measurable ψ)
    (hFm : Measurable (Function.uncurry F))
    {B S K D κ : ℝ} (hB : 0≤B) (hS : 0≤S) (hK : 0≤K) (hD : 0≤D) (hκ : 0≤κ)
    (hpb : ∀ x j,|p x j|≤B) (hψb : ∀ j,‖ψ j‖≤S) (hFb : ∀ j m,‖F j m‖≤K)
    (hF : ∀ j,∫ m,‖F j m‖^2 ∂μ≤κ^2)
    (hprow : ∫ j,|p (i.1,i.2+t) j-p i j| ∂μ≤‖t‖*D)
    (hIBP : ∀ m,(∫ j,V j m ∂μ)=
      ∫ j,-(p (i.1,i.2+t) j-p i j)*inner ℝ (ψ j) (F j m) ∂μ) :
    ∫ m,(∫ j,V j m ∂μ)^2 ∂μ≤(‖t‖*D*S*κ)^2 := by
  let a (j : Phase) := |p (i.1,i.2+t) j-p i j|
  let Q (j m : Phase) := ‖ψ j‖*‖F j m‖
  let W (j m : Phase) := -(p (i.1,i.2+t) j-p i j)*inner ℝ (ψ j) (F j m)
  have hdiff : Measurable (fun j=>p (i.1,i.2+t) j-p i j) :=
    (hpm.comp (measurable_const.prodMk measurable_id)).sub (hpm.comp (measurable_const.prodMk measurable_id))
  have ham : Measurable a := hdiff.abs
  have hQm : Measurable (Function.uncurry Q) := (hψm.comp measurable_fst).norm.mul hFm.norm
  have hWm : Measurable (Function.uncurry W) :=
    (hdiff.neg.comp measurable_fst).mul ((hψm.comp measurable_fst).inner hFm)
  have haB (j : Phase) : a j≤2*B := (abs_sub _ _).trans (by linarith [hpb (i.1,i.2+t) j,hpb i j])
  have hQb (j m : Phase) : Q j m≤S*K := mul_le_mul (hψb j) (hFb j m) (norm_nonneg _) hS
  have hQr (j : Phase) : (∫ m,Q j m^2 ∂μ)≤(S*κ)^2 := by
    have he : (fun m=>Q j m^2)=fun m=>‖ψ j‖^2*‖F j m‖^2 := by funext m; unfold Q; ring
    rw [he,integral_const_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hψb j) 2) (hF j)
      (integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
  have hW (j m : Phase) : |W j m|≤a j*Q j m := by
    unfold W a Q
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  simp_rw [hIBP]
  have H := mid_dominated_projection_l2 a Q W ham hQm hWm
    (B:=2*B) (C:=S*K) (L:=‖t‖*D) (R:=S*κ)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun _=>abs_nonneg _) haB (fun _ _=>by unfold Q; positivity) hQb hW hprow hQr
  exact H.trans_eq (by ring)

end RieszChaos.ProofsB
