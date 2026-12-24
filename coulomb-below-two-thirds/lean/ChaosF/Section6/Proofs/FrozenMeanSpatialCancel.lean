module
public import ChaosF.Section6.Proofs.FrozenMeanKernel
public import ChaosF.Section6.Proofs.FrozenMeanRescale
public import ChaosF.Section5.Proofs.TangentFlowC3

@[expose] public section
namespace ChaosF.S6
open MeasureTheory Set Metric ChaosF.Proofs

/-- Pointwise-in-time cancellation from a normalized density with
eighth derivative bounded and a bounded approximation error.  The center
includes the fixed right endpoint, and can be arbitrary. -/
theorem frozen_normalized_spatial_cancel {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (he : 0<F.E.ε N) (heρ : F.E.ε N ≤ scRho N)
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (hR : 0<scRf N) (a : Pos) (K η : ℝ) (b e : Pos → ℝ)
    (hb : ContDiff ℝ 8 b) (hb8 : ∀ x, ‖iteratedFDeriv ℝ 8 b x‖≤K)
    (herr : ∀ x, |e x| ≤ K*η) :
    ‖∫ x, (b x+e x) • fineK F.E F.Kt N (a-scRf N • x)‖ ≤
      (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*K*scRf N^(-(3:ℝ))*
        ((scRho N/scRf N)^8+η) := by
  let r := scRf N
  let A : Pos →L[ℝ] Pos := (-r)⁻¹ • ContinuousLinearMap.id ℝ Pos
  let c : Pos := (-r)⁻¹ • (-a)
  let f (y : Pos) := r^(-(3:ℝ))* b (A y+c)
  let g (y : Pos) := r^(-(3:ℝ))* e (A y+c)
  have hr : 0<r := hR
  have hA : ‖A‖=r⁻¹ := by
    simp [A,norm_smul,ContinuousLinearMap.norm_id,norm_inv,norm_neg,Real.norm_of_nonneg hr.le]
  have hAffine (y : Pos) : A y+c = (-r)⁻¹ • (y-a) := by
    change (-r)⁻¹ • y+(-r)⁻¹ • (-a) = (-r)⁻¹ • (y-a)
    rw [sub_eq_add_neg,smul_add]
  have hcoef : |(((-r)^3)⁻¹ : ℝ)| = r^(-(3:ℝ)) := by
    rw [abs_inv,abs_pow,abs_neg,abs_of_pos hr,Real.rpow_neg hr.le]
    norm_num
  have hcd : ContDiff ℝ 8 (fun y => b (A y+c)) := hb.comp (A.contDiff.add contDiff_const)
  have hf : ContDiff ℝ 8 f := contDiff_const.mul hcd
  have hB : 0≤K := (norm_nonneg _).trans (hb8 0)
  have hpos : UniqueDiffOn ℝ (closedBall (0:Pos) (scRho N)) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ (ne_of_gt (he.trans_le heρ))]
      exact ⟨0,mem_ball_self (he.trans_le heρ)⟩)
  have hjet (y : Pos) (hy : y∈closedBall (0:Pos) (scRho N)) :
      ‖iteratedFDerivWithin ℝ 8 f (closedBall 0 (scRho N)) y‖≤K*r^(-(11:ℝ)) := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hpos hf.contDiffAt hy]
    let L : ℝ →L[ℝ] ℝ := r^(-(3:ℝ)) • ContinuousLinearMap.id ℝ ℝ
    change ‖iteratedFDeriv ℝ 8 (L ∘ fun y => b (A y+c)) y‖ ≤ _
    have hL : ‖L‖=r^(-(3:ℝ)) := by
      rw [show L = r^(-(3:ℝ)) • ContinuousLinearMap.id ℝ ℝ from rfl,
        norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    calc
      _ ≤ ‖L‖*‖iteratedFDeriv ℝ 8 (fun y => b (A y+c)) y‖ :=
        L.norm_iteratedFDeriv_comp_left hcd.contDiffAt le_rfl
      _ ≤ r^(-(3:ℝ))*(K*(r⁻¹)^8) := by
        rw [hL]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
        exact (norm_iteratedFDeriv_affine_le b A c 8 hb y).trans
          (by rw [hA]; exact mul_le_mul_of_nonneg_right (hb8 _) (by positivity))
      _ = _ := by
        rw [inv_pow,←Real.rpow_natCast,←Real.rpow_neg hr.le]
        calc
          _ = K*(r^(-(3:ℝ))*r^(-(8:ℝ))) := by ring
          _ = _ := by rw [←Real.rpow_add hr]; norm_num
  have hg (x : Pos) (_ : x∈closedBall (0:Pos) (scRho N)) :
      |g x|≤K*r^(-(3:ℝ))*η := by
    rw [show g x = r^(-(3:ℝ))*e (A x+c) from rfl,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    exact (mul_le_mul_of_nonneg_left (herr _) (Real.rpow_nonneg hr.le _)).trans_eq (by ring)
  have heq := frozen_density_rescale a (-r) (neg_ne_zero.mpr hR.ne') (fun x => b x+e x) (fineK F.E F.Kt N)
  simp only [neg_smul,←sub_eq_add_neg] at heq
  rw [heq]
  refine (le_of_eq ?_).trans (frozen_fine_mean_cancel hζ he heρ hsm hR f g hf.contDiffOn hjet hg)
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change (|(((-r)^3)⁻¹ : ℝ)| * (b ((-r)⁻¹ • (y-a))+e ((-r)⁻¹ • (y-a)))) • _ = (f y+g y) • _
  unfold f g
  rw [hcoef,←hAffine,mul_add]

end ChaosF.S6
