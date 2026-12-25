module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Section6.Proofs.PairCapWork

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped RealInnerProductSpace

/-- The microscopic cap uses a monotone projection of the argument
actually fed to the fine force. It therefore also applies to the
intermediate and translated paths, without adding a displacement cost. -/
theorem signed_incr_projection_cap {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (a b w K : ℝ) (hab : a ≤ b) (hw : 0 < w) (hK : 0 ≤ K)
    (Y V : ℝ → Pos) (e : Pos) (he : ‖e‖ = 1) (g' : ℝ → ℝ)
    (hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => inner ℝ e (Y u)) (g' t) t)
    (hc : ContinuousOn g' (Icc a b)) (hmono : ∀ t ∈ Icc a b, w/2 ≤ g' t)
    (hV : ∀ t ∈ Icc a b, ‖Y t‖ < scRho N → ‖V t‖ ≤ K*w)
    (hint : IntegrableOn (fun t => inner ℝ (fineK F.E F.Kt N (Y t)) (V t)) (Icc a b)) :
    |charge N*(∫ t in Icc a b, inner ℝ (fineK F.E F.Kt N (Y t)) (V t))| ≤
      16*K*(2+max 0 (Bs 0))*sStar2 F.E N := by
  let ε := F.E.ε N
  let B := 2+max 0 (Bs 0)
  let g := fun t => inner ℝ e (Y t)
  let H := fun t => (1+|g t|/ε)^(-(2:ℝ))
  let f := fun t => inner ℝ (fineK F.E F.Kt N (Y t)) (V t)
  let M := B*(K*w)*4/ε^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hε' : 0 < ε := hε
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hocc : (∫ t in Icc a b, H t) ≤ 4*ε/w := by
    have hh := pi_projection_occupation ε (w/2) a b hε (by positivity) hab g g' hd hc hmono
    convert hh using 1 <;> ring
  have hpt (t : ℝ) (ht : t ∈ Icc a b) : ‖f t‖ ≤ M*H t := by
    by_cases hh : scRho N ≤ ‖Y t‖
    · unfold f
      rw [cap_fine_support hζ hsm hε hρ hh,inner_zero_left,norm_zero]
      exact mul_nonneg hM (Real.rpow_nonneg (by positivity) _)
    · have hcoef := hV t ht (lt_of_not_ge hh)
      have hk := cap_fine_bound hζ hsm hε hρ (Y t)
      have hp : |g t| ≤ ‖Y t‖ := by
        simpa only [g,he,one_mul] using abs_real_inner_le_norm e (Y t)
      have hscalar := cap_scalar_weight ε ‖Y t‖ (g t) hε hp
      calc
        _ ≤ ‖fineK F.E F.Kt N (Y t)‖*‖V t‖ := by
          simpa only [f,Real.norm_eq_abs] using abs_real_inner_le_norm (fineK F.E F.Kt N (Y t)) (V t)
        _ ≤ (B/(max ε ‖Y t‖)^2)*(K*w) := mul_le_mul hk hcoef (norm_nonneg _) (by positivity)
        _ = (B*(K*w))*(1/(max ε ‖Y t‖)^2) := by ring
        _ ≤ (B*(K*w))*(4/ε^2*H t) := mul_le_mul_of_nonneg_left hscalar (by positivity)
        _ = _ := by unfold M; ring
  have hg : ContinuousOn g (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hH : ContinuousOn H (Icc a b) := by
    unfold H
    apply ContinuousOn.rpow_const (continuousOn_const.add (hg.abs.div_const ε))
    intro t _
    left
    change 1+|g t|/ε ≠ 0
    exact ne_of_gt (by linarith [div_nonneg (abs_nonneg (g t)) hε'.le])
  have hmi : IntegrableOn (fun t => M*H t) (Icc a b) :=
    (continuousOn_const.mul hH).integrableOn_Icc (μ := volume)
  have hbnd : |∫ t in Icc a b, f t| ≤ M*(4*ε/w) := by
    calc
      _ ≤ ∫ t in Icc a b, ‖f t‖ := by rw [←Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ t in Icc a b, M*H t := setIntegral_mono_on hint.norm hmi measurableSet_Icc hpt
      _ = M*(∫ t in Icc a b, H t) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hocc hM
  change |charge N*(∫ t in Icc a b, f t)| ≤ _
  rw [abs_mul,abs_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_left hbnd hq).trans_eq ?_
  unfold M B sStar2
  change charge N*((2+max 0 (Bs 0))*(K*w)*4/ε^2*(4*ε/w)) =
    16*K*(2+max 0 (Bs 0))*(charge N/ε)
  field_simp [hε'.ne',hw.ne']
  <;> ring

end ChaosF.S7
