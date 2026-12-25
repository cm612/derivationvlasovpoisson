module
public import RieszChaos.ProofsB.InfoData.VariantActiveFamily
public import RieszChaos.ProofsB.InfoData.VariantPhaseGradientLip
public import RieszChaos.ProofsB.InfoData.VariantFlowEmbedding

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric CoulombCutoff
open scoped NNReal ContDiff

noncomputable def w1VariantSpatialCap (A : ℝ) : ℝ :=
  1+256*A*∫ v : Pos,w1PosWeight v

noncomputable def w1VariantScoreCap (L U τ : ℝ) : ℝ := L+U*(1+τ*L)

theorem w1_variant_spatial_cap_pos {A : ℝ} (hA : 0 ≤ A) : 0 < w1VariantSpatialCap A := by
  unfold w1VariantSpatialCap
  have hi : 0 ≤ ∫ v : Pos,w1PosWeight v := integral_nonneg w1_pos_weight_nonneg
  positivity

theorem w1_variant_phase_cap {A : ℝ} (hA : 0 ≤ A) {f : Phase  →  ℝ}
    (h : ∀ z,‖f z‖ ≤ A*w1PhaseWeight z) : ∀ z,f z ≤ A+1 := by
  intro z
  have hw : w1PhaseWeight z ≤ 1 := by
    unfold w1PhaseWeight
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_japaneseBracket z))
  have h' := (h z).trans (mul_le_of_le_one_right hA hw)
  linarith [le_abs_self (f z),Real.norm_eq_abs (f z)]

theorem w1_variant_spatial_cap_bound {A : ℝ} (hA : 0 ≤ A) {f : ℝ  →  Phase  →  ℝ} {t : ℝ}
    (hi : ∀ x,Integrable (fun v=>f t (x,v)))
    (h : ∀ z,‖f t z‖ ≤ A*w1PhaseWeight z) : ∀ x,spatialDensity f t x ≤ w1VariantSpatialCap A := by
  intro x
  have hpt (v : Pos) : f t (x,v) ≤ 256*A*w1PosWeight v := by
    have H := (h (x,v)).trans (mul_le_mul_of_nonneg_left (w1_phase_weight_product x v) hA)
    have H' := mul_le_mul_of_nonneg_right (w1_pos_weight_le_one x)
      (show 0 ≤ 256*A*w1PosWeight v by positivity [w1_pos_weight_nonneg v])
    rw [Real.norm_eq_abs] at H
    nlinarith [le_abs_self (f t (x,v))]
  have H := integral_mono (hi x) (w1_pos_weight_integrable.const_mul (256*A)) hpt
  rw [integral_const_mul] at H
  unfold spatialDensity w1VariantSpatialCap
  linarith

theorem w1_variant_active_score_cap {M ell m N : ℕ} {a T L R K U A c KL τ : ℝ}
    {W : ℕ  →  ℕ  →  ℝ} {α ρ : ℕ  →  ℝ} {χ : ℝ  →  ℝ} {B : Phase  →  ℝ} {h : Fin ell  →  Phase  →  ℝ}
    (P : W1VariantActiveFamily M ell m a T L R K U A c KL τ W α ρ χ B h)
    (hL : 0 < L) (hN : 2 ≤ N) {η : ParameterSpace ell} (hη : η∈doubledParameterBox a ell)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) :
    ‖velocityScore (variantDatumProfile (P.x η) N) t z‖ ≤ w1VariantScoreCap L U τ := by
  have HH := P.osc N hN η hη t ht z
  let v := (L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)
  have hv : ‖v‖ ≤ L := by
    unfold v
    have haxis : ‖(EuclideanSpace.single (0:Fin 3) (1:ℝ))‖=1 := by simp
    rw [norm_smul,Real.norm_eq_abs,haxis,mul_one,abs_mul,abs_of_pos hL]
    exact mul_le_of_le_one_right hL.le (Real.abs_cos_le_one _)
  have H := norm_sub_le (velocityScore (variantDatumProfile (P.x η) N) t z-v) (-v)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at H
  unfold w1VariantScoreCap
  exact H.trans (by linarith)


end RieszChaos.ProofsB
