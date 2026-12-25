module
public import ChaosF.Section7.Proofs.SignedIncrSignedSpatial

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric
open scoped NNReal RealInnerProductSpace

/-- Signed conditional bound after the transported amplitude has
been separated into a smooth part and a bounded error. Cancellation
gains two powers of the ratio of the fine and mesh radii. -/
theorem signed_incr_signed_spatial_bound (φ : Pos → Pos)
    (ha : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0))
    (hc : dist (φ 0) 0 ≤ 1/8)
    (hd : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ φ x)
    (hdet : ∀ x ∈ ball (0:Pos) 3, (fderiv ℝ φ x).det ≠ 0)
    (b : Pos → ℝ) (hb : ∀ x, 1<‖x‖ → b x=0)
    (Q V D : Pos → Pos) (a : Pos) (R ρ : ℝ) (hR : 0<R) (hρ : 0<ρ)
    (hDc : Continuous D) (hsupp : ∀ x,ρ<‖x‖ → D x=0) (hodd : ∀ x,D (-x)=-D x)
    (hD : ∀ x,x≠0 → DifferentiableAt ℝ D x)
    (hI : Integrable (fun x => ‖fderiv ℝ D x‖))
    (T E : Pos → Pos →L[ℝ] Pos) (hT : ContDiff ℝ 2 T) (hEm : Measurable E)
    (B δ K : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hT₀ : ∀ x,‖T x‖ ≤ B) (hT₂ : ∀ x,‖iteratedFDeriv ℝ 2 T x‖ ≤ K)
    (hE : ∀ x,‖E x‖ ≤ δ) (he : ∀ x,signedIncrTransported φ b Q V x=T x+E x) :
    |∫ x,b x*inner ℝ (fderiv ℝ D (a-R • φ x) (Q x)) (V x)|  ≤ 
      (R^3)⁻¹*(2*K*(ρ/R)^2+3*δ)*(∫ y,‖fderiv ℝ D y‖) := by
  let A : Pos →L[ℝ] Pos := (-R)⁻¹ • ContinuousLinearMap.id ℝ Pos
  let c : Pos := -A a
  let G := fun y => E (A y+c)
  have h₁ : ∀ y : Pos, (-R)⁻¹ • (y-a)=A y+c := by
    intro y
    change (-R)⁻¹ • (y-a) = (-R)⁻¹ • y + -((-R)⁻¹ • a)
    rw [smul_sub,sub_eq_add_neg]
  have hg : Measurable G := hEm.comp (A.continuous.add continuous_const).measurable
  have hAn : ‖A‖ ≤ R⁻¹ := by
    unfold A
    rw [norm_smul,norm_inv,norm_neg,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hh := signed_incr_cancel_with_error hρ D hDc hsupp hodd hD hI T G hT hg hT₂ A c B δ
    hB hδ hT₀ (fun x => hE _)
  rw [signed_incr_signed_spatial_exact φ ha hc hd hdet b hb Q V D a R hR,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (R^3)⁻¹)]
  have heq :
      (∫ y,signedIncrTrace (fderiv ℝ D y) (signedIncrTransported φ b Q V ((-R)⁻¹ • (y-a)))) =
      ∫ y,signedIncrTrace (fderiv ℝ D y) (T (A y+c)+G y) := by
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only; rw [he,h₁]
  rw [heq]
  have hS : 0 ≤ ∫ y,‖fderiv ℝ D y‖ := integral_nonneg fun _ => norm_nonneg _
  have hN : 2*(K*‖A‖^2)*ρ^2+3*δ  ≤  2*K*(ρ/R)^2+3*δ := by
    have hA₂ := pow_le_pow_left₀ (norm_nonneg A) hAn 2
    calc
      _  ≤  2*(K*(R⁻¹)^2)*ρ^2+3*δ := by gcongr
      _ = _ := by rw [div_eq_mul_inv,mul_pow]; ring
  exact ((mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hN hS)) (by positivity))).trans_eq
    (by ring)

end ChaosF.S7
