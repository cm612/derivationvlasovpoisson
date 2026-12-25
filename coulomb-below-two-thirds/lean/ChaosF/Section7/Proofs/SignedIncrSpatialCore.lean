module
public import ChaosF.Section7.Proofs.SignedIncrPushOperator

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set Metric S6
open CoulombCutoff (Pos)
open scoped NNReal RealInnerProductSpace
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Combine the two-jet cancellation of the reference amplitude with
the inverse-map error. The constants are uniform in the force profile
and in the interpolation parameter. -/
theorem signed_incr_spatial_core (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ ψ Q V D : Pos → Pos) (b : Pos → ℝ) (a : Pos)
    (R ρ L e : ℝ), 0<R → 0<ρ → 0 ≤ L → 0 ≤ e →
    ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0) →
    dist (φ 0) 0 ≤ 1/8 → (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ φ x) →
    (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/2) →
    ψ 0=0 → ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) →
    (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
    (∀ x ∈ ball (0:Pos) 3, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) →
    (∀ x ∈ ball (0:Pos) 3, ∀ z ∈ ball (0:Pos) 3, ‖fderiv ℝ ψ x-fderiv ℝ ψ z‖ ≤ M*dist x z) →
    (∀ x ∈ ball (0:Pos) 3, dist (φ x) (ψ x) ≤ e) →
    (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ e) →
    (∀ x,1<‖x‖ → b x=0) →
    Continuous D → (∀ x,ρ<‖x‖ → D x=0) → (∀ x,D (-x)=-D x) →
    (∀ x,x ≠ 0 → DifferentiableAt ℝ D x) → Integrable (fun x => ‖fderiv ℝ D x‖) →
    let A := fun x => b x • ((innerSL ℝ (Q x)).smulRight (V x))
    ContDiffOn ℝ 2 A (ball (0:Pos) 3) →
    (∀ x ∈ ball (0:Pos) 3, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j A x‖ ≤ L) →
    |∫ x,b x*inner ℝ (fderiv ℝ D (a-R • φ x) (Q x)) (V x)| ≤ 
      (R^3)⁻¹*C*L*((ρ/R)^2+e)*(∫ y,‖fderiv ℝ D y‖) := by
  obtain ⟨K,hK,hψJ⟩ := signed_incr_smooth_amplitude M hM
  obtain ⟨C₁,hC₁,C₂,hC₂,hcmp⟩ := signed_incr_amplitude_compare_uniform
  let J := 2*C₁+C₂*(1+2*M)
  have hM₀ : 0 ≤ M := by linarith
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨2*K+3*J,by positivity,?_⟩
  intro φ ψ Q V D b a R ρ L e hR hρ hL he ha hc hφ hφn hψ₀ hψ hψn hψjet
    hψLip hval hder hb hD hsupp hodd hdiff hint A hA hAj
  let U := ball (0:Pos) 3
  let W := ball (0:Pos) 2
  let T := signedIncrPushOperator ψ A
  let E := fun x => signedIncrPushOperator φ A x-T x
  have hAd : ∀ x ∈ U, DifferentiableAt ℝ A x := fun x hx =>
    (hA.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hAe : ∀ x,1<‖x‖ → A x=0 := by
    intro x hx
    change b x • _ = _
    rw [hb x hx,zero_smul]
  have hA₀ (x : Pos) (hx : x ∈ U) : ‖A x‖ ≤ L := by
    simpa only [norm_iteratedFDeriv_zero] using hAj x hx 0 (by norm_num)
  have hALip (x : Pos) (hx : x ∈ U) (z : Pos) (hz : z ∈ U) : ‖A x-A z‖ ≤ L*dist x z := by
    rw [dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hAd
      (fun w hw => by simpa only [norm_iteratedFDeriv_one] using hAj w hw 1 (by norm_num))
      (convex_ball _ _) hz hx
  have hψd (x : Pos) (hx : x ∈ U) : DifferentiableAt ℝ ψ x :=
    (hψ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hψa₀ := frozen_map_approx_id ψ U (convex_ball _ _) hψd hψn
  have hψa : ApproximatesLinearOn ψ (ContinuousLinearMap.id ℝ Pos) U (1/4:ℝ≥0) :=
    hψa₀.mono_num (by exact_mod_cast (show (1:ℝ)/8 ≤ 1/4 by norm_num))
  obtain ⟨hφI,hφW,_,_,hanti⟩ := signed_incr_quarter_inverse φ ha hc
  obtain ⟨hψI,hψW,_,_,_⟩ := signed_incr_quarter_inverse ψ hψa (by rw [hψ₀,dist_self]; norm_num)
  obtain ⟨hT,hT₀,hT₂⟩ : ContDiff ℝ 2 T ∧ (∀ x,‖T x‖ ≤ K*L) ∧
      (∀ x,‖iteratedFDeriv ℝ 2 T x‖ ≤ K*L) :=
    hψJ ψ A L hL hψ₀ hψ hA hAe hψn hψjet hAj
  have hEm : Measurable E :=
    (signed_incr_push_operator_measurable φ A ha hc hA.continuousOn).sub hT.continuous.measurable
  have hE (y : Pos) : ‖E y‖ ≤ J*L*e := by
    by_cases hy : y ∈ W
    · have hh := hcmp φ ψ U A A y e e L M L 0 hL hM₀ hL le_rfl hφI hψI
        ⟨hφW hy,hψW hy⟩ hanti hval hder hφn
        (fun x hx => (hψn x hx).trans (by norm_num)) hψLip hA₀ hALip
        (fun x hx => by simp)
      dsimp only at hh
      unfold E T signedIncrPushOperator
      simp only [W,indicator_of_mem hy,frozenRecipJacobian]
      exact hh.trans_eq (by unfold J; ring)
    · unfold E T signedIncrPushOperator
      simp only [W,indicator_of_notMem hy,sub_self,norm_zero]
      positivity
  have hh := signed_incr_signed_spatial_bound φ ha hc hφ
    (fun x hx => frozen_det_ne_zero_on_half_ball _ (hφn x hx))
    b hb Q V D a R ρ hR hρ hD hsupp hodd hdiff hint T E hT hEm (K*L) (J*L*e) (K*L)
    (by positivity) (by positivity) (by positivity) hT₀ hT₂ hE
    (fun x => by rw [signed_incr_transported_operator_eq]; change _=T x+(signedIncrPushOperator φ A x-T x); abel)
  refine hh.trans ?_
  have ht : 0 ≤ ∫ y,‖fderiv ℝ D y‖ := integral_nonneg fun _ => norm_nonneg _
  have hp : 0 ≤ (ρ/R)^2 := sq_nonneg _
  have hu : 2*(K*L)*(ρ/R)^2+3*(J*L*e) ≤ (2*K+3*J)*L*((ρ/R)^2+e) := by
    nlinarith [mul_nonneg (mul_nonneg hJ hL) hp,mul_nonneg (mul_nonneg hK hL) he]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (R^3)⁻¹)) ht).trans_eq (by ring)

end ChaosF.S7
