module

public import RieszChaos.ProofsB.InfoGram.CoordinateForceDerivative
public import RieszChaos.ProofsB.InfoGram.ShortPointwiseScoreEqWithin
public import RieszChaos.ProofsB.InfoGram.RelativeFieldChange
public import RieszChaos.ProofsB.InfoGram.VelocityScoreParameterContinuity
public import RieszChaos.ProofsB.Dense.SmoothDatumFrame

/-! # Actual canonical coordinate scores obey the genuine pulled-back row equation -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology Metric RieszChaos.Proofs
open scoped InnerProductSpace RealInnerProductSpace

set_option maxHeartbeats 1800000 in
theorem infoGram_coordinate_pointwise_score {ell : ℕ} {T t d B H S C : ℝ}
    (hT : 0 < T) (ht : t∈fixedTimeInterval T) (hd : 0 < d)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (X : Euc ell→FixedDatumRaw) (hData : ∀ η∈cube 0 d,IsSmoothFixedDatum T (X η))
    {η : Euc ell} (hη : η∈cube 0 d) (i : Fin ell)
    {Φ : ℝ→ℝ→Phase→Phase}
    (HΦ : SoftVlasovFrameFields T (fixedDatumProfile (X η)) Φ)
    (hΦc : Continuous (fun p : (ℝ×ℝ)×Phase=>Φ p.1.1 p.1.2 p.2))
    (hCap : ∀ ξ∈cube 0 d,∀ s∈softTimeInterval T,∀ z,
      ‖velocityScore (fixedDatumProfile (X ξ)) s z‖ ≤ S)
    (hLip : ∀ ξ∈cube 0 d,∀ s∈softTimeInterval T,∀ z w,
      ‖velocityScore (fixedDatumProfile (X ξ)) s z-velocityScore (fixedDatumProfile (X ξ)) s w‖
        ≤ S*phaseDist z w)
    (hRow : ∀ s∈softTimeInterval T,∀ x : Pos,
      (∫ z : Phase,fixedDatumProfile (X η) s z*‖rieszKernel 2 (x-z.1)‖) ≤ C) :
    let f (ξ : Euc ell) := fixedDatumProfile (X ξ)
    let l (s : ℝ) (z : Phase) (ξ : Euc ell) := Real.log (f ξ s z)
    (∀ s∈softTimeInterval T,∀ z,ContDiffOn ℝ 3 (l s z) (cube 0 d)) →
    (∀ s∈softTimeInterval T,∀ z ξ,ξ∈cube 0 d→∀ j,|scoreCoord (cube 0 d) (l s z) ξ j| ≤ B) →
    (∀ s∈softTimeInterval T,∀ z ξ,ξ∈cube 0 d→∀ j j',|hessCoord (cube 0 d) (l s z) ξ j j'| ≤ H) →
    let w (s : ℝ) (z : Phase) := scoreCoord (cube 0 d) (l s (Φ s 0 z)) η i
    ∀ z, w t z=scoreCoord (cube 0 d) (l 0 z) η i -
      ∫ s in (0:ℝ)..t,∫ p,pulledBackKernel 2 (f η) Φ s z p*w s p ∂(vlasovMeasure (f η) 0) := by
  intro f l hreg hscore hess w z
  let line := coordLine η d i
  let a := (η i+d)/(2*d)
  let V := Icc (0:ℝ) 1
  have ha : a∈V := coordLine_t_mem η d hd hη i
  have hAt : line a=η := coordLine_at η d hd i
  have hl (s : ℝ) (hs : s∈V) : line s∈cube 0 d := coordLine_mem η d hd hη i s hs
  let Y (s : ℝ) := X (line s)
  let G (s : ℝ) (p : Phase) (b : ℝ) := f (line b) s p
  let g' (s : ℝ) (p : Phase) := f η s p*((2*d)*scoreCoord (cube 0 d) (l s p) η i)
  let M := 2*d*B
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hy (s : ℝ) (hs : s∈V) : IsFiniteFixedDatum 1 T (Y s) :=
    (hData _ (hl s hs)).toFinite 1
  have hf (s : ℝ) (hs : s∈V) : SoftProfileCoulomb T (fixedDatumProfile (Y s)) :=
    dense_smooth_to_soft (hData _ (hl s hs))
  have hRef : fixedDatumProfile (Y a)=f η := by unfold Y f; rw [hAt]
  have hYΦ : SoftVlasovFrameFields T (fixedDatumProfile (Y a)) Φ := hRef.symm ▸ HΦ
  have hD (s : ℝ) (hs : s∈softTimeInterval T) (x : Pos) :=
    infoGram_coordinate_force_derivative hd hB hH hs f
      (fun ξ hξ=>dense_smooth_to_soft (hData ξ hξ)) (fun ξ hξ=>(hData ξ hξ).mass_one s hs)
      (hreg s hs) (fun ξ hξ z i=>hscore s hs z ξ hξ i) (hess s hs) hη i ha
  have hcoord (s : ℝ) (hs : s∈softTimeInterval T) :
      (fun p=>f (line a) s p*(2*d*scoreCoord (cube 0 d) (l s p) (line a) i))=g' s := by
    rw [hAt]
  have hDer (s : ℝ) (hs : s∈softTimeInterval T) (p : Phase) :
      HasDerivWithinAt (G s p) (g' s p) V a := by
    have H := (hD s hs (0:Pos)).1 a ha p
    change HasDerivWithinAt (G s p) ((fun p=>f (line a) s p*(2*d*scoreCoord (cube 0 d) (l s p) (line a) i)) p) V a at H
    rwa [hcoord s hs] at H
  have hmass (s : ℝ) (hs : s∈softTimeInterval T) : Integrable (g' s) ∧ (∫ p,g' s p)=0 := by
    have H := (hD s hs (0:Pos)).2
    exact ⟨hcoord s hs ▸ H.1,hcoord s hs ▸ H.2.1⟩
  have hforce (s : ℝ) (hs : s∈softTimeInterval T) (x : Pos) :
      Integrable (fun p : Phase=>g' s p • rieszKernel 2 (x-p.1)) ∧
      HasDerivWithinAt (fun b=>rieszField 2 (f (line b)) s x)
        (∫ p : Phase,g' s p • rieszKernel 2 (x-p.1)) V a := by
    have H := (hD s hs x).2.2.2 x
    exact hcoord s hs ▸ H
  have hlog (s : ℝ) (hs : s∈softTimeInterval T) (b : ℝ) (hb : b∈V) (p : Phase) :
      |l s p (line b)-l s p (line a)| ≤ M*|b-a| :=
    ((infoGram_coordinate_density_envelope hd hB (fun ξ=>f ξ s p)
      (fun ξ hξ=>(hData ξ hξ).positive s hs p) (hreg s hs p)
      (fun ξ hξ j=>hscore s hs p ξ hξ j) η hη i).2 a ha b hb).1
  have hsT {s : ℝ} (hs : s∈Ioc (0:ℝ) t) : s∈softTimeInterval T := ⟨hs.1.le,hs.2.trans ht.2⟩
  have hVelC (b : ℝ) (hb : b∈V) :
      ContinuousOn (fun s=>velocityScore (f (line b)) s (Φ s 0 z)) (softTimeInterval T) :=
    (soft_velocityScore_continuousOn (hf b hb) hT).comp
      (continuous_id.prodMk (hΦc.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))).continuousOn
      (fun s hs=>⟨hs,mem_univ _⟩)
  have hFieldC (b : ℝ) (hb : b∈V) :
      ContinuousOn (fun s=>rieszField 2 (f (line b)) s (Φ s 0 z).1) (softTimeInterval T) :=
    (soft_rieszField_continuousOn (hf b hb)).comp
      (continuous_id.prodMk (continuous_fst.comp (hΦc.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)))).continuousOn
      (fun s hs=>⟨hs,mem_univ _⟩)
  have hDiff := infoGram_short_pointwise_score_eq_within ht Y g' ha
    (uniqueDiffOn_Icc (by norm_num) a ha) hy hYΦ (hf a ha) hT.le z
    (hDer 0 ⟨le_rfl,hT.le⟩ z) (hDer t ht (Φ t 0 z))
    (fun s hs=>hmass s (hsT hs)) (fun s hs=>(hforce s (hsT hs) (Φ s 0 z).1).1)
  have hEnv : ∃ Z : ℝ→ℝ,IntegrableOn Z (Ioc 0 t) ∧
      ∀ b∈V,∀ s∈Ioc 0 t,
      |inner ℝ (velocityScore (f (line b)) s (Φ s 0 z))
        ((b-a)⁻¹ • (rieszField 2 (f η) s (Φ s 0 z).1-rieszField 2 (f (line b)) s (Φ s 0 z).1))| ≤ Z s := by
    refine ⟨fun _=>S*(Real.exp M*M*C),integrable_const _,?_⟩
    intro b hb s hs
    have hd1 : |b-a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩
    have hQ := infoGram_relative_field_change (hf a ha) (hf b hb) (hsT hs) hM (abs_nonneg _) hd1
      (hlog s (hsT hs) b hb) ((Φ s 0 z).1)
    have hQ' : ‖rieszField 2 (f (line b)) s (Φ s 0 z).1-rieszField 2 (f η) s (Φ s 0 z).1‖
        ≤ (Real.exp M*M*|b-a|)*C := by
      change ‖rieszField 2 (f (line b)) s (Φ s 0 z).1-rieszField 2 (f (line a)) s (Φ s 0 z).1‖ ≤ _ at hQ
      rw [hAt,hRef] at hQ
      exact hQ.trans (mul_le_mul_of_nonneg_left (hRow s (hsT hs) _) (by positivity))
    have hF : ‖(b-a)⁻¹ • (rieszField 2 (f η) s (Φ s 0 z).1-rieszField 2 (f (line b)) s (Φ s 0 z).1)‖
        ≤ Real.exp M*M*C := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,norm_sub_rev]
      by_cases hba : b=a
      · simp [hba]; positivity
      · refine (mul_le_mul_of_nonneg_left hQ' (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
        field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hba)]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hCap _ (hl b hb) s (hsT hs) _) hF (norm_nonneg _) hS)

  have hE := hDiff
    (fun s hs=>infoGram_velocity_score_parameter_continuity ha (hsT hs) hM hS
      (fun b=>f (line b)) hf (fun b hb=>hlog s (hsT hs) b hb) (fun b hb=>hLip _ (hl b hb) s (hsT hs)) _)
    (fun s hs=>(hforce s (hsT hs) (Φ s 0 z).1).2)
    (fun b hb=>((hVelC b hb).inner ((hFieldC a ha).sub (hFieldC b hb))).mono
      (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1)
    (by simpa only [Y,f,hAt,Function.comp_def] using hEnv)
  change g' t (Φ t 0 z)/fixedDatumProfile (Y a) t (Φ t 0 z)=_ at hE
  have hcalc (s : ℝ) (p : Phase) (hs : s∈softTimeInterval T) :
      g' s p / f η s p=(2*d)*scoreCoord (cube 0 d) (l s p) η i := by
    have hp : f η s p≠0 := ((hData _ hη).positive s hs p).ne'
    dsimp only [g']
    field_simp [hp]
  simp only [hRef] at hE
  have hEq : (fun s=>∫ p,pulledBackKernel 2 (f η) Φ s z p *
      (g' s (Φ s 0 p)/f η s (Φ s 0 p)) ∂(vlasovMeasure (f η) 0)) =ᵐ[volume.restrict (uIoc 0 t)]
      (fun s=>(2*d)*(∫ p,pulledBackKernel 2 (f η) Φ s z p*w s p ∂(vlasovMeasure (f η) 0))) := by
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p=>by dsimp [w]; rw [hcalc s (Φ s 0 p) (hsT hs)]; ring
  have hIntEq : (∫ s in (0:ℝ)..t,∫ p,pulledBackKernel 2 (f η) Φ s z p *
        (g' s (Φ s 0 p)/f η s (Φ s 0 p)) ∂(vlasovMeasure (f η) 0)) =
      ∫ s in (0:ℝ)..t,(2*d)*(∫ p,pulledBackKernel 2 (f η) Φ s z p*w s p ∂(vlasovMeasure (f η) 0)) := by
    rw [uIoc_of_le ht.1] at hEq
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae hEq
  rw [hcalc t (Φ t 0 z) ht,hcalc 0 z ⟨le_rfl,hT.le⟩,hIntEq,
    intervalIntegral.integral_const_mul] at hE
  exact (mul_left_cancel₀ (by positivity : (2*d)≠0)
    (show (2*d)*w t z=(2*d)*(scoreCoord (cube 0 d) (l 0 z) η i-
      ∫ s in (0:ℝ)..t,∫ p,pulledBackKernel 2 (f η) Φ s z p*w s p ∂(vlasovMeasure (f η) 0)) by
        rw [mul_sub]; exact hE))
end RieszChaos.ProofsB
