module
public import ChaosF.Section5.Proofs.TangentFlowC3
public import ChaosF.Section7.Proofs.SignedIncrFixedShiftJets
public import ChaosF.Section7.Proofs.SignedIncrMeasurableJets
public import ChaosF.Section6.Proofs.FrozenMeanIntegralJets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Filter ChaosF.Proofs ChaosF.S6
open scoped ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 500000 in
/-- A fixed phase translation retains its norm in the first three
velocity-difference jets, with no rescaling of the launch position. -/
theorem pinc_velocity_composition_jets {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : ℝ) (hC : 0<C) (Φ Ψ : X×X→X×X)
    (hΦ : ContDiff ℝ 3 Φ) (hΨ : ContDiff ℝ 3 Ψ)
    (hΦb : ∀ j,1≤j→j≤3→∀ x,‖iteratedFDeriv ℝ j Φ x‖≤C)
    (hΨb : ∀ j,1≤j→j≤3→∀ x,‖iteratedFDeriv ℝ j Ψ x‖≤C)
    (z d w : X×X) (hd : ‖d‖≤‖w‖) :
    let K := 2*(max 1 C+1)^3
    let V := fun x : X => (Ψ (Φ (x,z.2)+d)).2-(Ψ (Φ (x,z.2))).2
    ContDiff ℝ 2 V ∧ ∀ x,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j V x‖≤K*‖w‖ := by
  let B := max 1 C
  let K := 2*(B+1)^3
  dsimp only
  let G := fun p : X×X => (Ψ p).2
  have hG : ContDiff ℝ 3 G := hΨ.snd
  have hS : ‖ContinuousLinearMap.snd ℝ X X‖≤1 := by
    apply (ContinuousLinearMap.snd ℝ X X).opNorm_le_bound zero_le_one
    intro p
    simpa using norm_snd_le p
  have hGb (x : X×X) (j : ℕ) (hj : 1≤j) (hj₃ : j≤3) : ‖iteratedFDeriv ℝ j G x‖≤C := by
    have hjc : (j:ℕ∞ω)≤3 := by exact_mod_cast hj₃
    have H := (ContinuousLinearMap.snd ℝ X X).norm_iteratedFDeriv_comp_left
      (x:=x) (n:=j) hΨ.contDiffAt hjc
    exact H.trans ((mul_le_mul hS (hΨb j hj hj₃ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  let H := fun p : X×X => G (p+d)-G p
  obtain ⟨hHs,hHb⟩ := signed_incr_fixed_shift_jets G d hG C hGb
  let J : X→L[ℝ] X×X := ContinuousLinearMap.inl ℝ X X
  have hJ : ‖J‖≤1 := by
    apply J.opNorm_le_bound zero_le_one
    intro x
    simp [J,Prod.norm_def]
  let A := fun x : X=>Φ (J x+(0,z.2))
  have hA : ContDiff ℝ 3 A := hΦ.comp (J.contDiff.add contDiff_const)
  have hAb (x : X) (j : ℕ) (hj : 1≤j) (hj₂ : j≤2) : ‖iteratedFDeriv ℝ j A x‖≤B^j := by
    have hjc : (j:ℕ∞ω)≤3 := by exact_mod_cast (show j≤3 by omega)
    have H := norm_iteratedFDeriv_affine_le Φ J (0,z.2) j (hΦ.of_le hjc) x
    refine H.trans ((mul_le_mul (hΦb j hj (by omega) (J x+(0,z.2))) (pow_le_one₀ (norm_nonneg _) hJ) (by positivity) hC.le).trans ?_)
    rw [mul_one]
    exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  have he : (fun x : X => (Ψ (Φ (x,z.2)+d)).2-(Ψ (Φ (x,z.2))).2)=H ∘ A := by
    funext x
    simp [H,A,G,J]
  rw [he]
  refine ⟨hHs.comp (hA.of_le (by norm_num)),?_⟩
  intro x j hj
  have hjc : (j:ℕ∞ω)≤2 := by exact_mod_cast hj
  have hD : C*‖d‖≤C*‖w‖ := mul_le_mul_of_nonneg_left hd hC.le
  have hE := norm_iteratedFDeriv_comp_le hHs (hA.of_le (by norm_num)) hjc x
    (fun i hi=>hHb (A x) i (hi.trans hj)) (fun i hi hi' => hAb x i hi (hi'.trans hj))
  refine hE.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)) (by unfold B; positivity)).trans ?_)
  have hB₀ : 1≤B := le_max_left _ _
  have hBC : C≤B := le_max_right _ _
  have hcoef : (j.factorial:ℝ)*C*B^j≤K := by
    have hBnon : 0≤B := zero_le_one.trans hB₀
    have hc := mul_le_mul_of_nonneg_right (show (j.factorial:ℝ)≤2 by interval_cases j <;> norm_num [Nat.factorial]) hC.le
    have hb3 : B^j≤(B+1)^2 := (pow_le_pow_left₀ hBnon (by linarith) j).trans
      (pow_le_pow_right₀ (by linarith) hj)
    calc
      _≤(2*(B+1))*(B+1)^2 := mul_le_mul (hc.trans (by linarith)) hb3 (by positivity) (by positivity)
      _=_ := by unfold K; ring
  change _≤K*‖w‖
  linear_combination ‖w‖*hcoef

set_option maxHeartbeats 500000 in
/-- Integrating a velocity difference over the actual suffix duration
retains that duration in the positive-order spatial jets. -/
theorem pinc_integral_composition_jets {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (V₀ : ℝ → X → X) (b u T τ : ℝ)
    (hu : u∈Icc b T) (hlen : u-b≤τ) (K : ℝ) (hK : 0≤K) (W : ℝ) (hW : 0≤W) (c : X)
    (hV : ∀ t∈Icc b T,ContDiff ℝ 2 (V₀ t) ∧
       ∀ x,∀ j≤(2:ℕ),‖iteratedFDeriv ℝ j (V₀ t) x‖≤K*W)
    (hc : ∀ x,ContinuousOn (fun t=>V₀ t x) (Icc b T)) :
    let U := fun x : X => (∫ t in Icc b u,V₀ t x)+c
    ContDiff ℝ 2 U ∧
      ∀ x,∀ j,1≤j→j≤2→‖iteratedFDeriv ℝ j U x‖≤K*τ*W := by
  dsimp only
  let κ := fun t : ℝ => max b (min u t)
  have hκc : Continuous κ := continuous_const.max (continuous_const.min continuous_id)
  have hκ (t : ℝ) : κ t∈Icc b u := ⟨le_max_left _ _,max_le hu.1 (min_le_left _ _)⟩
  have hκ' (t : ℝ) : κ t∈Icc b T := ⟨(hκ t).1,(hκ t).2.trans hu.2⟩
  have hκeq (t : ℝ) (ht : t∈Icc b u) : κ t=t := by
    unfold κ
    rw [min_eq_right ht.2,max_eq_right ht.1]
  let V := fun t=>V₀ (κ t)
  have hVs (t : ℝ) : ContDiff ℝ 2 (V t) := (hV _ (hκ' t)).1
  have hVm (x : X) : Measurable (fun t=>V t x) := by
    apply Continuous.measurable
    exact continuousOn_univ.mp ((hc x).comp hκc.continuousOn (fun t _=>hκ' t))
  let μ : Measure ℝ := volume.restrict (Icc b u)
  letI : IsFiniteMeasure μ := by
    unfold μ
    infer_instance
  let p := fun x t j=>iteratedFDeriv ℝ j (V t) x
  have hM (x : X) (_hx : x∈(univ : Set X)) (j : ℕ) (hj : j≤2) :
      AEStronglyMeasurable (fun t=>p x t j) μ :=
    (signed_incr_spatial_jet_measurable V hVm hVs x j hj).aestronglyMeasurable
  have hB : ∀ᵐ t ∂μ,∀ x∈(univ : Set X),∀ j≤(2:ℕ),‖p x t j‖≤K*W :=
    Eventually.of_forall fun t x _ j hj=>(hV _ (hκ' t)).2 x j hj
  have hT := frozen_integral_spatial_jets μ univ isOpen_univ 2 (fun x t=>V t x) p
    (fun _=>K*W) hM hB
    (Eventually.of_forall fun t=>(hVs t).ftaylorSeries.hasFTaylorSeriesUpToOn univ)
  let G := fun x : X=>∫ t,V t x ∂μ
  have hG : ContDiff ℝ 2 G := contDiffOn_univ.mp hT.1
  have he : (fun x : X=>(∫ t in Icc b u,V₀ t x)+c)=fun x=>G x+c := by
    funext x
    congr 1
    unfold G μ
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact congrArg (fun t=>V₀ t x) (hκeq t ht).symm
  rw [he]
  refine ⟨hG.add contDiff_const,?_⟩
  intro x j hj hj₂
  rw [iteratedFDeriv_add_const_apply hj]
  have hμ : μ.real univ≤τ := by
    unfold μ
    rw [measureReal_restrict_apply_univ,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1)]
    exact hlen
  exact ((hT.2 x (mem_univ x) j hj₂).2.trans (mul_le_mul_of_nonneg_left hμ (mul_nonneg hK hW))).trans_eq (by ring)

end ChaosF.S7
