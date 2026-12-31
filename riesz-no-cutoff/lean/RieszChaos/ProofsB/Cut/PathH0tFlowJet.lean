module

public import RieszChaos.ProofsB.Cut.PathH0tFlowGrowth
public import RieszChaos.ProofsB.Cut.PathH0tPredicted
public import RieszChaos.ProofsB.Cut.MovingFlow

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter
open scoped NNReal

set_option maxHeartbeats 650000 in
private theorem cut_path_flow_final_jet {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {K : NNReal} {F : ℝ → X → X}
    (hc : Continuous (Function.uncurry F)) (hd : ∀ t, Differentiable ℝ (F t))
    (hD : Continuous (fun p : ℝ × X => fderiv ℝ (F p.1) p.2))
    (hK : ∀ t z, ‖fderiv ℝ (F t) z‖ ≤ (K:ℝ)) {φ : ℝ → ℝ → X → X}
    (hφ : CoulombCutoff.IsTimeDepFlow F φ) (s t : ℝ) (z : X) :
    HasFDerivAt (fun p : ℝ × X => φ p.1 s p.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (F t (φ t s z))).coprod (fderiv ℝ (φ t s) z)) (t,z) := by
  have hLip := CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hd hK
  let f₁ : ℝ → X → ℝ →L[ℝ] X := fun t z =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (F t (φ t s z))
  let f₂ : ℝ → X → X →L[ℝ] X := fun t z => fderiv ℝ (φ t s) z
  have hj : Continuous (fun p : ℝ × X => φ p.1 s p.2) :=
    (hφ.continuous_joint hLip).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hc₁ : Continuous (Function.uncurry f₁) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ X 1).continuous.comp
      (hc.comp (continuous_fst.prodMk hj))
  have hc₂ : Continuous (Function.uncurry f₂) :=
    CoulombCutoff.continuous_fderiv_timedepFlow_final hc hd hD hK hφ s
  have hs : ∀ p : ℝ × X, HasStrictFDerivAt (fun q : ℝ × X => φ q.1 s q.2)
      ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p := by
    intro p
    exact hasStrictFDerivAt_uncurry_coprod (f := fun t z => φ t s z) (f₁ := f₁) (f₂ := f₂)
      (Eventually.of_forall fun v => (hφ.deriv s v.2 v.1).hasFDerivAt)
      (Eventually.of_forall fun v =>
        ((CoulombCutoff.flow_fderiv_continuous_bound hc hd hD hK hφ v.1 s).1 v.2).hasFDerivAt)
      hc₁.continuousAt hc₂.continuousAt
  exact (hs (t,z)).hasFDerivAt

set_option maxHeartbeats 650000 in
/-- The clamped smooth flow supplies the linear independent-path jet
for every fixed finite particle system. -/
theorem cut_path_independent_jet_of_field (D : CutTrial) {K : NNReal} :
    let F := CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)
    Continuous (Function.uncurry F) →
    (∀ t, Differentiable ℝ (F t)) →
    Continuous (fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2) →
    (∀ t z, ‖fderiv ℝ (F t) z‖ ≤ (K:ℝ)) →
    cut_path_independent_jet_at D := by
  intro F hc hd hD hK N k
  obtain ⟨A,hA,hF,hGrowth⟩ := cut_path_flow_growth D
  let B := Real.exp (K:ℝ)
  have hB : 1 ≤ B := by simpa [B] using Real.exp_le_exp.mpr K.2
  have hBn : 0 ≤ B := zero_le_one.trans hB
  let C := A + 2*A*(1+A) + B*(1+A)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL := CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hd hK
  refine ⟨C,hC,fun u hu x => ?_⟩
  let s := x.1
  let z := x.2 k
  let v := 1 + ‖x.2‖
  have hv : 1 ≤ v := le_add_of_nonneg_right (norm_nonneg _)
  have hz : 1 + ‖z‖ ≤ v := add_le_add_right (norm_le_pi_norm x.2 k) _
  have hval : ‖D.flow.Φ (s+u) s z‖ ≤ A*v :=
    (hGrowth s u hu z).trans (mul_le_mul_of_nonneg_left hz hA)
  refine ⟨hval.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hv)),?_⟩
  · have hC₁ : 0 ≤ 2*A*(1+A) + B*(1+A) := by positivity
    unfold C
    linarith
  let G (p : ℝ × ℝ × Config N) := (p.2.1+p.1,D.flow.Φ s p.2.1 (p.2.2 k))
  let H (p : ℝ × Phase) := D.flow.Φ p.1 s p.2
  let L := fderiv ℝ (D.flow.Φ (s+u) s) z
  let Y := D.flow.Φ (s+u) s z
  have hGy : G (u,x) = (s+u,z) := by unfold G; rw [D.clamped.self]
  have hH := cut_path_flow_final_jet hc hd hD hK D.clamped s (s+u) z
  rw [← hGy] at hH
  have hId : fderiv ℝ (D.flow.Φ s s) z = ContinuousLinearMap.id ℝ Phase := by
    rw [show D.flow.Φ s s = id from funext (D.clamped.self s)]
    exact fderiv_id
  have hInit := (CoulombCutoff.hasFDerivAt_timedepFlow_initial hc hd hD hK D.clamped s).2 s z
  rw [hId] at hInit
  let T : (ℝ × ℝ × Config N) →L[ℝ] (ℝ × Phase) :=
    ((ContinuousLinearMap.fst ℝ ℝ (Config N)).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Config N)).comp (ContinuousLinearMap.snd ℝ ℝ _)))
  have hT : HasFDerivAt (fun p : ℝ × ℝ × Config N => (p.2.1,p.2.2 k)) T (u,x) := T.hasFDerivAt
  have hT' : HasFDerivAt (fun p : ℝ × ℝ × Config N => p.2.1+p.1) _ (u,x) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (u,x))).fst.add
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (u,x)))
  have hT₀ : (s,z) = (fun p : ℝ × ℝ × Config N => (p.2.1,p.2.2 k)) (u,x) := rfl
  rw [hT₀] at hInit
  have hInner := hInit.comp (u,x) hT
  change HasFDerivAt (fun p : ℝ × ℝ × Config N => D.flow.Φ s p.2.1 (p.2.2 k)) _ (u,x) at hInner
  have hGD : HasFDerivAt G _ (u,x) := hT'.prodMk hInner
  have hP : (fun p : ℝ × ℝ × Config N => independentPath D.flow.Φ p.2.1 p.1 (p.2.2 k)) =
      H ∘ G := by
    funext p
    exact CoulombCutoff.timedepFlow_comp hc hL D.clamped _ _ _ _
  rw [hP,(hH.comp (u,x) hGD).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (zero_le_one.trans hv))
  intro w
  change ‖(w.2.1+w.1) • F (s+u) Y + L (w.2.1 • (-F s z) + w.2.2 k)‖ ≤ (C*v)*‖w‖
  have hw₀ : ‖w.1‖ ≤ ‖w‖ := le_max_left ..
  have hw₁ : ‖w.2.1‖ ≤ ‖w‖ := (le_max_left ..).trans (le_max_right ..)
  have hw₂ : ‖w.2.2 k‖ ≤ ‖w‖ := (norm_le_pi_norm w.2.2 k).trans
    ((le_max_right ..).trans (le_max_right ..))
  have hphase : ‖L‖ ≤ B := by
    have h := (CoulombCutoff.flow_fderiv_continuous_bound hc hd hD hK D.clamped (s+u) s).2.2 z
    refine h.trans ?_
    rw [show s+u-s = u by ring,abs_of_nonneg hu.1]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right K.2 hu.2)
  have hsF : ‖F s z‖ ≤ A*v := (hF s z).trans (mul_le_mul_of_nonneg_left hz hA)
  have htF : ‖F (s+u) Y‖ ≤ A*(1+A)*v := by
    refine (hF _ _).trans ?_
    have hv' : 1+‖Y‖ ≤ (1+A)*v := by
      dsimp only [Y] at *
      nlinarith only [hv,hval]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hv' hA
  have htime : ‖w.2.1+w.1‖ ≤ 2*‖w‖ := (norm_add_le _ _).trans
    ((add_le_add hw₁ hw₀).trans_eq (by ring))
  have hsum : ‖w.2.1 • (-F s z) + w.2.2 k‖ ≤ (1+A)*v*‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_neg]
    have h := add_le_add (mul_le_mul hw₁ hsF (norm_nonneg _) (norm_nonneg _)) hw₂
    exact h.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (norm_nonneg w)])
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have h := add_le_add (mul_le_mul htime htF (norm_nonneg _) (by positivity))
    ((L.le_opNorm _).trans (mul_le_mul hphase hsum (norm_nonneg _) hBn))
  exact h.trans (by
    unfold C
    nlinarith only [mul_nonneg hA (mul_nonneg (zero_le_one.trans hv) (norm_nonneg w))])

end RieszChaos.ProofsB
