module

public import RieszChaos.ProofsB.Cut.MixJetSquareCore
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Mid.MidBallImpulseL2
public import RieszChaos.ProofsB.Mid.MidBallImpulseMeas
public import RieszChaos.ProofsB.Mid.MidSecondRowReal

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos RieszChaos.N2
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 730000 in
theorem cut_mix_ball_impulse_L2 (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ L : ℝ, 0 < L → L ≤ H → ∀ a : ℝ, 0 < a → a ≤ 1 →
        ∀ p : Phase, let F := midBallImpulse D.α D.flow.Φ s L a p
          Integrable (fun z => F z^2) (vlasovMeasure (D.F N) s) ∧
          (∫ z, F z^2 ∂vlasovMeasure (D.F N) s) ≤ C*L*a^(4-2*D.α) := by
  let hpush := fun N hN => cut_mix_canonical_measure_preserving D hm N hN
  obtain ⟨C₁,hC₁,H₁⟩ := cut_mix_one_radius D hm hpush
  obtain ⟨C₂,hC₂,H,hH,hH1,H₂⟩ := cut_mix_two_radius D hm hpush
  let C := (10*((2:ℝ)^D.α+1)*(1+(C₁+C₂)))^2
  refine ⟨C,by dsimp [C]; positivity,H,hH,hH1,?_⟩
  intro N hN s hs L hL hLH a ha ha1 x F
  have hL1 := hLH.trans hH1
  let r := a/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hr2 : 2*r = a := by dsimp [r]; ring
  let P := fun u x z => ({w : Phase | ‖relPos D.flow.Φ (s+u) s w x‖ ≤ a}).indicator
    (fun _ => a^(-D.α)) z
  have hp (u : ℝ) (hu : u ∈ Ioc (0:ℝ) L) (x z : Phase) :
      |P u x z| ≤ 1*(2:ℝ)^D.α*r^(-D.α)*
        (shgVis D.T D.flow.Φ s r x u).indicator (fun _ => (1:ℝ)) z + 1*r^(3-D.α) := by
    rw [shgVis_eq D.hT hs hL1 (Ioc_subset_Icc_self hu),hr2]
    let E : Set Phase := {w | ‖(D.flow.Φ (s+u) s x).1 - (D.flow.Φ (s+u) s w).1‖ ≤ a}
    have hE : {w : Phase | ‖relPos D.flow.Φ (s+u) s w x‖ ≤ a} = E := by
      ext w
      simp only [E,mem_ofPred_eq,relPos,position,norm_sub_rev (D.flow.Φ (s+u) s w).1]
    unfold P
    rw [hE]
    change |E.indicator (fun _ => a^(-D.α)) z| ≤
      1*(2:ℝ)^D.α*r^(-D.α)*E.indicator (fun _ => (1:ℝ)) z + 1*r^(3-D.α)
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz,indicator_of_mem hz,abs_of_nonneg (Real.rpow_nonneg ha.le _),mul_one,one_mul,one_mul]
      have hpow := Real.rpow_le_rpow_of_nonpos hr (by dsimp [r]; linarith : r ≤ a) (by linarith [D.hα.one_lt] : -D.α ≤ 0)
      have htwo := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) D.hα.pos.le
      exact hpow.trans ((le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) htwo).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))
    · simp only [indicator_of_notMem hz,abs_zero,mul_zero,zero_add,one_mul]
      exact Real.rpow_nonneg hr.le _
  have Hrow := cut_mix_square_core D hN hpush zero_le_one hC₁ hC₂ (H₁ N hN) (H₂ N hN)
    hH1 (sub_nonneg.mpr hα2) (le_refl (2-D.α)) hs hr hr1 hL.le hL1 hLH P hp x
  have hpow : r^(2*(2-D.α)) ≤ a^(4-2*D.α) := by
    rw [show 4-2*D.α = 2*(2-D.α) by ring]
    exact Real.rpow_le_rpow hr.le (by dsimp [r]; linarith) (by linarith)
  let g : Phase × ℝ → ℝ := fun q =>
    ({w : Phase | ‖relPos D.flow.Φ (s+q.2) s w x‖ ≤ a}).indicator (fun _ => a^(-D.α)) q.1
  have harg : Measurable (fun q : Phase × ℝ => (s+q.2,s)) :=
    (measurable_const.add measurable_snd).prodMk measurable_const
  have hA : Measurable (fun q : Phase × ℝ => (D.flow.Φ (s+q.2) s q.1).1) :=
    (D.flow.measurable.comp (harg.prodMk measurable_fst)).fst
  have hX : Measurable (fun q : Phase × ℝ => (D.flow.Φ (s+q.2) s x).1) :=
    (D.flow.measurable.comp (harg.prodMk measurable_const)).fst
  have hgm : Measurable g := by
    exact measurable_const.indicator (measurableSet_le (hA.sub hX).norm measurable_const)
  have hM : Measurable F := by
    have H : Measurable (fun z => ∫ u, g (z,u) ∂volume.restrict (Ioc (0:ℝ) L)) :=
      hgm.stronglyMeasurable.integral_prod_right'.measurable
    unfold F midBallImpulse
    simp_rw [intervalIntegral.integral_of_le hL.le]
    exact H
  have hf (z : Phase) : (∫ u in (0:ℝ)..L,P u x z) = F z := rfl
  simp_rw [hf] at Hrow
  refine mid_second_row_real (μ := vlasovMeasure (D.F N) s) F hM
    (by dsimp [C]; positivity) (Hrow.trans (ENNReal.ofReal_le_ofReal ?_))
  simp only [one_mul]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

end RieszChaos.ProofsB
