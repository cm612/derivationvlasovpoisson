module

public import RieszChaos.ProofsB.Cut.OuterMixScoreRows
public import RieszChaos.ProofsB.Cut.OuterMixScoreSup
public import RieszChaos.ProofsB.Cut.OuterMixScoreCenter
public import RieszChaos.ProofsB.Cut.OuterMixScoreMomentCore
public import RieszChaos.ProofsB.Cut.SubMixtureHintAverage

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 690000 in
theorem cut_outer_mix_soft_cap (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα : D.α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) {a r : ℝ} (hA : 0 < a) (hAR : a ≤ r) (hra : r ≤ 2*a) (hr₁ : r ≤ 1) :
    ∃ B ≥ 0, ∀ t ∈ profileTimeInterval D.T, ∀ z w, ‖bKernel (cut_outer_soft_pair D N a r) t z w‖ ≤ B := by
  obtain ⟨C,hC,HC⟩ := cut_outer_mix_soft_point D hm hα one_pos
  have hr := hA.trans_le hAR
  let K := C*r^(-(1:ℝ))
  refine ⟨K*r^(-D.α)+K*r^(3-D.α),by dsimp [K]; positivity,fun t ht z w => ?_⟩
  have H := (HC N hN a r hA hAR hra hr₁ t ht z w).1
  refine H.trans (add_le_add ?_ le_rfl)
  exact mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)

set_option maxHeartbeats 730000 in
theorem cut_outer_mix_soft_moment (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hc : cut_outer_soft_center_at D)
    (hα : D.α ≤ 2) {η : ℝ} (hη : 0 < η) (l : ℕ) (hl : 1 ≤ l) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C ≥ 0,
      ∀ N ≥ 1, ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α → d < 1/2 →
      ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      let q := bKernel (cut_outer_soft_pair D N a r)
      let P := pairKernelAverage (N := N) (micTriKernel D.T h q D.flow.Φ s)
      let V := pairKernelAverage (N := N) (fun z w => h⁻¹ * ∫ u in (0:ℝ)..h,
        cut_outer_soft_advected D N a r s u z w)
      Integrable V (productLaw (D.F N) s N) ∧
        (∫ X, |V X| ∂productLaw (D.F N) s N) ≤ C*r^(-η)*h^(-(1/2:ℝ))*r^d ∧
      eLpNorm P (ENNReal.ofReal (2*(l:ℝ))) (productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C*r^(-η)*(Real.sqrt h*r^d+(N:ℝ)⁻¹*r^(-1+d))) := by
  obtain ⟨H₁,hH₁,hH₁',C₁,hC₁,HR⟩ := cut_outer_mix_soft_square_rows D hm hα hη
  obtain ⟨H₂,hH₂,hH₂',C₂,hC₂,HS⟩ := cut_outer_mix_soft_sup D hm hα hη
  obtain ⟨M,hM,HM⟩ := cut_outer_mix_moment_core l hl
  let C := C₁ + M*(C₁+C₂)
  refine ⟨min H₁ H₂,lt_min hH₁ hH₂,(min_le_left _ _).trans hH₁',
    C,by dsimp [C]; positivity,?_⟩
  intro N hN d hd had hd' a r h s hA hAR hra hrh hh hs q P V
  have hr := hA.trans_le hAR
  have hh₀ := hr.trans_le hrh
  have hh₁ := hh.trans (min_le_left _ _)
  have hh₂ := hh.trans (min_le_right _ _)
  have hr₁ := hrh.trans (hh₁.trans hH₁')
  let _ := D.prob N hN s (profileTimeInterval_subset hs)
  obtain ⟨B,hB,HB⟩ := cut_outer_mix_soft_cap D hm hα hN hA hAR hra hr₁
  obtain ⟨hJ,hP,hJc,hPc⟩ := cut_outer_soft_time_center D hm ha hc hN hA hAR hh₀
    (profileTimeInterval_subset hs) hB HB
  let A₁ := C₁*r^(-η)
  let A₂ := C₂*r^(-η)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  let J (z w : Phase) := ∫ u in (0:ℝ)..h, cut_outer_soft_advected D N a r s u z w
  have hj (z : Phase) : (∫⁻ w, ENNReal.ofReal ((J z w)^2) ∂vlasovMeasure (D.F N) s) ≤
      ENNReal.ofReal (A₁^2*h*r^(2*d)) := by
    simpa only [J,cut_outer_soft_advected,one_mul] using
      HR N hN d hd had a r h s hA hAR hra hrh hh₁ hs (fun _ => 1) (by simp) z
  have hV := cut_sub_hint_average (N := N) hJc.measurable hJ hh₀ hr hA₁ hj
  have hC₁' : C₁ ≤ C := le_add_of_nonneg_right (by positivity)
  have hVb : (∫ X, |V X| ∂productLaw (D.F N) s N) ≤ C*r^(-η)*h^(-(1/2:ℝ))*r^d :=
    hV.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁' (by positivity)) (by positivity)) (by positivity))
  refine ⟨hV.1,hVb,?_⟩
  let p := micTriKernel D.T h q D.flow.Φ s
  have hsym : ∀ z w, p z w = p w z := mic_tri_symmetric (β := q)
    (fun t z w => add_comm (cut_outer_soft_pair D N a r t z w) (cut_outer_soft_pair D N a r t w z)) s
  have hrow (z : Phase) : (∫⁻ w, ENNReal.ofReal ((p z w)^2) ∂vlasovMeasure (D.F N) s) ≤
      ENNReal.ofReal ((A₁*(Real.sqrt h*r^d))^2) := by
    have hW (u : ℝ) (hu : u ∈ Ioc (0:ℝ) h) : |1-u/h| ≤ 1 := by
      have h₀ := div_nonneg hu.1.le hh₀.le
      have h₁ := (div_le_one hh₀).2 hu.2
      rw [abs_le]
      constructor <;> linarith
    have H := HR N hN d hd had a r h s hA hAR hra hrh hh₁ hs (fun u => 1-u/h) hW z
    have he : (A₁*(Real.sqrt h*r^d))^2 = A₁^2*h*r^(2*d) := by
      have he' : (r^d)^2 = r^(2*d) := by rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]; ring_nf
      rw [mul_pow A₁, mul_pow (Real.sqrt h),Real.sq_sqrt hh₀.le,he']
      ring
    rw [he]
    exact H
  have hsB : ∀ z w, |p z w| ≤ A₂*r^(-1+d) := HS N hN d hd had hd' a r h s hA hAR hra hrh hh₂ hs
  refine (HM hN hPc.measurable hsym hP (by positivity : 0 ≤ A₁*(Real.sqrt h*r^d))
    (by positivity : 0 ≤ A₂*r^(-1+d)) hrow hsB).trans (ENNReal.ofReal_le_ofReal ?_)
  have hc₁ : M*A₁ ≤ C*r^(-η) := by
    dsimp [A₁,C]
    nlinarith only [mul_nonneg (mul_nonneg hM.le hC₂) (Real.rpow_nonneg hr.le (-η)),
      mul_nonneg hC₁ (Real.rpow_nonneg hr.le (-η))]
  have hc₂ : M*A₂ ≤ C*r^(-η) := by
    dsimp [A₂,C]
    nlinarith only [mul_nonneg (mul_nonneg hM.le hC₁) (Real.rpow_nonneg hr.le (-η)),
      mul_nonneg hC₁ (Real.rpow_nonneg hr.le (-η))]
  calc
    _ = (M*A₁)*(Real.sqrt h*r^d)+(M*A₂)*((N:ℝ)⁻¹*r^(-1+d)) := by ring
    _ ≤ (C*r^(-η))*(Real.sqrt h*r^d)+(C*r^(-η))*((N:ℝ)⁻¹*r^(-1+d)) :=
      add_le_add (mul_le_mul_of_nonneg_right hc₁ (by positivity))
        (mul_le_mul_of_nonneg_right hc₂ (by positivity))
    _ = _ := by ring

end RieszChaos.ProofsB
