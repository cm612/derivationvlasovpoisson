module

public import RieszChaos.ProofsB.Cut.OuterAnnulusOuterAux
public import RieszChaos.ProofsB.Cut.OuterAnnulusGradL2
public import RieszChaos.ProofsB.Cut.OuterAnnulusLast
public import RieszChaos.ProofsB.Cut.OuterPower

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

variable {α T d : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 690000 in
theorem cut_outer_annulus_outer_bound (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hΦ : IsVlasovFrame α T f Φ)
    (hd : 0 < d) (hd2 : d < 1/2) (had : α ≤ 2-d)
    (hα₂ : α ≤ 2) : cut_outer_annulus_outer α T d χ f Φ := by
  obtain ⟨h₀,hh₀,C₀,_,hc₀⟩ := cut_outer_annulus_sup hα.one_lt hα₂ hd.le (by linarith) hd2 hχ hf hΦ
  obtain ⟨h₁,hh₁,C₁,hC₁,hc₁⟩ := cut_outer_annulus_l2 hα hα₂ hf hχ hΦ hd.le (by linarith)
  obtain ⟨h₂,hh₂,C₂,hC₂,hc₂⟩ := cut_outer_annulus_grad_l2 hf hα hα₂ hχ hΦ hd (by linarith)
  obtain ⟨B,hB,hb⟩ := varSup_outer_rad hf hα hd hd2 had hΦ
  obtain ⟨M,hM,hm⟩ := varSup_outer_schur hf hα hΦ
  let C := 2 * M * C₁ + 3 * C₂ * B
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨min (min h₀ h₁) (min h₂ 1),by positivity,C,hC,?_⟩
  intro N hN a r h b s ha har hra hrh hh' hb' hb1 hs
  have hr : 0 < r := ha.trans_le har
  have hh := hr.trans_le hrh
  simp only [le_min_iff] at hh'
  obtain ⟨⟨hu,hv⟩,hw,hz⟩ := hh'
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let _ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  obtain ⟨hi,hmeas,⟨D,hD⟩,hj,hk⟩ := cut_outer_annulus_data hf hα hχ hΦ ha har hh hs hb'
  let A := C₁ * Real.sqrt h * r ^ d
  let G := C₂ * h ^ (3/2:ℝ) * r ^ (-1 + d)
  have hA : 0 ≤ A := by unfold A; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  obtain ⟨ea,eg,ek⟩ := varSup_outer_scaling (d := d) N hC₁ hC₂ hM hB hr hh hz hb'
  have hq := cut_outer_annulus_projection hf hα hχ hΦ ha har hh hs hM (hm s hs' b hb') hi
    (hc₀ a r h s ha har hra hrh hu hs) (A := A)
    (by
      rw [ea]
      intro y
      have hW (u : ℝ) (hu : u ∈ Ioc 0 h) : |1-u/h| ≤ 1 := by
        have ha := div_nonneg hu.1.le hh.le
        have hb := (div_le_one hh).2 hu.2
        rw [abs_le]
        constructor <;> linarith
      have he : ∀ z w, cut_outer_annulus_primitive T h α χ a r f Φ s z w =
          cut_outer_annulus_primitive T h α χ a r f Φ s w z :=
        mic_tri_symmetric (fun t z w => add_comm (cut_annulus_pair α χ a r f t z w)
          (cut_annulus_pair α χ a r f t w z)) s
      simp_rw [fun x => he x y]
      exact hc₁ a r h s ha har hra hrh hv hs (fun u => 1-u/h) hW y)
  have ht := cut_outer_annulus_triple hf hα hχ hΦ ha har hh hs (A := G)
    (by
      rw [eg]
      intro x
      have hdiff := cut_outer_annulus_primitive_diff hα hf hΦ hχ ha har hh hs
      simp_rw [cut_outer_annulus_sliced_eq hs' hdiff]
      exact hc₂ a r h s ha har hra hrh hw hs x) (hb s hs' b hb' hb1)
  obtain ⟨hint,hbd⟩ := varSup_outer_abs hN (vlasovMeasure f s) _ D hmeas hD hj hk
    (mul_nonneg hM hA) (mul_nonneg hG (by positivity)) hq ht
  exact ⟨hint,hbd.trans ek⟩


theorem cut_outer_annulus_window_of_target (D : CutTrial) (hD : cut_is_score D)
    (ha : D.α ≤ maxSubcriticalAlpha)
    (hT : cut_outer_annulus_target D.α D.T (73/1000) D.χ D.g D.flow.Φ) :
    cut_outer_annulus_window D := by
  have hf := hD.1.toBaseProfile
  unfold maxSubcriticalAlpha at ha
  obtain ⟨R,hR,hR1,C,hC,H⟩ := cut_outer_annulus_shell
    (ξ := midSubXi) (γ := 17/100) (η := 1/10) (c := 1/1000) (l := 30)
    D.hα.one_lt (by linarith) (by norm_num) (by linarith) (by norm_num)
    D.hχ hf D.frame hT (by unfold midSubXi; norm_num) (by unfold midSubXi; norm_num)
    (by norm_num) (by norm_num) cut_sub_independent_split cut_outer_split
    (Λ := micLambda) (micLambda_contDiff.of_le (by simp))
    (fun x hx => by rw [micLambda_deriv]; exact micPhi_eq_one hx) micLambda_abs_le_two
    (fun x => by rw [micLambda_deriv]; exact ⟨micPhi_nonneg x,micPhi_le_one x⟩)
    (by norm_num) (by unfold midSubXi; norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨R,hR,hR1,C,hC,?_⟩
  intro N hN a r ha har hra hrR hNr
  have Q := H N hN (D.S N) (D.hS N) a r ha har hra hrR hNr
  exact ⟨(Q 0 ⟨le_rfl,D.hT.le⟩).2.1,fun s hs => (Q s hs).2.2⟩

/-- The last annulus closes for ordinary score trials. -/
theorem cut_outer_last_score (D : CutTrial) (hD : cut_is_score D)
    (ha : D.α ≤ maxSubcriticalAlpha) : cut_outer_last_at D := by
  have hf := hD.1.toBaseProfile
  have hα₂ : D.α ≤ 2 := by unfold maxSubcriticalAlpha at ha; linarith
  have hd : (73/1000:ℝ) ≤ 2-D.α := by unfold maxSubcriticalAlpha at ha; linarith
  have ho := cut_outer_annulus_outer_bound hf D.hα D.hχ D.frame
    (by norm_num : (0:ℝ) < 73/1000) (by norm_num) (by linarith) hα₂
  exact cut_outer_annulus_last D hD
    (cut_outer_annulus_window_of_target D hD ha
      (cut_outer_annulus_target_of_outer D.hα hα₂ (by norm_num) hd (by norm_num)
        D.hχ hf D.frame ho))

end RieszChaos.ProofsB
