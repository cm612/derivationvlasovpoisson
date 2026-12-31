module

public import RieszChaos.ProofsB.Cut.MixJetAnnulusVariation
public import RieszChaos.ProofsB.Mid.MidCenterImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval

set_option maxHeartbeats 700000 in
private theorem cut_mix_center_convolution_lip {f : ℝ → Phase → ℝ} {s C ρ : ℝ}
    (hf : Measurable (f s)) (hpos : ∀ q, 0 < f s q) (hC : 0 ≤ C)
    (HC : ∀ z z' : Phase, ‖z'-z‖≤ρ → |f s z'-f s z|≤C*f s z*‖z'-z‖) :
    ∀ R : Phase→Pos, Measurable R→
      ∀ M : ℝ,0≤M→
      (∀ z,Integrable (fun q=>f s q*‖R (z-q)‖) volume)→
      (∀ z,∫ q,f s q*‖R (z-q)‖≤M)→
      let F := fun z : Phase=>∫ q, f s q • R (z-q)
      (∀ z,‖F z‖≤M) ∧
      (∀ z z' : Phase,‖z'-z‖≤ρ→‖F z'-F z‖≤C*M*‖z'-z‖) := by
  intro R hR M hM hInt hRow F
  have hrow (z : Phase) : Integrable (fun q=>f s q • R (z-q)) volume := by
    apply (hInt z).mono' (hf.smul (hR.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    filter_upwards [] with q
    change ‖f s q • R (z-q)‖≤f s q*‖R (z-q)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hpos q)]
  constructor
  · intro z
    refine (norm_integral_le_integral_norm _).trans ?_
    change (∫ q,‖f s q • R (z-q)‖)≤M
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (hpos _)]
    exact hRow z
  · intro z z' hzz
    let a := z'-z
    let D (q : Phase) := (f s (q+a)-f s q) • R (z-q)
    have hmass (q : Phase) : |f s (q+a)-f s q|≤C*f s q*‖a‖ := by
      have H := HC q (q+a) (by rwa [add_sub_cancel_left])
      simpa only [add_sub_cancel_left] using H
    have hbd (q : Phase) : ‖D q‖≤(C*‖a‖)*(f s q*‖R (z-q)‖) := by
      unfold D
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hmass q) (norm_nonneg _)).trans_eq (by ring)
    have hDm : Measurable D :=
      ((hf.comp (measurable_id.add measurable_const)).sub hf).smul (hR.comp (measurable_const.sub measurable_id))
    have hDi : Integrable D volume :=
      ((hInt z).const_mul (C*‖a‖)).mono' hDm.aestronglyMeasurable (ae_of_all _ hbd)
    have he : (fun q : Phase=>f s (q+a) • R (z-q)) =
      fun q=>D q+f s q • R (z-q) := by
      funext q
      unfold D
      rw [←add_smul,sub_add_cancel]
    have hshift : F z' = ∫ q, f s (q+a) • R (z-q) := by
      change (∫ q : Phase,f s q • R (z'-q))=_
      have H := integral_add_right_eq_self (μ:=(volume : Measure Phase))
        (fun q : Phase=>f s q • R (z'-q)) a
      rw [←H]
      congr 1
      funext q
      rw [show z'-(q+a)=z-q by unfold a; abel]
    rw [hshift,he,integral_add hDi (hrow z)]
    change ‖(∫ q,D q)+(∫ q,f s q • R (z-q))-(∫ q,f s q • R (z-q))‖≤_
    rw [add_sub_cancel_right]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hh := integral_mono hDi.norm ((hInt z).const_mul (C*‖a‖)) hbd
    rw [integral_const_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hRow z) (by positivity)).trans_eq (by unfold a; ring))


set_option maxHeartbeats 700000 in
private theorem cut_mix_annulus_mean_bounds {α : ℝ} {f : ℝ→Phase→ℝ} (hα : 1<α)
    {s C ρ : ℝ} (hf : Measurable (f s)) (hpos : ∀ q, 0 < f s q) (hC : 0 ≤ C)
    (HC : ∀ z z' : Phase, ‖z'-z‖≤ρ → |f s z'-f s z|≤C*f s z*‖z'-z‖)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∀ c B ν M : ℝ,0<c→c≤B→0<ν→0≤M→
      (∀ z,Integrable (fun q=>f s q*‖midAnnulusRaw α χ c B ν z q‖) volume)→
      (∀ z,∫ q,f s q*‖midAnnulusRaw α χ c B ν z q‖≤M)→
      (∀ z,‖midAnnulusMean α χ c B ν f s z‖≤M) ∧
      (∀ z z' : Phase,‖z'-z‖≤ρ→
        ‖midAnnulusMean α χ c B ν f s z'-midAnnulusMean α χ c B ν f s z‖≤C*M*‖z'-z‖) := by
  intro c B ν M hc hB hν hM hi hr
  let R := fun z : Phase=>midAnnulusRaw α χ c B ν z 0
  have hpair : Measurable (fun z : Phase=>(z,(0:Phase))) := measurable_id.prodMk measurable_const
  have hm : Measurable R := by
    have H' := (mid_annulus_raw_continuous hα hχ hc hB hν).measurable.comp hpair
    convert H' using 1 <;> rfl
  have he (z q : Phase) : R (z-q)=midAnnulusRaw α χ c B ν z q := by
    unfold R midAnnulusRaw
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero]
  have hi' (z : Phase) : Integrable (fun q=>f s q*‖R (z-q)‖) volume := by
    simp only [he]; exact hi z
  have hr' (z : Phase) : (∫ q,f s q*‖R (z-q)‖)≤M := by simp only [he]; exact hr z
  obtain ⟨HV,HL⟩ := cut_mix_center_convolution_lip hf hpos hC HC R hm M hM hi' hr'
  constructor
  · intro z
    have HH := HV z
    simpa only [he,midAnnulusMean] using HH
  · intro z z' hzz
    have HH := HL z z' hzz
    simpa only [he,midAnnulusMean] using HH


set_option maxHeartbeats 700000 in
theorem cut_mix_annulus_mean_impulse {α T : ℝ} {f g : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hfield : UniformBoundedLipschitzField α T g) (hframe : IsVlasovFrame α T g Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {C₁ ρ : ℝ} (hC₁ : 0 ≤ C₁) (hρ : 0 < ρ)
    (hf : ∀ s ∈ profileTimeInterval T, Measurable (f s))
    (hpos : ∀ s ∈ profileTimeInterval T, ∀ z, 0 < f s z)
    (HC : ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
       ‖z'-z‖ ≤ ρ → |f s z'-f s z| ≤ C₁*f s z*‖z'-z‖) :
    ∀ K : ℝ, 0 ≤ K →
    (∀ s∈profileTimeInterval T,∀ t∈Icc s (T+1),∀ z z' : Phase, ‖Φ t s z-Φ t s z'‖≤K*‖z-z'‖) →
    ∀ s∈profileTimeInterval T,∀ L : ℝ,0<L→s+L≤T+1→
      ∀ c B ν M : ℝ,0<c→c≤B→0<ν→0≤M→
      (∀ t∈Icc s (s+L),∀ z,Integrable (fun q=>f t q*‖midAnnulusRaw α χ c B ν z q‖) volume)→
      (∀ t∈Icc s (s+L),∀ z,∫ q,f t q*‖midAnnulusRaw α χ c B ν z q‖≤M)→
      ∀ w : ℝ→ℝ, (∀ u∈Icc 0 L,|w u|≤1)→
      (∀ z,IntervalIntegrable (fun u=>w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z)) volume 0 L)→
      let F := fun z : Phase=>∫ u in (0:ℝ)..L,w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z)
      (∀ z,‖F z‖≤M*L) ∧
      (∀ x v v' : Pos,‖F (x,v')-F (x,v)‖≤C₁*K*M*L*‖v'-v‖) := by
  have H₁ t ht := cut_mix_annulus_mean_bounds hα (hf t ht) (hpos t ht) hC₁ (HC t ht) hχ
  intro K hK HK s hs L hL htime c B ν M hc hB hν hM hI hR w hw hInt F
  have ht (u : ℝ) (hu : u∈Icc 0 L) : s+u∈profileTimeInterval T :=
    ⟨by linarith [hs.1,hu.1],by linarith [hu.2]⟩
  have ht' (u : ℝ) (hu : u∈Icc 0 L) : s+u∈Icc s (s+L) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  constructor
  · intro z
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=L)
      (f:=fun u=>w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z))
      (C:=M) (fun u hu=>by
        rw [norm_smul,Real.norm_eq_abs]
        have hu' : u∈Icc 0 L := by simpa [uIcc_of_le hL.le] using uIoc_subset_uIcc hu
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw u hu')).trans
          ((H₁ (s+u) (ht u hu') c B ν M hc hB hν hM (hI _ (ht' u hu')) (hR _ (ht' u hu'))).1 _))
    simpa [F,abs_of_pos hL] using H
  · intro x
    have hlip (v v' : Pos) (hv : ‖v'-v‖≤ρ/(K+1)) :
        ‖F (x,v')-F (x,v)‖≤C₁*K*M*L*‖v'-v‖ := by
      have hz : ‖((x,v'):Phase)-(x,v)‖=‖v'-v‖ := by
        simp [Prod.norm_def,max_eq_right (norm_nonneg _)]
      unfold F
      rw [←intervalIntegral.integral_sub (hInt (x,v')) (hInt (x,v))]
      have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=L)
        (f:=fun u=>w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s (x,v'))-
          w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s (x,v)))
        (C:=C₁*M*(K*‖v'-v‖)) (fun u hu=>by
          have hu' : u∈Icc 0 L := by simpa [uIcc_of_le hL.le] using uIoc_subset_uIcc hu
          have hflow := HK s hs (s+u) ⟨by linarith [hu'.1],(ht u hu').2⟩ (x,v') (x,v)
          rw [hz] at hflow
          have hunit : K*‖v'-v‖≤ρ := by
            have hh := (le_div_iff₀ (show 0<K+1 by positivity)).mp hv
            nlinarith [norm_nonneg (v'-v)]
          have hmean := (H₁ (s+u) (ht u hu') c B ν M hc hB hν hM (hI _ (ht' u hu')) (hR _ (ht' u hu'))).2
            (Φ (s+u) s (x,v)) (Φ (s+u) s (x,v')) (hflow.trans hunit)
          rw [←smul_sub,norm_smul,Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hw u hu')).trans
            (hmean.trans (mul_le_mul_of_nonneg_left hflow (by positivity))))
      rw [sub_zero,abs_of_pos hL] at H
      exact H.trans_eq (by ring)
    exact mid_local_global_lip (fun v=>F (x,v)) (show 0<ρ/(K+1) by positivity)
      (show 0≤C₁*K*M*L by positivity) hlip

end RieszChaos.ProofsB
