module

public import RieszChaos.ProofsB.Mid.MidCenterLip

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

/-- Physical mean of the actual annular force, centered in the second
mark at each time. -/
noncomputable def midAnnulusMean (α : ℝ) (χ : ℝ→ℝ) (c B ν : ℝ) (f : ℝ→Phase→ℝ)
    (s : ℝ) (z : Phase) : Pos :=
  ∫ q, f s q • midAnnulusRaw α χ c B ν z q

/-- Mean row estimate and phase Lipschitz estimate with the same row
scale. The two integral assumptions are precisely the first absolute
row of the actual raw annulus (N2). -/
theorem mid_annulus_mean_bounds {α T : ℝ} {f : ℝ→Phase→ℝ} (hα : 1<α)
    (h : StrongProfile α T f) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ c B ν M : ℝ,0<c→c≤B→0<ν→0≤M→
      (∀ z,Integrable (fun q=>f s q*‖midAnnulusRaw α χ c B ν z q‖) volume)→
      (∀ z,∫ q,f s q*‖midAnnulusRaw α χ c B ν z q‖≤M)→
      (∀ z,‖midAnnulusMean α χ c B ν f s z‖≤M) ∧
      (∀ z z' : Phase,‖z'-z‖≤1→
        ‖midAnnulusMean α χ c B ν f s z'-midAnnulusMean α χ c B ν f s z‖≤C*M*‖z'-z‖) := by
  obtain ⟨C,hC,H⟩ := mid_center_convolution_lip h
  refine ⟨C,hC,?_⟩
  intro s hs c B ν M hc hB hν hM hi hr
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
  obtain ⟨HV,HL⟩ := H s hs R hm M hM hi' hr'
  constructor
  · intro z
    have HH := HV z
    simpa only [he,midAnnulusMean] using HH
  · intro z z' hzz
    have HH := HL z z' hzz
    simpa only [he,midAnnulusMean] using HH

/-- Along the independent trajectory, the mean impulse has magnitude
ML and velocity Lipschitz constant C ML, by co-moving phase variation
and the N2 instantaneous first-row estimate. -/
theorem mid_annulus_mean_impulse {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (h : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0<L→s+L≤T+1→
      ∀ c B ν M : ℝ,0<c→c≤B→0<ν→0≤M→
      (∀ t∈Icc s (s+L),∀ z,Integrable (fun q=>f t q*‖midAnnulusRaw α χ c B ν z q‖) volume)→
      (∀ t∈Icc s (s+L),∀ z,∫ q,f t q*‖midAnnulusRaw α χ c B ν z q‖≤M)→
      ∀ w : ℝ→ℝ, (∀ u∈Icc 0 L,|w u|≤1)→
      (∀ z,IntervalIntegrable (fun u=>w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z)) volume 0 L)→
      let F := fun z : Phase=>∫ u in (0:ℝ)..L,w u • midAnnulusMean α χ c B ν f (s+u) (Φ (s+u) s z)
      (∀ z,‖F z‖≤M*L) ∧
      (∀ x v v' : Pos,‖F (x,v')-F (x,v)‖≤C*M*L*‖v'-v‖) := by
  obtain ⟨C₁,hC₁,H₁⟩ := mid_annulus_mean_bounds hα h hχ
  obtain ⟨K,hK,HK⟩ := mid_flow_lip h.toBaseProfile hframe
  refine ⟨C₁*K,by positivity,?_⟩
  intro s hs L hL htime c B ν M hc hB hν hM hI hR w hw hInt F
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
    have hlip (v v' : Pos) (hv : ‖v'-v‖≤1/(K+1)) :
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
          have hunit : K*‖v'-v‖≤1 := by
            have hh := (le_div_iff₀ (show 0<K+1 by positivity)).mp hv
            nlinarith [norm_nonneg (v'-v)]
          have hmean := (H₁ (s+u) (ht u hu') c B ν M hc hB hν hM (hI _ (ht' u hu')) (hR _ (ht' u hu'))).2
            (Φ (s+u) s (x,v)) (Φ (s+u) s (x,v')) (hflow.trans hunit)
          rw [←smul_sub,norm_smul,Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hw u hu')).trans
            (hmean.trans (mul_le_mul_of_nonneg_left hflow (by positivity))))
      rw [sub_zero,abs_of_pos hL] at H
      exact H.trans_eq (by ring)
    exact mid_local_global_lip (fun v=>F (x,v)) (show 0<1/(K+1) by positivity)
      (show 0≤C₁*K*M*L by positivity) hlip

end RieszChaos.ProofsB
