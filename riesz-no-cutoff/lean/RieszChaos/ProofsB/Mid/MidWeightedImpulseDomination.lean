module

public import RieszChaos.ProofsB.Mid.MidWeightedDerivativeDomination
public import RieszChaos.ProofsB.Mid.MidWeightedDerivativeSum

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 650000

/-- Integrate the true instantaneous raw derivative domination along
the characteristic clock. Both orientations have the same weighted
dyadic majorant. -/
theorem mid_weighted_impulse_domination {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ p z : Phase,
      let F (u : ℝ) (p z : Phase) := midRawDerivNorm α χ B c ν Φ (s+u) s p z
      let S1 := midSpatialDerivativeSum α Φ s L B c p z
      let S2 := midDerivativeVelocitySum α Φ s L B c p z
      (∫ u in (0:ℝ)..L,F u p z)≤C*(S1+ν⁻¹*S2) ∧
      (∫ u in (0:ℝ)..L,F u z p)≤C*(S1+ν⁻¹*S2) := by
  obtain ⟨C,hC,H⟩ := mid_weighted_derivative_domination hα hbase hframe hχ
  refine ⟨C,hC,?_⟩
  intro s hs L hL hL1 c B ν hc hcB hν p z F S1 S2
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let J := Finset.range (shellJ B (c/2))
  let a (j : ℕ) := shellA B j
  let E (j : ℕ) (u : ℝ) := {q : Phase | ‖relPos Φ (s+u) s q p‖≤a j}
  let b1 (j : ℕ) (u : ℝ) := (E j u).indicator (fun _=>u*(a j)^(-1-α)) z
  let b2 (j : ℕ) (u : ℝ) := (E j u).indicator (fun _=>(a j)^(-α)) z
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have ha (j : ℕ) : 0<a j := shellA_pos hB j
  have hb2 (j : ℕ) : Integrable (b2 j) τ := by
    let E' := {q : ℝ×Phase | ‖relPos Φ (s+clamp01 L q.1) s q.2 p‖≤a j}
    have hE' : MeasurableSet E' := measurableSet_visit_clamped_joint hframe hs hL.le hL1 p (a j)
    have hm : Measurable (fun u : ℝ=>(u,z)) := measurable_id.prodMk measurable_const
    let G (u : ℝ) := (E'.indicator (fun _=>(a j)^(-α))) (u,z)
    have hGm : Measurable G := (measurable_const.indicator hE').comp hm
    have hGI : Integrable G τ := (integrable_const ((a j)^(-α))).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun u=>by
        by_cases hu : (u,z)∈E'
        · simp [G,hu,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (ha j).le _)]
        · simp [G,hu,Real.rpow_nonneg (ha j).le])
    refine hGI.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [G,E',b2,E,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  have hb1 (j : ℕ) : Integrable (b1 j) τ := by
    let E' := {q : ℝ×Phase | ‖relPos Φ (s+clamp01 L q.1) s q.2 p‖≤a j}
    have hE' : MeasurableSet E' := measurableSet_visit_clamped_joint hframe hs hL.le hL1 p (a j)
    have hm : Measurable (fun u : ℝ=>(u,z)) := measurable_id.prodMk measurable_const
    let G (u : ℝ) := (E'.indicator (fun q=>clamp01 L q.1*(a j)^(-1-α))) (u,z)
    have hGm : Measurable G := (((continuous_clamp01 L).measurable.comp measurable_fst).mul measurable_const |>.indicator hE').comp hm
    have hGI : Integrable G τ := (integrable_const (L*(a j)^(-1-α))).mono' hGm.aestronglyMeasurable (ae_of_all _ fun u=>by
        by_cases hu : (u,z)∈E'
        · have ht := clamp01_mem hL.le u
          simp only [G,indicator_of_mem hu,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 (Real.rpow_nonneg (ha j).le _))]
          exact mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg (ha j).le _)
        · simp [G,hu]; positivity [ha j])
    refine hGI.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [G,E',b1,E,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  let G (u : ℝ) := C*((∑ j∈J,b1 j u)+ν⁻¹*(∑ j∈J,b2 j u))
  have hGI : Integrable G τ := ((integrable_finsetSum J (fun j _=>hb1 j)).add ((integrable_finsetSum J (fun j _=>hb2 j)).const_mul _)).const_mul _
  have hgEq : (∫ u,G u ∂τ)=C*(S1+ν⁻¹*S2) := by
    unfold G
    rw [integral_const_mul,integral_add (integrable_finsetSum J (fun j _=>hb1 j)) ((integrable_finsetSum J (fun j _=>hb2 j)).const_mul _),
      integral_const_mul,integral_finsetSum _ (fun j _=>hb1 j),integral_finsetSum _ (fun j _=>hb2 j)]
    have he1 (j : ℕ) : (∫ u,b1 j u ∂τ)=midSpatialDerivativeBallImpulse α Φ s L (a j) p z := by
      rw [midSpatialDerivativeBallImpulse,intervalIntegral.integral_of_le hL.le]
    have he2 (j : ℕ) : (∫ u,b2 j u ∂τ)=midBallImpulse α Φ s L (a j) p z := by
      rw [midBallImpulse,intervalIntegral.integral_of_le hL.le]
    simp_rw [he1,he2]
    rfl
  have hpoint : ∀ u∈Ioc 0 L,F u z p≤G u ∧ F u p z≤G u := by
    intro u hu
    exact H s hs' u hu.1.le (hu.2.trans hL1) (by linarith [hs.2,hu.2]) c B ν hc hcB hν p z
  rw [intervalIntegral.integral_of_le hL.le,intervalIntegral.integral_of_le hL.le,←hgEq]
  exact ⟨integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hGI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact (hpoint u hu).2),
    integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hGI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact (hpoint u hu).1)⟩

end RieszChaos.ProofsB
