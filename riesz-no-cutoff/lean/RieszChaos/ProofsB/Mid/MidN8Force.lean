module

public import RieszChaos.ProofsB.Mid.MidN7Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- N8 conditional force discrepancy after freezing the three marks.
The inner force may be singular and merely integrable; use its first
moment, and use variance only for the bounded centered outer force.
The exact subset card bound yields the N^-1/2 variance factor. -/
theorem mid_N8_force_split {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (S : Finset (Fin N)) (Kin Kout : X→Pos)
    (hKi : Integrable Kin μ) (hKo : Measurable Kout)
    {A B R : ℝ} (hA : 0≤A) (hB : 0≤B) (hR : 0≤R)
    (hKin : ∫ x,‖Kin x‖ ∂μ≤A)
    (hKb : ∀ x,‖Kout x‖≤B)
    (hKr : ∫ x,‖Kout x-(∫ z,Kout z ∂μ)‖^2 ∂μ≤R^2) :
    ∫ Z : Fin N→X,‖(N:ℝ)⁻¹•(∑ k∈S,(Kin (Z k)-(∫ x,Kin x ∂μ))+
      ∑ k∈S,(Kout (Z k)-(∫ x,Kout x ∂μ)))‖ ∂(Measure.pi fun _ : Fin N=>μ)≤
      2*A+R/Real.sqrt (N:ℝ) := by
  let ρ := Measure.pi fun _ : Fin N=>μ
  let I (x : X) := Kin x-(∫ z,Kin z ∂μ)
  let O (x : X) := Kout x-(∫ z,Kout z ∂μ)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hII : Integrable I μ := hKi.sub (integrable_const _)
  have hOI : Integrable Kout μ := (integrable_const B).mono' hKo.aestronglyMeasurable (ae_of_all _ hKb)
  have hOmeas : Measurable O := hKo.sub measurable_const
  have hOb (x : X) : ‖O x‖≤2*B := by
    have H := norm_integral_le_integral_norm Kout (μ:=μ)
    have H' := integral_mono hOI.norm (integrable_const B) hKb
    simp only [integral_const,probReal_univ,one_smul] at H'
    exact (norm_sub_le _ _).trans (by linarith [hKb x,H.trans H'])
  have hOc : ∫ x,O x ∂μ=0 := by
    unfold O
    rw [integral_sub hOI (integrable_const _)]
    simp
  have hIbound : ∫ x,‖I x‖ ∂μ≤2*A := by
    have H := norm_integral_le_integral_norm Kin (μ:=μ)
    refine (integral_mono hII.norm (hKi.norm.add (integrable_const _)) (fun x=>norm_sub_le _ _)).trans ?_
    rw [integral_add' hKi.norm (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    linarith [hKin,H.trans hKin]
  have hIcomp (k : Fin N) : Integrable (fun Z : Fin N→X=>I (Z k)) ρ :=
    (measurePreserving_eval (fun _ : Fin N=>μ) k).integrable_comp_of_integrable hII
  have hOcomp (k : Fin N) : Integrable (fun Z : Fin N→X=>O (Z k)) ρ :=
    (measurePreserving_eval (fun _ : Fin N=>μ) k).integrable_comp_of_integrable (hOI.sub (integrable_const _))
  have hSumI : Integrable (fun Z : Fin N→X=>∑ k∈S,I (Z k)) ρ :=
    integrable_finsetSum _ (fun k _=>hIcomp k)
  have hSumO : Integrable (fun Z : Fin N→X=>∑ k∈S,O (Z k)) ρ :=
    integrable_finsetSum _ (fun k _=>hOcomp k)
  have hIest : (∫ Z : Fin N→X,‖∑ k∈S,I (Z k)‖ ∂ρ)≤(S.card:ℝ)*(2*A) := by
    have H := integral_mono hSumI.norm (integrable_finsetSum S (fun k _=>(hIcomp k).norm)) (fun Z=>norm_sum_le _ _)
    rw [integral_finsetSum S (fun k _=>(hIcomp k).norm)] at H
    refine H.trans ?_
    have heq (k : Fin N) : (∫ Z : Fin N→X,‖I (Z k)‖ ∂ρ)=∫ x,‖I x‖ ∂μ := by
      have hp := measurePreserving_eval (fun _ : Fin N=>μ) k
      rw [←hp.map_eq, integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hII.norm.aestronglyMeasurable)]
    simp_rw [heq,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hIbound (by positivity)
  have hOest := mid_vector_subset_l1 (μ:=μ) S O hOmeas (by positivity : 0≤2*B) hR hOb hOc hKr
  change (∫ Z : Fin N→X,‖(N:ℝ)⁻¹•((∑ k∈S,I (Z k))+(∑ k∈S,O (Z k)))‖ ∂ρ)≤_
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),integral_const_mul]
  have H := integral_mono (hSumI.add hSumO).norm (hSumI.norm.add hSumO.norm)
      (fun Z=>norm_add_le _ _)
  rw [integral_add' hSumI.norm hSumO.norm] at H
  change (∫ Z : Fin N→X,‖(∑ k∈S,I (Z k))+(∑ k∈S,O (Z k))‖ ∂ρ)≤_ at H
  refine (mul_le_mul_of_nonneg_left (H.trans (add_le_add hIest hOest)) (inv_nonneg.mpr hn.le)).trans ?_
  have hcard : (S.card:ℝ)≤(N:ℝ) := by exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin N))
  have hs : Real.sqrt (S.card:ℝ)≤Real.sqrt (N:ℝ) := Real.sqrt_le_sqrt hcard
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity))
    (mul_le_mul_of_nonneg_right hs hR)) (inv_nonneg.mpr hn.le)).trans_eq ?_
  have hsq := Real.sq_sqrt hn.le
  field_simp
  nlinarith

end RieszChaos.ProofsB
