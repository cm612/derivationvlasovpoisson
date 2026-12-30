module

public import RieszChaos.ProofsB.Mid.MidCLMChordEnvelope
public import RieszChaos.ProofsB.Mid.MidDifferenceSingleProjection

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Exact N4 shifted-difference two single projections with physical
offset N⁻¹ A, using Cauchy--Schwarz product first rows and M2 Hessian
second row. A and U may be arbitrary measurable bounded pair kernels. -/
theorem mid_shifted_difference_single_of_rows {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ] ℝ)) (A U : Phase→Phase→Pos)
    (hgd : ∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))
    (hgm : Measurable (Function.uncurry g))
    (hAm : Measurable (Function.uncurry A)) (hUm : Measurable (Function.uncurry U))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    {N : ℕ} (hN : 0<N) {C M B R : ℝ} (hC : 0≤C) (hM : 0≤M) (hB : 0≤B) (hR : 0≤R)
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤C)
    (hDr : ∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M^2)
    (hAb : ∀ i k,‖A i k‖≤B) (hUb : ∀ i k,‖U i k‖≤B)
    (hrowI : ∀ k,∫ i,‖A i k‖*‖U i k‖ ∂μ≤R)
    (hrowK : ∀ i,∫ k,‖A i k‖*‖U i k‖ ∂μ≤R) :
    let V (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤(R*M/N)^2 ∧
    (∫ q : Phase×Phase,midProjK μ V q.1 q.2^2 ∂(μ.prod μ))≤(R*M/N)^2 := by
  intro V
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  let δ (i k : Phase) := (N:ℝ)⁻¹ • A i k
  let a (i k : Phase) := (N:ℝ)⁻¹*(‖A i k‖*‖U i k‖)
  let D (i j k : Phase) := ∫ l in (0:ℝ)..1,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) (i.2+l•δ i k)‖
  have hδ : Measurable (Function.uncurry δ) := by
    change Measurable (fun q : Phase×Phase=>(N:ℝ)⁻¹ • A q.1 q.2)
    exact (measurable_const (a := ((N:ℝ)⁻¹))).smul hAm
  have ha : Measurable (Function.uncurry a) := measurable_const.mul (hAm.norm.mul hUm.norm)
  obtain ⟨hDm,hD0,hDR,hchord⟩ := mid_clm_chord_envelope g δ hgd hgm hδ hDgm hC hM hDb hDr
  have hshift : Measurable (fun q : Phase×Phase×Phase=>(q.1.1,q.1.2+δ q.1 q.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add (hδ.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hgm1 : Measurable (fun q : Phase×Phase×Phase=>g (q.1.1,q.1.2+δ q.1 q.2.2) q.2.1) :=
    hgm.comp (hshift.prodMk measurable_snd.fst)
  have hgm0 : Measurable (fun q : Phase×Phase×Phase=>g q.1 q.2.1) :=
    hgm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hU' : Measurable (fun q : Phase×Phase×Phase=>U q.1 q.2.2) :=
    hUm.comp (measurable_fst.prodMk measurable_snd.snd)
  have hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hgm1.sub hgm0).prodMk hU')
  have hδnorm (i k : Phase) : ‖δ i k‖=(N:ℝ)⁻¹*‖A i k‖ := by
    unfold δ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN')]
  have hdom (i j k : Phase) : |V i j k|≤a i k*D i j k := by
    rw [←Real.norm_eq_abs]
    change ‖(g (i.1,i.2+δ i k) j-g i j) (U i k)‖≤_
    refine ((g (i.1,i.2+δ i k) j-g i j).le_opNorm (U i k)).trans ?_
    refine (mul_le_mul_of_nonneg_right (hchord i j k) (norm_nonneg _)).trans_eq ?_
    rw [hδnorm]
    unfold a
    ring
  have ha0 (i k : Phase) : 0≤a i k := by unfold a; positivity
  have hab (i k : Phase) : a i k≤(N:ℝ)⁻¹*(B*B) := mul_le_mul_of_nonneg_left
    (mul_le_mul (hAb i k) (hUb i k) (norm_nonneg _) hB) (inv_nonneg.mpr hN'.le)
  have hI (k : Phase) : ∫ i,a i k ∂μ≤(N:ℝ)⁻¹*R := by
    unfold a
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrowI k) (inv_nonneg.mpr hN'.le)
  have hK (i : Phase) : ∫ k,a i k ∂μ≤(N:ℝ)⁻¹*R := by
    unfold a
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrowK i) (inv_nonneg.mpr hN'.le)
  obtain ⟨HI,HK⟩ := mid_difference_single_projection a D V ha hDm hVm (by positivity : 0≤(N:ℝ)⁻¹*(B*B))
    hC (by positivity : 0≤(N:ℝ)⁻¹*R) hM ha0 hab (fun i j k=>(hD0 i j k).1) (fun i j k=>(hD0 i j k).2) hdom hI hK hDR
  have he : (N:ℝ)⁻¹*R*M=R*M/N := by ring
  rw [he] at HI HK
  exact ⟨HI,HK⟩

end RieszChaos.ProofsB
