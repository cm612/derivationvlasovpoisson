module
public import RieszChaos.ProofsB.Mid.MidE2MarkedEval
public import RieszChaos.ProofsB.Mid.MidMarkedWeightRows
public import RieszChaos.ProofsB.Mid.MidN2RowUniform
public import RieszChaos.ProofsB.Mid.MidMutualPiecesIntegrable
public import RieszChaos.ProofsB.IndIntDeriv
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Both marked force kernels are measurable and have exactly the
two marked singular weights plus a bounded missing-mean term.
No uniform pointwise bound on the singular force is used. -/
theorem mid_E2_marked_force_facts {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ s∈profileTimeInterval T,∀ (sc : MidScales) (N : ℕ),
    0<sc.c N → sc.c N ≤ sc.B N → 2*sc.B N ≤ 1 → 0<sc.nu N → ∀ sourceJ : Bool,
    let U := midMarkedForce α χ f sc N s sourceJ
    Measurable (fun q : Phase×Phase×Phase=>U q.1 q.2.1 q.2.2) ∧
    ∀ i j k,‖U i j k‖ ≤ ‖rieszKernel α (position j-position i)‖+‖rieszKernel α (position j-position k)‖+C := by
  obtain ⟨CE,hCE,HE⟩ := inddb_field_unif hα hb hframe
  obtain ⟨CA,hCA,HA⟩ := mid_N2_raw_row_uniform (d:=0) hα.1 (by linarith) le_rfl hb hframe hχ
  refine ⟨3*CE+CA,by positivity,?_⟩
  intro s hs sc N hc hcB hB2 hν sourceJ U
  let B := sc.B N
  let c := sc.c N
  let ν := sc.nu N
  let μ := vlasovMeasure f s
  let A := midAnnulusRaw α χ c B ν
  let M (i : Phase) := ∫ y,A i y ∂μ
  have hAm := (mid_annulus_raw_continuous hα.1 hχ hc hcB hν).measurable
  have hMm : Measurable M := hAm.stronglyMeasurable.integral_prod_right'.measurable
  have hE : Measurable (fun i : Phase=>rieszField α f s (position i)) := (ind_field_continuous hb hs).measurable.comp measurable_fst
  have hmb (i : Phase) : ‖M i‖ ≤ CA := by
    have H := HA s hs s hs B c ν hc hcB hB2 hν i
    have hr (k : Phase) : rawKernel α χ B c ν Φ s s i k=A i k := by
      rw [mid_N2_raw_eq,hframe.characteristics.identity s hs,hframe.characteristics.identity s hs]
    simp_rw [hr] at H
    simp only [add_zero,Real.rpow_one] at H
    exact (norm_integral_le_integral_norm _).trans (H.trans (mul_le_of_le_one_right hCA (by unfold B; linarith)))
  have hm1 : Measurable (fun q : Phase×Phase×Phase=>rieszKernel α (position q.2.1-position q.1)) := (indd_kernel_meas α).comp (measurable_snd.fst.fst.sub measurable_fst.fst)
  have hm2 : Measurable (fun q : Phase×Phase×Phase=>rieszKernel α (position q.2.1-position q.2.2)) := (indd_kernel_meas α).comp (measurable_snd.fst.fst.sub measurable_snd.snd.fst)
  have hm3 : Measurable (fun q : Phase×Phase×Phase=>rieszKernel α (position q.1-position q.2.1)) := (indd_kernel_meas α).comp (measurable_fst.fst.sub measurable_snd.fst.fst)
  have hEs (i : Phase) : ‖3•rieszField α f s (position i)‖ ≤ 3*CE := by
    rw [three_nsmul]
    exact (norm_add_le _ _).trans (by linarith [norm_add_le (rieszField α f s (position i)) (rieszField α f s (position i)),HE s hs (position i)])
  cases sourceJ
  · refine ⟨?_,?_⟩
    · exact ((hm3.sub ((measurable_const (a:=(3:ℕ))).smul (hE.comp measurable_fst))).add (hMm.comp measurable_fst))
    · intro i j k
      change ‖rieszKernel α (position i-position j)-3•rieszField α f s (position i)+M i‖ ≤ _
      have hr : ‖rieszKernel α (position i-position j)‖=‖rieszKernel α (position j-position i)‖ := by
        rw [show position i-position j=-(position j-position i) by abel,rieszKernel_neg,norm_neg]
      have H : ‖rieszKernel α (position i-position j)-3•rieszField α f s (position i)+M i‖≤
        ‖rieszKernel α (position i-position j)‖+3*CE+CA :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (hEs i))) (hmb i))
      rw [hr] at H
      linarith [norm_nonneg (rieszKernel α (position j-position k))]
  · refine ⟨?_,?_⟩
    · exact ((hm1.add hm2).sub ((measurable_const (a:=(3:ℕ))).smul (hE.comp measurable_snd.fst)))
    · intro i j k
      change ‖rieszKernel α (position j-position i)+rieszKernel α (position j-position k)-3•rieszField α f s (position j)‖ ≤ _
      have H : ‖rieszKernel α (position j-position i)+rieszKernel α (position j-position k)-3•rieszField α f s (position j)‖≤
          ‖rieszKernel α (position j-position i)‖+‖rieszKernel α (position j-position k)‖+3*CE :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (hEs j))
      linarith
end RieszChaos.ProofsB
