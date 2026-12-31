module
public import RieszChaos.ProofsB.Cut.MixShiftMeas
public import RieszChaos.ProofsB.Cut.MixJetMeanRows
public import RieszChaos.ProofsB.Cut.MixJetImpulseRows
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows
public import RieszChaos.ProofsB.Cut.DefectMeas
public import RieszChaos.ProofsB.Mid.MidUniformE2Marked
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal Topology

theorem cut_mix_shift_field (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
      Measurable (rieszField D.α (D.F N) s) ∧ ∀ x, ‖rieszField D.α (D.F N) s x‖ ≤ C := by
  obtain ⟨C,_,hC,_,H⟩ := cut_swc_mix_field_shift D hm
  obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
  refine ⟨C,hC,fun N hn s hs => ?_⟩
  have ht := profileTimeInterval_subset hs
  let _ := D.prob N hn s ht
  have hpos (z : Phase) := (HA N s ht z).1
  have hi := cut_slice_riesz_row D.hα (D.meas N hn s ht) hpos hA (fun z => (HA N s ht z).2)
  have he : rieszField D.α (D.F N) s = fun x => ∫ y : Phase, rieszKernel D.α (x-position y)
      ∂vlasovMeasure (D.F N) s :=
    funext fun x => (cut_slice_kernel_fubini (D.meas N hn s ht) hpos _ (hi x)).symm
  rw [he]
  exact ⟨inddb_conv_meas (indd_kernel_meas D.α),fun x => (H N hn s hs x).1⟩

set_option maxHeartbeats 720000 in
theorem cut_mix_shift_marked_force (Lw : CutTrial)
    (hm : CutMixture Lw.α Lw.T Lw.g Lw.flow.Φ Lw.F) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 Lw.T, ∀ sc : MidScales,
    0<sc.c N → sc.c N ≤ sc.B N → 2*sc.B N ≤ 1 → 0<sc.nu N → ∀ sourceJ : Bool,
    let U := midMarkedForce Lw.α Lw.χ (Lw.F N) sc N s sourceJ
    Measurable (fun q : Phase×Phase×Phase=>U q.1 q.2.1 q.2.2) ∧
    ∀ i j k,‖U i j k‖ ≤ ‖rieszKernel Lw.α (position j-position i)‖+‖rieszKernel Lw.α (position j-position k)‖+C := by
  obtain ⟨CE,hCE,HE⟩ := cut_mix_shift_field Lw hm
  obtain ⟨CA,hCA,HA⟩ := cut_mix_mean_rows Lw hm
  refine ⟨3*CE+CA,by positivity,?_⟩
  intro N hn s hs sc hc hcB hB2 hν sourceJ U
  have ht := profileTimeInterval_subset hs
  let _ := Lw.prob N hn s ht
  have hα := Lw.hα
  have hχ := Lw.hχ
  let B := sc.B N
  let c := sc.c N
  let ν := sc.nu N
  let μ := vlasovMeasure (Lw.F N) s
  let A := midAnnulusRaw Lw.α Lw.χ c B ν
  let M (i : Phase) := ∫ y,A i y ∂μ
  have hAm := (mid_annulus_raw_continuous hα.1 hχ hc hcB hν).measurable
  have hMm : Measurable M := hAm.stronglyMeasurable.integral_prod_right'.measurable
  have hE : Measurable (fun i : Phase=>rieszField Lw.α (Lw.F N) s (position i)) :=
    (HE N hn s hs).1.comp measurable_fst
  have hmb (i : Phase) : ‖M i‖ ≤ CA := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have H := (HA N hn s ht c B ν hc hcB hν i).2
    obtain ⟨_,_,_,hpos,_⟩ := cut_mix_slice_ratios Lw hm N hn s ht
    unfold μ vlasovMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (Lw.meas N hn s ht).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hpos _).le,smul_eq_mul]
    exact H
  have hm1 : Measurable (fun q : Phase×Phase×Phase=>rieszKernel Lw.α (position q.2.1-position q.1)) := (indd_kernel_meas Lw.α).comp (measurable_snd.fst.fst.sub measurable_fst.fst)
  have hm2 : Measurable (fun q : Phase×Phase×Phase=>rieszKernel Lw.α (position q.2.1-position q.2.2)) := (indd_kernel_meas Lw.α).comp (measurable_snd.fst.fst.sub measurable_snd.snd.fst)
  have hm3 : Measurable (fun q : Phase×Phase×Phase=>rieszKernel Lw.α (position q.1-position q.2.1)) := (indd_kernel_meas Lw.α).comp (measurable_fst.fst.sub measurable_snd.fst.fst)
  have hEs (i : Phase) : ‖3•rieszField Lw.α (Lw.F N) s (position i)‖ ≤ 3*CE := by
    rw [three_nsmul]
    exact (norm_add_le _ _).trans (by linarith [norm_add_le (rieszField Lw.α (Lw.F N) s (position i)) (rieszField Lw.α (Lw.F N) s (position i)),(HE N hn s hs).2 (position i)])
  cases sourceJ
  · refine ⟨?_,?_⟩
    · exact ((hm3.sub ((measurable_const (a:=(3:ℕ))).smul (hE.comp measurable_fst))).add (hMm.comp measurable_fst))
    · intro i j k
      change ‖rieszKernel Lw.α (position i-position j)-3•rieszField Lw.α (Lw.F N) s (position i)+M i‖ ≤ _
      have hr : ‖rieszKernel Lw.α (position i-position j)‖=‖rieszKernel Lw.α (position j-position i)‖ := by
        rw [show position i-position j=-(position j-position i) by abel,rieszKernel_neg,norm_neg]
      have H : ‖rieszKernel Lw.α (position i-position j)-3•rieszField Lw.α (Lw.F N) s (position i)+M i‖≤
        ‖rieszKernel Lw.α (position i-position j)‖+3*CE+CA :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (hEs i))) (hmb i))
      rw [hr] at H
      linarith [norm_nonneg (rieszKernel Lw.α (position j-position k))]
  · refine ⟨?_,?_⟩
    · exact ((hm1.add hm2).sub ((measurable_const (a:=(3:ℕ))).smul (hE.comp measurable_snd.fst)))
    · intro i j k
      change ‖rieszKernel Lw.α (position j-position i)+rieszKernel Lw.α (position j-position k)-3•rieszField Lw.α (Lw.F N) s (position j)‖ ≤ _
      have H : ‖rieszKernel Lw.α (position j-position i)+rieszKernel Lw.α (position j-position k)-3•rieszField Lw.α (Lw.F N) s (position j)‖≤
          ‖rieszKernel Lw.α (position j-position i)‖+‖rieszKernel Lw.α (position j-position k)‖+3*CE :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (hEs j))
      linarith
end RieszChaos.ProofsB
