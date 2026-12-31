module

public import RieszChaos.ProofsB.Cut.AnnulusSource
public import RieszChaos.ProofsB.MshKernel

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

theorem cut_outer_annulus_eq_rkPhys {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a r : ℝ} (ha : 0 < a) (har : a ≤ r) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (z w : Phase) :
    bKernel (cut_annulus_pair α χ a r f) t z w =
      (rkPhys α χ a f t (z,w)+rkPhys α χ a f t (w,z))-
        (rkPhys α χ r f t (z,w)+rkPhys α χ r f t (w,z)) := by
  unfold bKernel symmetrisedKernel transposedKernel cut_annulus_pair
  simp only [cut_annulus_field_eq hχ ha har hα (pr_spatialDensity_integrable hf ht),
    cut_annulus,Pi.sub_apply,← msh_regularisedLinearisedKernel_eq_rkPhys,
    regularisedLinearisedKernel,regularisedForceKernel,inner_sub_right]
  ring

lemma cut_outer_annulus_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    ContinuousOn (fun w : ℝ × Phase × Phase =>
        bKernel (cut_annulus_pair α χ a r f) w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hr : 0 < r := ha.trans_le har
  have hA := rk_rkPhys_continuousOn hα hbase hχ ha
  have hB := rk_rkPhys_continuousOn hα hbase hχ hr
  have hsw : Continuous (fun w : ℝ × (Phase × Phase) => ((w.1, (w.2.2, w.2.1)) :
      ℝ × (Phase × Phase))) := by fun_prop
  have hid : Continuous (fun w : ℝ × (Phase × Phase) => w) := continuous_id
  have hmap : MapsTo (fun w : ℝ × (Phase × Phase) => ((w.1, (w.2.2, w.2.1)) :
      ℝ × (Phase × Phase))) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    fun w hw => ⟨hw.1, mem_univ _⟩
  have hA' := hA.comp hsw.continuousOn hmap
  have hB' := hB.comp hsw.continuousOn hmap
  have hcomb := ((hA.comp hid.continuousOn (fun w hw => hw)).add hA').sub
    ((hB.comp hid.continuousOn (fun w hw => hw)).add hB')
  refine hcomb.congr fun w hw => ?_
  exact cut_outer_annulus_eq_rkPhys hbase.toC2 hα hχ ha har hw.1 w.2.1 w.2.2

/-- Separate centring of the symmetrised annulus kernel under `vlasovMeasure f t`. -/
lemma cut_outer_annulus_centred {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a r : ℝ} (ha : 0 < a) (har : a ≤ r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (bKernel (cut_annulus_pair α χ a r f) t) := by
  have := msh_vlasovMeasure_finite hbase.toC2 ht
  have hr : 0 < r := ha.trans_le har
  -- one-variable centring of the regularised linearised kernels at both radii
  have c1 := regularisedLinearisedKernel_separatelyCentred_proof hbase.toC2 hα hχ ha ht
  have c2 := regularisedLinearisedKernel_separatelyCentred_proof hbase.toC2 hα hχ hr ht
  -- integrability of every slice of a bounded continuous kernel
  have hint : ∀ (R : ℝ), 0 < R → ∀ z : Phase,
      Integrable (fun z' : Phase => rkPhys α χ R f t (z, z')) (vlasovMeasure f t) ∧
      Integrable (fun z' : Phase => rkPhys α χ R f t (z', z)) (vlasovMeasure f t) := by
    intro R hR z
    obtain ⟨C, _, hC⟩ := msh_rkPhys_bound hα hbase hχ hR
    have hcont := msh_rkPhys_continuous_slice hα hbase hχ hR ht
    have hc1 : Continuous (fun z' : Phase => rkPhys α χ R f t (z, z')) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun z' : Phase => rkPhys α χ R f t (z', z)) :=
      hcont.comp (continuous_id.prodMk continuous_const)
    exact ⟨(integrable_const C).mono' hc1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z' => hC t ht _),
      (integrable_const C).mono' hc2.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z' => hC t ht _)⟩
  refine ⟨fun z => ?_, fun y => ?_⟩
  · have i1 := (hint a ha z).1
    have i2 := (hint a ha z).2
    have j1 := (hint r hr z).1
    have j2 := (hint r hr z).2
    have e1 : ∫ z', rkPhys α χ a f t (z, z') ∂(vlasovMeasure f t) = 0 := c1.1 z
    have e2 : ∫ z', rkPhys α χ a f t (z', z) ∂(vlasovMeasure f t) = 0 := c1.2 z
    have e3 : ∫ z', rkPhys α χ r f t (z, z') ∂(vlasovMeasure f t) = 0 := c2.1 z
    have e4 : ∫ z', rkPhys α χ r f t (z', z) ∂(vlasovMeasure f t) = 0 := c2.2 z
    simp only [cut_outer_annulus_eq_rkPhys hbase.toC2 hα hχ ha har ht]
    have k1 : Integrable (fun z' => rkPhys α χ a f t (z, z') +
        rkPhys α χ a f t (z', z)) (vlasovMeasure f t) := i1.add i2
    have k2 : Integrable (fun z' => rkPhys α χ r f t (z, z') +
        rkPhys α χ r f t (z', z)) (vlasovMeasure f t) := j1.add j2
    rw [integral_sub k1 k2, integral_add i1 i2, integral_add j1 j2, e1, e2, e3, e4]
    ring
  · have i1 := (hint a ha y).1
    have i2 := (hint a ha y).2
    have j1 := (hint r hr y).1
    have j2 := (hint r hr y).2
    have e1 : ∫ z, rkPhys α χ a f t (z, y) ∂(vlasovMeasure f t) = 0 := c1.2 y
    have e2 : ∫ z, rkPhys α χ a f t (y, z) ∂(vlasovMeasure f t) = 0 := c1.1 y
    have e3 : ∫ z, rkPhys α χ r f t (z, y) ∂(vlasovMeasure f t) = 0 := c2.2 y
    have e4 : ∫ z, rkPhys α χ r f t (y, z) ∂(vlasovMeasure f t) = 0 := c2.1 y
    simp only [cut_outer_annulus_eq_rkPhys hbase.toC2 hα hχ ha har ht]
    have k1 : Integrable (fun z => rkPhys α χ a f t (z, y) +
        rkPhys α χ a f t (y, z)) (vlasovMeasure f t) := i2.add i1
    have k2 : Integrable (fun z => rkPhys α χ r f t (z, y) +
        rkPhys α χ r f t (y, z)) (vlasovMeasure f t) := j2.add j1
    rw [integral_sub k1 k2, integral_add i2 i1, integral_add j2 j1, e1, e2, e3, e4]
    ring

noncomputable def cut_outer_annulus_dg (α : ℝ) (χ : ℝ → ℝ) (a r : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (p : Phase × Phase) : (Phase × Phase) →L[ℝ] ℝ :=
  (rkDg α χ a f t p + (rkDg α χ a f t (p.2, p.1)).comp mshSwap) -
    (rkDg α χ r f t p + (rkDg α χ r f t (p.2, p.1)).comp mshSwap)

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

set_option maxHeartbeats 570000 in
/-- The derivative of the symmetrised annulus kernel in the phase pair. -/
lemma cut_outer_annulus_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a r : ℝ} (ha : 0 < a) (har : a ≤ r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (p : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2)
      (cut_outer_annulus_dg α χ a r f t p) p := by
  have hr : 0 < r := ha.trans_le har
  have hC2 : ContDiff ℝ 2 (f t) := hbase.toC2.contDiff_two t ht
  have hpos : ∀ x : Phase, 0 < f t x := fun x => hbase.positive t ht x
  have hdir : ∀ R : ℝ, 0 < R → HasFDerivAt (fun q : Phase × Phase => rkPhys α χ R f t q)
      (rkDg α χ R f t p) p := fun R hR =>
    rk_rkPhys_hasFDerivAt hα hbase hχ hR ht hC2 hpos p
  have hdirS : ∀ R : ℝ, 0 < R → HasFDerivAt (fun q : Phase × Phase => rkPhys α χ R f t (q.2, q.1))
      ((rkDg α χ R f t (p.2, p.1)).comp mshSwap) p := fun R hR =>
    by
      have h1 : HasFDerivAt (fun y : Phase × Phase => rkPhys α χ R f t y)
          (rkDg α χ R f t (p.2, p.1)) (mshSwap p) := by
        rw [mshSwap_apply]
        exact rk_rkPhys_hasFDerivAt hα hbase hχ hR ht hC2 hpos (p.2, p.1)
      exact HasFDerivAt.comp p h1 mshSwap.hasFDerivAt
  have hfun : (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) =
      fun q : Phase × Phase => (rkPhys α χ a f t q + rkPhys α χ a f t (q.2, q.1)) -
        (rkPhys α χ r f t q + rkPhys α χ r f t (q.2, q.1)) :=
    funext fun q => cut_outer_annulus_eq_rkPhys hbase.toC2 hα hχ ha har ht q.1 q.2
  have hG := ((hdir a ha).add (hdirS a ha)).sub ((hdir r hr).add (hdirS r hr))
  have hGe := hG.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hfun))
  exact hGe

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 690000 in
/-- Joint continuity of the phase derivative of the symmetrised annulus kernel. -/
lemma cut_outer_annulus_fderiv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hr : 0 < r := ha.trans_le har
  set S := profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)) with hS
  have hM : Continuous (fun P : ℝ × (Phase × Phase) => ((P.1, mshSwap P.2) :
      ℝ × (Phase × Phase))) := by
    fun_prop
  have hMaps : MapsTo (fun P : ℝ × (Phase × Phase) => ((P.1, mshSwap P.2) :
      ℝ × (Phase × Phase))) S S := fun P hP => ⟨hP.1, mem_univ _⟩
  have hC1 := rk_rkDg_clm_continuousOn hα hbase hχ ha
  have hC2 := rk_rkDg_clm_continuousOn hα hbase hχ hr
  have hC1s := hC1.comp hM.continuousOn hMaps
  have hC2s := hC2.comp hM.continuousOn hMaps
  have hcont : ContinuousOn (fun P : ℝ × (Phase × Phase) => cut_outer_annulus_dg α χ a r f P.1 P.2) S := by
    unfold cut_outer_annulus_dg
    refine ((hC1.add (hC1s.clm_comp continuousOn_const)).sub
      (hC2.add (hC2s.clm_comp continuousOn_const)))
  refine hcont.congr fun w hw => ?_
  exact (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har hw.1 w.2).fderiv

end RieszChaos.ProofsB
