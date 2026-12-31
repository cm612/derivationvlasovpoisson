module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxoA
public import RieszChaos.ProofsB.MaxwellLayer.MxoB
public import RieszChaos.ProofsB.MaxwellLayer.MxoC
public import RieszChaos.ProofsB.MaxwellLayer.MxoD
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.VarSup.OverlapVersion
public import RieszChaos.ProofsB.VarSup.OverlapFTC
public import RieszChaos.ProofsB.VarSup.OverlapSteps

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The corrected likelihood has integrable increments and an `L¹` bound on its derivative
over `[0,t]`, which gives the overlap of the corrected flow (FTC along the flow). -/
theorem mxo_flow_t {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) (hN : 0 < N)
    {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    (hm : Measurable (Function.uncurry P)) {s t C : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hC : 0 ≤ C)
    (hb : ∀ r ∈ Icc (0 : ℝ) t,
      Integrable (varSupCorrectedDeriv T f S P r) (initialProductLaw (f 0) N) ∧
      (∫ z, |varSupCorrectedDeriv T f S P r z| ∂initialProductLaw (f 0) N) ≤ C) :
    Integrable (fun z => varSupCorrected f S P t z - varSupCorrected f S P s z)
      (initialProductLaw (f 0) N) ∧
      (∫ z, |varSupCorrected f S P t z - varSupCorrected f S P s z|
        ∂initialProductLaw (f 0) N) ≤ (t - s) * C := by
  let μ := initialProductLaw (f 0) N
  have : IsProbabilityMeasure μ := mxo_isProb_init hf N
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hfin := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hfree : ∀ᵐ z ∂μ, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro z hz
    by_contra hn
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hn)
  have hmeas (r : ℝ) (hr : r ∈ Icc 0 T) : Measurable (varSupCorrected f S P r) :=
    mxo_corrected_measurable hf hS hm ⟨hr.1, by linarith [hr.2]⟩
  obtain ⟨H, hH, hHeq⟩ := varSup_overlap_version hf.hT (EcS.ecs_measurableSet_free N)
    (varSupCorrected f S P) (varSupCorrectedDeriv T f S P) hmeas
    (fun z hz => (mxo_overlap_path hf hS hN hP hz).1)
    (fun z hz => (mxo_overlap_path hf hS hN hP hz).2)
  refine varSup_overlap_ftc (T := t) (μ := μ) hs hst le_rfl hC (varSupCorrected f S P) H hH ?_ ?_ ?_
  · filter_upwards [hfree] with z hz
    exact (mxo_overlap_path hf hS hN hP hz).1.mono (Icc_subset_Icc le_rfl ht)
  · filter_upwards [hfree] with z hz
    intro r hr
    rw [hHeq z hz r ⟨hr.1, hr.2.trans_le ht⟩]
    exact (mxo_overlap_path hf hS hN hP hz).2 r ⟨hr.1, hr.2.trans_le ht⟩
  · intro r hr
    have hrI : r ∈ Icc (0 : ℝ) t := ⟨hr.1.le, hr.2.le⟩
    have heq : varSupCorrectedDeriv T f S P r =ᵐ[μ] H r :=
      hfree.mono fun z hz => (hHeq z hz r ⟨hr.1, hr.2.trans_le ht⟩).symm
    refine ⟨(hb r hrI).1.congr heq, ?_⟩
    rw [← integral_congr_ae (heq.mono fun _ hz => congrArg abs hz)]
    exact (hb r hrI).2


/-- The overlap estimate on `[0,t]` for a polynomial profile, with the self-field term bounded
in first norm (`varSup_overlap_bound` with `BaseProfile` replaced by `PolyProfile`). -/
theorem mxo_overlap_bound {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) (hN : 0 < N)
    {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    (hm : Measurable (Function.uncurry P)) {s t C A R B : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hp : ∀ r ∈ Icc (0 : ℝ) t, IsProbabilityMeasure (productLaw f r N))
    (hv : ∀ r ∈ Icc (0 : ℝ) t, Integrable (varSupSelfField f r) (productLaw f r N) ∧
      (∫ z, |varSupSelfField f r z| ∂productLaw f r N) ≤ B)
    (hb : ∀ r ∈ Icc (0 : ℝ) t, ∀ z, |P r z| ≤ C)
    (hi : ∀ r ∈ Icc (0 : ℝ) t, Integrable (P r) (productLaw f r N) ∧
      Integrable (varSupResidualAt T f S P r) (productLaw f r N))
    (ha : ∀ r ∈ Icc (0 : ℝ) t, (∫ z, |P r z| ∂productLaw f r N) ≤ A)
    (hres : ∀ r ∈ Icc (0 : ℝ) t,
      (∫ z, |varSupResidualAt T f S P r z| ∂productLaw f r N) ≤ R) :
    tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
      2 * Real.exp C * A + (t - s) * (Real.exp C * (R + B)) := by
  have hprof (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : r ∈ profileTimeInterval T :=
    ⟨hr.1, by linarith [hr.2]⟩
  have hend (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
      Integrable (fun z => varSupCorrected f S P r z - varSupOverlapWeight f S r z)
        (initialProductLaw (f 0) N) ∧
      (∫ z, |varSupCorrected f S P r z - varSupOverlapWeight f S r z|
        ∂initialProductLaw (f 0) N) ≤ Real.exp C * A := by
    have := hp r hr
    obtain ⟨hint, herror⟩ := mxo_overlap_error hf hS (hprof r hr) (hb r hr) (hi r hr).1
    exact ⟨hint, herror.trans (mul_le_mul_of_nonneg_left (ha r hr) (Real.exp_pos _).le)⟩
  have hder (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
      Integrable (varSupCorrectedDeriv T f S P r) (initialProductLaw (f 0) N) ∧
      (∫ z, |varSupCorrectedDeriv T f S P r z| ∂initialProductLaw (f 0) N) ≤
        Real.exp C * (R + B) := by
    have := hp r hr
    have hmeas : Measurable (P r) := hm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hint, hbound⟩ := mxo_overlap_residual hf hS (hprof r hr) (hb r hr) hmeas
      (hi r hr).2 (hv r hr).1
    exact ⟨hint, hbound.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hres r hr) (hv r hr).2) (Real.exp_pos _).le)⟩
  have hflow := mxo_flow_t hf hS hN hP hm hs hst ht
    (mul_nonneg (Real.exp_pos C).le (add_nonneg hR hB)) hder
  have hsi : s ∈ profileTimeInterval T := ⟨hs, by linarith [hst, ht]⟩
  have hti : t ∈ profileTimeInterval T := ⟨hs.trans hst, by linarith [ht]⟩
  have hsI : s ∈ Icc (0 : ℝ) t := ⟨hs, hst⟩
  have htI : t ∈ Icc (0 : ℝ) t := ⟨hs.trans hst, le_rfl⟩
  have := hp s hsI
  have := hp t htI
  have htv := mxo_overlap_tv hf hS hsi hti
  have hsum := varSup_overlap_steps (varSupOverlapWeight f S s) (varSupOverlapWeight f S t)
    (varSupCorrected f S P s) (varSupCorrected f S P t) (hend s hsI) (hend t htI) hflow
  rw [mul_assoc 2]
  exact htv.trans hsum

/-- The overlap estimate for a polynomial profile: the statement `mxo_overlap`, Step 7. -/
theorem mxo_overlap : StepOverlap := by
  intro T f hf
  obtain ⟨BE, hBE0, hBE⟩ := hf.field_boundedLipschitz.bounded
  obtain ⟨C0, hC0, hCw⟩ := mxo_score_weight hf
  have hJ : 0 ≤ ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ)) :=
    integral_nonneg fun z => Real.rpow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) _
  have hV : 0 ≤ BE * (C0 * ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ))) :=
    mul_nonneg hBE0 (mul_nonneg hC0 hJ)
  refine ⟨BE * (C0 * ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ))), hV, ?_⟩
  intro N S hS hN Q hQ hQm t C A R ht0 htT hR hbd hresI hA hRes
  obtain ⟨Φ, hΦ⟩ := mxe_frame hf
  have hprobr : ∀ r ∈ profileTimeInterval T, IsProbabilityMeasure (oneParticleMeasure (f r)) :=
    fun r hr => mxe_prob hf hΦ hr
  have hp : ∀ r ∈ Icc (0 : ℝ) t, IsProbabilityMeasure (productLaw f r N) := fun r hr =>
    isProbabilityMeasure_productLaw (hprobr r ⟨hr.1, by linarith [hr.2]⟩)
  have hv : ∀ r ∈ Icc (0 : ℝ) t, Integrable (varSupSelfField f r) (productLaw f r N) ∧
      (∫ z, |varSupSelfField f r z| ∂productLaw f r N) ≤
        BE * (C0 * ∫ z : Phase, japaneseBracket z ^ (-(7 : ℝ))) := fun r hr =>
    mxo_self_L1 hf ⟨hr.1, by linarith [hr.2]⟩ (hprobr r ⟨hr.1, by linarith [hr.2]⟩) hBE0
      (fun z => hBE r ⟨hr.1, by linarith [hr.2]⟩ z) hC0
      (fun z => hCw r ⟨hr.1, by linarith [hr.2]⟩ z) N
  have hi : ∀ r ∈ Icc (0 : ℝ) t, Integrable (Q r) (productLaw f r N) ∧
      Integrable (varSupResidualAt T f S Q r) (productLaw f r N) := fun r hr => by
    have := hp r hr
    refine ⟨(integrable_const C).mono' (hQm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_), hresI r hr⟩
    simpa only [Real.norm_eq_abs] using hbd r hr z
  have key := mxo_overlap_bound hf hS hN hQ hQm (le_refl 0) ht0 htT hV hR hp hv hbd hi hA hRes
  rw [sub_zero] at key
  exact key

end RieszChaos.ProofsB.Mxw
