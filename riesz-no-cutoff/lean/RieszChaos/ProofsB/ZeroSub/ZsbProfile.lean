module

public import RieszChaos.ProofsB.ZeroSub.ZsbClamp
public import RieszChaos.ProofsB.ZeroSub.ZsbDefect
public import RieszChaos.ProofsB.ZeroSub.ZstFlatDifference

/-! # Covariance and spectral results for the limiting flat profile -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs RieszChaos.FlatM4

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}

theorem zsb_primitive (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (D : LinearisedData α T f) : ZsbPrimitive D := by
  have hv : ZsbVisits α T f D.Φ := zst_loss_shells hα hf D.frame ⟨hα.one_lt,ha⟩
  obtain ⟨C,hC,hc⟩ := zsb_primitive_bound hf hv
  obtain ⟨B,hB,hb⟩ := zst_flat_dom hα hf D
  let K := fun t => pulledBackKernel α f D.Φ (kpProj 0 (T+1) t)
  have he : ∀ s ∈ profileTimeInterval T, K s = pulledBackKernel α f D.Φ s :=
    fun s hs => by unfold K; rw [kpProj_of_mem hs]
  refine ⟨C * B, by positivity, hc D.Tfam K D.T_continuous (zsb_clamp_measurable hα hf D)
    ?_ B hB ?_⟩
  · intro s hs
    rw [he s hs]
    exact D.propagator.represents s hs
  · intro s hs
    rw [he s hs]
    exact hb s hs

theorem zsb_flat_hs (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (D : LinearisedData α T f) :
    ∀ t ∈ profileTimeInterval T, IsHilbertSchmidt (A_t D.Ufam t) ∧
      Nonempty (HasSpectralResolution (A_t D.Ufam t)) := by
  have h0 := pr_zero_mem_interval hf
  have he : A_t D.Ufam 0 = 0 := by
    simp [A_t, U_t, D.propagator.identity 0 h0]
    exact sub_eq_zero.mpr rfl
  obtain ⟨_,_,h⟩ := zsb_defect_ordered hf D (zsb_primitive hα ha hf D)
  intro t ht
  obtain ⟨hh,_⟩ := h 0 h0 t ht ht.1
  rw [he,sub_zero] at hh
  exact ⟨hh,zsb_spectral hf D ht hh⟩

theorem zsb_flat_covariance (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (D : LinearisedData α T f) :
    ZscCovarianceModulus D := by
  obtain ⟨C,hC,hc⟩ := zsb_defect hf D (zsb_primitive hα ha hf D)
  refine zsb_covariance hf D ⟨C,hC,fun s t hs ht => ?_⟩
  simpa only [Real.sqrt_eq_rpow] using hc s hs t ht

theorem zsb_kernels (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (hg : ZlgEnvelope f g) (D : LinearisedData α T f) :
    ZsbKernels D (zsbF hα hf g) :=
  zsb_generator_kernels hα hf hg D (zsb_flat_hs hα ha hf D)

#print axioms zsb_primitive
#print axioms zsb_flat_hs
#print axioms zsb_flat_covariance
#print axioms zsb_kernels

end RieszChaos.ProofsB
