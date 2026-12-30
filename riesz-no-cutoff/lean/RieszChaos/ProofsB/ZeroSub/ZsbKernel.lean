module

public import RieszChaos.ProofsB.ZeroSub.ZsbTraceProfile

/-! # Passage from a reference family to both array limit statements -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
  {D : LinearisedData α T f} {χ : ℝ → ℝ} {R : ℝ}

noncomputable def zsb_clt_data (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (hg : ZlgEnvelope f g)
    (hχ : SmoothCutoff χ) {P : ZsbArray D (zsbF hα hf g) χ}
    (hP : ZsbRegular P) (A : ZsbReference D χ) : ZscReferenceLimit P where
  Q := A.Q
  measurable R hR t ht := (A.hs R hR 0 (FlatM4.pr_zero_mem_interval hf) t (mem_profileTimeInterval_of_mem_processTimeInterval ht)).1
  squareIntegrable R hR t ht :=
    (A.hs R hR 0 (FlatM4.pr_zero_mem_interval hf) t (mem_profileTimeInterval_of_mem_processTimeInterval ht)).2
  lift R hR t ht ε hε := by
    have hh := zsk_fixedR_backward_converges hα hf (zsb_family hα hf hg)
      (zsb_kernels hα ha hf hg D) hχ hR hP (zsb_tr_bound hα hf hg D hχ P hR)
      (A.Q R hR) (A.bound R hR).1 (A.hs R hR)
    filter_upwards [hh ε hε] with n hn hN
    exact hn hN 0 (FlatM4.pr_zero_mem_interval hf) t (mem_profileTimeInterval_of_mem_processTimeInterval ht)
  cutoff t ht ε hε := by
    filter_upwards [zsb_cutoff_trace hα ha hf D hχ A.Q A.nonneg A.bound ε hε] with R h hR
    obtain ⟨hh,hb⟩ := h hR t ht
    exact ⟨hh,(le_add_of_nonneg_right (abs_nonneg _)).trans hb⟩

theorem zsb_inverse_rows (hα : IsRieszExponent α)
    (hf : FlatProfile α T f) (hg : ZlgEnvelope f g)
    (hχ : SmoothCutoff χ) (P : ZsbArray D (zsbF hα hf g) χ) (hR : 0 < R) :
    ∃ M : ℝ, ∀ n hn (t : profileTimeInterval T), ‖(P R hR n hn).UR 0 t‖ ≤ M := by
  obtain ⟨C,hC,hc⟩ := zsb_tr_bound hα hf hg D hχ P hR
  obtain ⟨M,_,hm⟩ := zsb_ur_bound hf.hT hC
  exact ⟨M,fun n hn t => hm (P R hR n hn) (hc n hn).1 (hc n hn).2
    0 (FlatM4.pr_zero_mem_interval hf) t t.property⟩

theorem zsb_reference_profile_norm (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (hχ : SmoothCutoff χ) (A : ZsbReference D χ) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : profileTimeInterval T,
      kernelHSNorm (vlasovMeasure f 0) ((A.Q R hR).P 0 t) ≤ B := by
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨β,hab,hb⟩ := exists_between ha
  obtain ⟨C,hC,hc⟩ := zsb_cutoff_hs hα hab hb hf D hχ A.nonneg
  obtain ⟨K,hK,hk⟩ := zsb_defect_ordered hf D (zsb_primitive hα ha hf D)
  refine ⟨C * (2*R)^(β-α) + K * Real.sqrt (T+1), by positivity, fun t => ?_⟩
  have h0 := FlatM4.pr_zero_mem_interval hf
  have ht : t.val ∈ profileTimeInterval T := t.property
  obtain ⟨hp,hp'⟩ := hc R hR (A.Q R hR) (A.bound R hR).1 (A.bound R hR).2 t ht
  have he : A_t D.Ufam 0 = 0 := by
    simp [A_t, U_t, D.propagator.identity 0 h0]
    exact sub_eq_zero.mpr rfl
  have hdiff := hk 0 h0 t ht ht.1
  rw [he, sub_zero, sub_zero] at hdiff
  obtain ⟨hd,hd'⟩ := hdiff
  rw [← zsc_trace_regular_hsNorm (A.Q R hR) h0 ht (A.hs R hR 0 h0 t ht).2]
  exact (zsb_hs_of_diff hd _ hp).trans (add_le_add hp' (hd'.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hK)))

theorem zsb_kernel_of_reference (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (hg : ZlgEnvelope f g) (D : LinearisedData α T f)
    (hA : ∀ χ : ℝ → ℝ, SmoothCutoff χ → Nonempty (ZsbReference D χ)) :
    ZsbKernelLimit D (zsbF hα hf g) := by
  have H := zsb_family hα hf hg
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hk := zsb_kernels hα ha hf hg D
  refine ⟨hk, ?_⟩
  intro χ hχ P hP
  obtain ⟨A⟩ := hA χ hχ
  refine ⟨A.Q, ?_, ?_, zsb_cutoff_trace hα ha hf D hχ A.Q A.nonneg A.bound⟩
  · intro R hR ε hε
    obtain ⟨M,hm⟩ := zsb_inverse_rows hα hf hg hχ P hR
    obtain ⟨N,_,hn⟩ := zsb_ur_bound hf.hT A.nonneg
    obtain ⟨B,_,hb⟩ := zsb_reference_profile_norm hα ha hf hχ A hR
    obtain ⟨C,_,hc⟩ := zsb_profile_row_bounds H hP hR
    have hp := zsk_fixedR_backward_converges hα hf H hk hχ hR hP
      (zsb_tr_bound hα hf hg D hχ P hR) (A.Q R hR) (A.bound R hR).1 (A.hs R hR)
    have htrace := zsb_trace_profile hf H hP A hR (M := max M N) (B := max B C)
      (fun t => le_max_of_le_right (hn (A.Q R hR) (A.bound R hR).1 (A.bound R hR).2
        0 h0 t t.property))
      (fun n hN t => le_max_of_le_left (hm n hN t))
      (fun t => le_max_of_le_left (hb t))
      (fun n hN t => le_max_of_le_right (hc n hN t))
      (fun r hr => (hp r hr).mono fun n h hN => h hN 0 h0)
    filter_upwards [zsb_symm_converges hα ha hf hg D hχ hR ε hε, hp ε hε, htrace ε hε]
      with n hsym hdiff ht hN s hs t ht'
    exact ⟨hsym hN t ht', hdiff hN s hs t ht', ht hN t ht'⟩
  · intro R hR
    obtain ⟨M,hm⟩ := zsb_inverse_rows hα hf hg hχ P hR
    obtain ⟨B,L,hB,hL,hb,hl⟩ := zsc_trace_row_bounds H hP hR
    obtain ⟨C,hC,hc⟩ := zsc_trace_fixedR_modulus H hP hR hB hL (M := M)
      (fun n hn t => hm n hn ⟨t,mem_profileTimeInterval_of_mem_processTimeInterval t.property⟩)
      hb hl
    exact ⟨C,hC,fun n hn t ht s hs => hc n hn ⟨t,ht⟩ ⟨s,hs⟩⟩

#print axioms zsb_clt_data
#print axioms zsb_inverse_rows
#print axioms zsb_reference_profile_norm
#print axioms zsb_kernel_of_reference

end RieszChaos.ProofsB

