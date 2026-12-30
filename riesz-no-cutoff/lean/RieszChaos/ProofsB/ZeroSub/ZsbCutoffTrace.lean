module

public import RieszChaos.ProofsB.ZeroSub.ZsbCutoffHS

/-! # The scalar correction and Hilbert–Schmidt convergence as R decreases -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs RieszChaos.I1
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsb_hs_of_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A B : E →L[ℝ] E} (ha : IsHilbertSchmidt A) (hb : IsHilbertSchmidt B)
    (hd : IsHilbertSchmidt (B - A)) :
    hsNorm B hb ≤ hsNorm (B - A) hd + hsNorm A ha := by
  have h := hl_isHilbertSchmidt_add hd ha
  exact (hsNorm_congr_op (sub_add_cancel B A) h hb).symm.trans_le (hsNorm_add_le hd ha h)

theorem zsb_cutoff_trace (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (Q : ∀ R : ℝ, 0 < R → ZsbBackwardData D f χ R) {M : ℝ} (hM : 0 ≤ M)
    (hQ : ∀ R hR, ContinuousOn (Q R hR).TR (profileTimeInterval T) ∧
      ∀ t ∈ profileTimeInterval T, ‖(Q R hR).TR t‖ ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ hR : 0 < R,
      ∀ t ∈ processTimeInterval T,
      ∃ h : IsHilbertSchmidt (A_t_R (Q R hR).UR t - A_t D.Ufam t),
        hsNorm _ h + |m (A_t_R (Q R hR).UR t) - m (A_t D.Ufam t)| ≤ ε := by
  classical
  obtain ⟨β,hab,hb⟩ := exists_between ha
  obtain ⟨C,hC,hc⟩ := zsb_cutoff_hs hα hab hb hf D hχ hM
  obtain ⟨K,hK,hk⟩ := zsb_hs_uniform hf D (zsb_flat_covariance hα ha hf D).1
  obtain ⟨N,hN,hn⟩ := zsb_ur_bound hf.hT hM
  obtain ⟨c,hc0,hgap⟩ := zsb_spectral_gap_uniform hf.hT D
  let d := min c ((1/max N 1)^2)
  have hd : 0 < d := lt_min hc0 (zsc_trace_gap_pos_le_one N).1
  let L := 1 / (2*d) * (K + (1+K))
  have hL : 0 ≤ L := by unfold L; positivity
  have htend : Tendsto (fun R : ℝ => C * (2*R)^(β-α)) (𝓝[>] 0) (𝓝 0) := by
    have hr : 0 < β-α := sub_pos.mpr hab
    have ht : Continuous (fun R : ℝ => C * (2*R)^(β-α)) := by fun_prop (disch := positivity)
    simpa [Real.zero_rpow hr.ne'] using (ht.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds (show 0 < min 1 (ε/(1+L)) by positivity))]
    with R hR'
  intro hR t ht
  have ht' : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨hcont,hm⟩ := hQ R hR
  obtain ⟨hp,hp'⟩ := hc R hR (Q R hR) hcont hm t ht'
  have hs := hp'.trans (le_of_lt hR')
  obtain ⟨hs1,hs2⟩ := le_min_iff.mp hs
  obtain ⟨hA,hA'⟩ := hk t ht
  let rA := (zsb_spectral hf D ht' hA).some
  let rB := (Q R hR).spectral t ht'
  have hB := isHilbertSchmidt_of_hasSpectralResolution rB
  have hB' := (zsb_hs_of_diff hA hB hp).trans (add_le_add hs1 hA')
  have hInv := hn (Q R hR) hcont hm 0 (FlatM4.pr_zero_mem_interval hf) t ht'
  have hpert := abs_m_sub_le_hsNorm rA rB hA hB hp hd
    (fun i => (min_le_left _ _).trans (spectral_gap_resolution rA (hgap t ht) i))
    (fun i => (min_le_right _ _).trans (zsc_trace_regular_gap (Q R hR).prop
      (FlatM4.pr_zero_mem_interval hf) ht' hInv rB i))
  refine ⟨hp, ?_⟩
  rw [abs_sub_comm]
  refine (add_le_add le_rfl (hpert.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hA' hB') (by positivity)) (hsNorm_nonneg _ _)))).trans ?_
  rw [← one_add_mul, mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 1 + L)).mp hs2

#print axioms zsb_hs_of_diff
#print axioms zsb_cutoff_trace

end RieszChaos.ProofsB

