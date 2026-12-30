module

public import RieszChaos.ProofsB.ZeroSub.ZsbLiftHS
public import RieszChaos.ProofsB.ZeroSub.ZsbMajorant
public import RieszChaos.ProofsB.ZeroSub.ZsbPositive
public import RieszChaos.ProofsB.ZeroSub.ZsbRegBound
public import RieszChaos.ProofsB.FlatPullbackAux

/-! # Generator convergence in the common Lebesgue space, including density zeros -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}

theorem zsb_generator_kernels (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (D : LinearisedData α T f)
    (hs : ∀ t ∈ profileTimeInterval T, IsHilbertSchmidt (A_t D.Ufam t) ∧
      Nonempty (HasSpectralResolution (A_t D.Ufam t))) : ZsbKernels D (zsbF hα hf g) := by
  refine ⟨hs, ?_⟩
  intro χ hχ R hR
  let I := profileTimeInterval T
  let F := zsbF hα hf g
  let N := fun n : ℕ => max 1 n
  have hn : ∀ n, 1 ≤ N n := fun _ => le_max_left _ _
  have he : ∀ᶠ n in atTop, N n = n :=
    (eventually_ge_atTop 1).mono fun _ hn' => max_eq_right hn'
  have H := zsb_family hα hf hg
  have h0 := FlatM4.pr_zero_mem_interval hf
  let K := fun u => regularisedPulledBackKernel α χ R u D.Φ
  have hp : ∀ n z, 0 < F (N n) 0 z := fun n => (H.trans (N n) (hn n)).positive 0 h0
  have hf0 := hf.nonnegative 0 h0
  have hm : ∀ n, Measurable (F (N n) 0) := fun n => H.meas _ 0 h0
  have hm0 := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hl : ∀ z, Tendsto (fun n => F (N n) 0 z) atTop (𝓝 (f 0 z)) := by
    intro z
    exact (zsb_row_limit hα hf g 0 z).congr' (he.mono fun n h => by simp only [F, h])
  have hk : ∀ n t, t ∈ I → Measurable (Function.uncurry (K (F (N n)) t)) :=
    fun n t ht => zsb_reg_measurable hχ hR (H.smooth _ _ ht).continuous
      (H.score_meas _ (hn n) t ht) (D.frame.pushes_measure t ht).measurable
  have hk0 : ∀ t, t ∈ I → Measurable (Function.uncurry (K f t)) :=
    fun t ht => zsb_reg_measurable hχ hR (hf.schwartz.contDiff _ ht).continuous
      (m2_flat_score_measurable hf ht) (D.frame.pushes_measure t ht).measurable
  obtain ⟨B,hB,hBi⟩ := zsb_lift_majorant H
  obtain ⟨A,hA,ha⟩ := zsb_reg_weight hα hf hg D.frame.characteristics hχ hR
  have hc : ∀ z w, 0 < f 0 z * f 0 w →
      TendstoUniformlyOn (fun n t => K (F (N n)) t z w) (fun t => K f t z w) atTop I := by
    intro z w hzw
    have hz : 0 < f 0 z := pos_of_mul_pos_left hzw (hf0 w)
    have h := zsb_reg_positive hα hf hg D.frame.characteristics hχ hR z w hz
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [he, h ε hε] with n hn' hn''
    rw [hn']
    exact hn''
  have hu : (1/8:ℝ) < 1/4 := by norm_num
  have hhs := zsb_lift_hs (F := fun n => F (N n)) (f := f)
    (K := fun n => K (F (N n))) (K₀ := K f) hp hf0 hm hm0 hl hk hk0 hu hA
    (fun n => ha _ (hn n)) (fun n => hB _ (hn n)) hBi hc
  refine ⟨fun n hn' => ?_, hhs.2, fun ε hε => ?_⟩
  · simpa only [N, max_eq_right hn'] using hhs.1 n
  · have hconv := zsk_lift_converges (u := fun n => F (N n) 0) (u₀ := f 0)
      (K := fun n => K (F (N n))) (K₀ := K f) hp hf0 hm hm0 hl hk hk0 hu hA
      (fun n => ha _ (hn n)) (fun n => hB _ (hn n)) hBi hc ε hε
    filter_upwards [he,hconv] with n hn' hc'
    rw [hn'] at hc'
    exact hc'

#print axioms zsb_generator_kernels

end RieszChaos.ProofsB
