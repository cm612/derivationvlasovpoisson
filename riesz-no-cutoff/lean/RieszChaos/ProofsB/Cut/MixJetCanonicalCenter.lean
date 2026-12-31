module

public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveCenter
public import RieszChaos.ProofsB.Cut.MixSliceData

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

theorem cut_mix_canonical_primitive_center (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hN : 2 ≤ N)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 D.T) :
    IsSeparatelyCentred (vlasovMeasure (D.F N) s)
      (shlP D.T h D.α D.χ r (D.F N) D.flow.Φ s) := by
  have hN₁ : 1 ≤ N := by omega
  have hj := cut_mix_canonical_field_jet D hm (m := 4) (by omega)
  have hscore := cut_mix_canonical_score_jet D hm ha 3 one_pos
  obtain ⟨L,hL,H⟩ := hscore
  have hSc (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      ∃ S : ℝ, Continuous (velocityScore (D.F N) t) ∧
        ∀ z, ‖velocityScore (D.F N) t z‖ ≤ S := by
    have h := H N hN t ht
    rw [ha N] at h
    exact ⟨L*(N:ℝ)^(1:ℝ),h.1.continuous,fun z => by
      simpa only [norm_iteratedFDeriv_zero] using h.2 0 (by omega) z⟩
  obtain ⟨B,hB,HB⟩ := cut_mix_density_bracket D hm 8
  have hD (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      ∃ A ≥ 0, ContDiff ℝ 2 (D.F N t) ∧
        (∀ z, 0 < D.F N t z) ∧ ∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ A*japaneseBracket z^(-(8:ℝ)) := by
    obtain ⟨A,hA,hc,hpos,hJ,_⟩ := cut_mix_slice_ratios D hm N hN₁ t ht
    refine ⟨A*B,by positivity,hc,hpos,fun z => (hJ z).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (HB N t ht z).2 hA
  obtain ⟨_,_,Hd⟩ := cut_mix_log_jet_growth D hm 1 le_rfl one_pos
  have hd (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      Differentiable ℝ (Real.log ∘ D.F N t) := (Hd N hN t ht).1.differentiable (by simp)
  obtain ⟨C,hC,HC⟩ := cut_mix_flow_shell_jets D hm ha hj ⟨L,hL,H⟩
  have hvel : mthree_velocity_bound D.α D.T (D.F N) D.flow.Φ D.χ (C*(N:ℝ)^(1:ℝ)) := by
    intro r hr s hs u hu x y
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 hu.2⟩
    simpa only [mthree_advected,micClamp_of_mem ht,mthree_major] using HC N hN r hr s hs u hu x y
  exact cut_mix_primitive_center D hm hN₁ (cut_mix_canonical_measure_preserving D hm N hN₁)
    hSc hD hd hr hh hh1 hs (by positivity) hvel

end RieszChaos.ProofsB
