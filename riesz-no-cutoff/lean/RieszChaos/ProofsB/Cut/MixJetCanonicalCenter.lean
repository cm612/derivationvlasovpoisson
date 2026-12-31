module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveCenter
public import RieszChaos.ProofsB.Cut.MixSliceData

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

theorem cut_mix_canonical_primitive_center (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) {N : ℕ} (hN : 2 ≤ N)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 D.T) :
    IsSeparatelyCentred (vlasovMeasure (D.F N) s)
      (cut_mix_p D h r N s) := by
  have hN₁ : 1 ≤ N := by omega
  have hj := cut_mix_canonical_field_jet D hm (m := 4) (by omega)
  have hscore := cut_mix_canonical_score_jet D hm ha 3 one_pos
  obtain ⟨L,hL,H⟩ := hscore
  have hSc (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      ∃ S : ℝ, Continuous (D.a N t) ∧
        ∀ z, ‖D.a N t z‖ ≤ S := by
    have h := H N hN t ht
    exact ⟨L*(N:ℝ)^(1:ℝ),h.1.continuous,fun z => by
      simpa only [norm_iteratedFDeriv_zero] using h.2 0 (by omega) z⟩
  obtain ⟨C,hC,HC⟩ := cut_mix_flow_shell_jets D hm ha hj ⟨L,hL,H⟩
  have hvel : cut_mix_velocity_bound D N (C*(N:ℝ)^(1:ℝ)) := by
    intro r hr s hs u hu x y
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 hu.2⟩
    simpa only [cut_mix_adv,micClamp_of_mem ht,mthree_major] using HC N hN r hr s hs u hu x y
  exact cut_mix_primitive_center D hm hN₁ (cut_mix_canonical_measure_preserving D hm N hN₁)
    ha hSc hr hh hh1 hs (by positivity) hvel

end RieszChaos.ProofsB
