module

public import RieszChaos.ProofsB.Cut.OuterAnnulusMixIntegral
public import RieszChaos.ProofsB.Cut.MixJetSquareRows
public import RieszChaos.ProofsB.Cut.SubMixtureLaw

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs RepulsiveChaos.ExampleSplit
open scoped ENNReal Interval

set_option maxHeartbeats 720000 in
theorem cut_outer_mix_grad_square_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : D.α ≤ 2)
    (hScore : ∀ N, D.a N = velocityScore (D.F N))
    (hJ : JetH unitW 0 1 Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C ≥ 0,
      ∀ N ≥ 1, ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α →
      ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      ∀ x : Phase,
        (∫⁻ y, ENNReal.ofReal (‖cut_outer_soft_g D N a r h s x y‖ ^ 2)
          ∂vlasovMeasure (D.F N) s)
            ≤ ENNReal.ofReal ((C*r^(-ε))^2*h^3*r^(2*(-1+d))) := by
  have hpush (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
      (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :=
    cut_sub_mix_law_transport D hm hN hs ht
  obtain ⟨U,hU,A,hA,hrows⟩ := cut_mix_grad_square D hm hpush
  obtain ⟨B,hB,hgrad⟩ := cut_outer_mix_grad_integral D hm ha hScore hJ hε
  refine ⟨min U 1,lt_min hU zero_lt_one,min_le_right _ _,A*B,mul_nonneg hA hB,?_⟩
  intro N hN d hd had a r h s hp har hra hrh hh hs x
  have hr := hp.trans_le har
  let K := B*r^(-ε)
  have hK : 0 ≤ K := mul_nonneg hB (Real.rpow_nonneg hr.le _)
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, varSupGradBound D.α K r D.flow.Φ s x y u) ^ 2)
        ∂vlasovMeasure (D.F N) s := by
      apply lintegral_mono
      intro y
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (hgrad N hN a r h s hp har hra hrh (hh.trans (min_le_right _ _)) hs x y) 2)
    _ ≤ _ := by
      simpa only [K,mul_assoc] using hrows N hN K hK d hd had r h s hr hrh
        (hh.trans (min_le_left _ _)) hs x

end RieszChaos.ProofsB
