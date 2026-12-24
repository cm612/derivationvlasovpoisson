module

public import ChaosF.Section7.Proofs.SignedSuffixMeas
public import ChaosF.Section6.Proofs.CoarseTupleKernels

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

inductive SignedEdgeKind where
  | visit | suffix | diagonal | full

/-- The four edge kernels in the signed trees. The diagonal edge
represents a coincident source, and is not replaced by two independent
suffix leaves. -/
noncomputable def signedEdgeKernel (F : Pred) {N : ℕ} (L : Restart N)
    (A Cf : ℝ) (e : SignedEdgeKind) (z z' : Phase) : ℝ :=
  match e with
  | .visit => coarseSlow F N L.I.a A Cf z z'
  | .suffix => signedSuffixH F L z z'
  | .diagonal => (signedSuffixH F L z z')^2
  | .full => coarseBcap F N L.I.a z z'

noncomputable def signedEdgeCost (N : ℕ) (A K Cf cf : ℝ) (e : SignedEdgeKind) : ℝ :=
  match e with
  | .visit => 16*K*coarseMassK Cf cf*((A+1)^3+(A+1)^2*(1+Cf))*scTau N*scRf N^2*logScale N^2
  | .suffix | .full => (32*K*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N
  | .diagonal => (3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*
      17^2*charge N*scTau N^2*gg N

theorem signed_edge_kernel_cap (F : Pred) {N : ℕ} (L : Restart N) (A Cf : ℝ)
    (e : SignedEdgeKind) (z z' : Phase) :
    0 ≤ signedEdgeKernel F L A Cf e z z' ∧ signedEdgeKernel F L A Cf e z z' ≤ 1 := by
  cases e
  · unfold signedEdgeKernel coarseSlow
    split_ifs <;> norm_num
  · exact ⟨signed_suffixH_nonneg F L z z',min_le_left _ _⟩
  · refine ⟨sq_nonneg _,?_⟩
    change (signedSuffixH F L z z')^2 ≤ 1
    simpa using pow_le_pow_left₀ (signed_suffixH_nonneg F L z z')
      (show signedSuffixH F L z z' ≤ 1 from min_le_left _ _) 2
  · exact ⟨le_min zero_le_one (coarseB_nonneg _ _ _ _ _),min_le_left _ _⟩

theorem signed_edge_kernel_meas {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (hwin : Icc L.I.b L.T' ⊆ Icc F.α F.θ) (e : SignedEdgeKind) :
    Measurable (Function.uncurry (signedEdgeKernel F L A Cf e)) := by
  cases e
  · exact Measurable.ite (coarseEncounter_meas L.I.a ((A+1)*scRf N) (logScale N^2)
      P Bs T pad Cf cf h hpad) measurable_const measurable_const
  · exact signed_suffixH_meas L P Bs T pad Cf cf h hpad hwin
  · exact (signed_suffixH_meas L P Bs T pad Cf cf h hpad hwin).pow_const 2
  · exact measurable_const.min (coarseBC_meas L.I.a P Bs T pad Cf cf h hpad).1

theorem signed_edge_kernel_mean {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (hwin : Icc L.I.b L.T' ⊆ Icc F.α F.θ)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hA : 0 ≤ A) (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (e : SignedEdgeKind) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (signedEdgeKernel F L A Cf e z z') ∂μ ≤
      ENNReal.ofReal (signedEdgeCost N A K Cf cf e) := by
  obtain ⟨hr,hr₁,hτ,hτ₁,_,_,_,_,_,_,_,hlog,hlogb⟩ := coarse_scale_bounds N h.two
  cases e
  · exact coarseSlow_mean L.I.a A P Bs T pad Cf cf h hpad hA μ K hK hμ z
  · refine (signed_suffixH_first L P Bs T pad Cf cf h hpad hwin μ K hK hμ z).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change charge N*scTau N^2*(8*K*coarseMassK Cf cf*(Real.logb 2 (1/scRf N)+2)+1) ≤
      (32*K*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N
    have hk : 0 ≤ 8*K*coarseMassK Cf cf :=
      mul_nonneg (by positivity) (coarseMassK_nonneg Cf cf h.env.data.C_pos.le)
    have hs : Real.logb 2 (1/scRf N)+2 ≤ 4*logScale N := by linarith
    have hh := add_le_add (mul_le_mul_of_nonneg_left hs hk) hlog
    have hq : 0 ≤ charge N*scTau N^2 := by unfold charge; positivity
    have he := mul_le_mul_of_nonneg_left hh hq
    convert he using 1 <;> ring
  · exact signed_suffixH_second L P Bs T pad Cf cf h hpad hτ₁
      (hsmall.trans (by norm_num)) hwin μ K hK hμ z hr hr₁ hτ
  · exact coarseBcap_mean L.I.a P Bs T pad Cf cf h hpad hsmall hscale μ K hK hμ z

end ChaosF.S7
