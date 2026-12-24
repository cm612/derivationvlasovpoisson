module

public import ChaosF.Section7.Proofs.SignedKernelPacket
public import ChaosF.Section7.Proofs.SignedPlacementMeasure

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

theorem signed_edge_cost_nonneg {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A K : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (e : SignedEdgeKind) :
    0 ≤ signedEdgeCost N A K Cf cf e := by
  have hCf := h.env.data.C_pos.le
  have hm := coarseMassK_nonneg Cf cf hCf
  have hlog : 0 ≤ logScale N := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := coarse_scale_bounds N h.two
    linarith
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hR : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hg : 0 ≤ gg N := div_nonneg (mul_nonneg hq hτ) (sq_nonneg _)
  cases e <;> simp only [signedEdgeCost] <;> positivity

/-- All four signed tree types use the same placement trimming proof.
The fixed-mark estimates supply the numerical mean factors, including
the separate diagonal suffix moment. -/
theorem signed_typed_placement {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (hwin : Icc L.I.b L.T' ⊆ Icc F.α F.θ)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hA : 0 ≤ A) (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    {m : ℕ} (parent : Fin m → Fin (m+1)) (hparent : ∀ i, (parent i).val < i.val+1)
    (kind : Fin m → SignedEdgeKind) {ι : Type*} (tests : Finset ι)
    (V : ι → Set Phase) (hV : ∀ i, MeasurableSet (V i))
    (v : ℝ) (hv : 0 ≤ v) (hprob : ∀ i∈tests, μ.real (V i) ≤ v)
    (n p : ℕ) (hn : 1 ≤ n) (hp : 0 < p) :
    let ν := Measure.pi fun _ : Fin N => μ
    let E := (tests.powerset.filter fun Q => Q.card ≤ p)
    let f := fun i => signedEdgeKernel F L A Cf (kind i)
    let M := fun i => signedEdgeCost N A K Cf cf (kind i)
    let W := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ i, M i)*v
    ∃ G : Set (Config N), MeasurableSet G ∧
      ν Gᶜ ≤ (E.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ w : (Fin (m+1) → Fin N) → ℝ,
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) → ∀ J : ℝ, 0 < J →
        (∀ i, ∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => i ∈ Finset.univ.image t),
          w t*coarseTupleValue (signedTreeTest parent f univ) t Z ≤ J) →
        let π := signedPlacement parent f w Z
        let hit := fun j => Finset.univ.filter fun i => Z i ∈ V j
        let D := 2*(n:ℝ)*(m+1)*J/(p:ℝ)
        ∃ Q ⊆ tests, Q.card < p ∧ (∑ i ∈ Q.biUnion hit, π i) ≤ 2*(p:ℝ)*D ∧
          ∀ j∈tests, ∑ i ∈ hit j \ Q.biUnion hit, π i ≤ 2*(W+D) := by
  classical
  exact signed_placement_test_trim μ parent hparent
    (fun i => signedEdgeKernel F L A Cf (kind i))
    (fun i => signed_edge_kernel_meas L P Bs T pad Cf cf A h hpad hwin (kind i))
    (fun _ => 1) (fun i => signedEdgeCost N A K Cf cf (kind i)) (fun _ => zero_le_one)
    (fun i => signed_edge_cost_nonneg L P Bs T pad Cf cf A K h hA hK (kind i))
    (fun i => signed_edge_kernel_cap F L A Cf (kind i))
    (fun i => signed_edge_kernel_mean L P Bs T pad Cf cf A h hpad hwin hsmall hscale hA μ K hK hμ (kind i))
    tests V hV v hv hprob N n p hn hp

end ChaosF.S7
