module

public import ChaosF.Section7.Proofs.SignedTypedPlacement
public import ChaosF.Section7.Proofs.SignedTubeCatalogue

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

/-- The actual adaptive placement bound for one dyadic class on the
nominal forward step. A finite union of grid tests is discarded only
from receiver weights; all source marks still enter the impulses. -/
theorem signed_adaptive_tube_placement {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (hwin : Icc L.I.b L.T' ⊆ Icc F.α F.θ)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hA : 0 ≤ A) (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    {m : ℕ} (parent : Fin m → Fin (m+1)) (hparent : ∀ i, (parent i).val < i.val+1)
    (kind : Fin m → SignedEdgeKind) (n p : ℕ) (hn : 1 ≤ n) (hp : 0 < p)
    (δ X V y u : ℝ) (hδ : 0 < δ) (hy : 0 < y) (hu : 0 < u)
    (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hh : 0 ≤ L.I.h) (hh₁ : L.I.h ≤ 1) (hcov : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad)
    (hhsmall : Cf*L.I.h^2 ≤ 1/4) (hyu : y ≤ L.I.h*u)
    (hδy : Real.exp (1+Cf)*δ ≤ y) (hδu : Real.exp (1+Cf)*δ ≤ u) :
    let ν := Measure.pi fun _ : Fin N => μ
    let tests := signedPhaseGrid δ X V
    let U := (tests.powerset.filter fun Q => Q.card ≤ p)
    let f := fun i => signedEdgeKernel F L A Cf (kind i)
    let M := fun i => signedEdgeCost N A K Cf cf (kind i)
    let v := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
      (L.I.h*(2*y)^2*(2*u)*min 1 ((2*u)^3))
    let W := 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ i, M i)*v
    let I := Icc L.I.a (L.I.a+L.I.h)
    let test := signedTubeTest F.E.φ L.I.a L.I.a (L.I.a+L.I.h) (2*y) (2*u)
    ∃ G : Set (Config N), MeasurableSet G ∧
      ν Gᶜ ≤ (U.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ w : (Fin (m+1) → Fin N) → ℝ,
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) → ∀ J : ℝ, 0 < J →
        (∀ i, ∑ t ∈ Finset.univ.filter (fun t : Fin (m+1) → Fin N => i ∈ Finset.univ.image t),
          w t*coarseTupleValue (signedTreeTest parent f univ) t Z ≤ J) →
        let π := signedPlacement parent f w Z
        let hit := fun j => Finset.univ.filter fun i => Z i ∈ test j
        let D := 2*(n:ℝ)*(m+1)*J/(p:ℝ)
        ∃ Q ⊆ tests, Q.card < p ∧ (∑ i ∈ Q.biUnion hit, π i) ≤ 2*(p:ℝ)*D ∧
          ∀ z : Phase, ‖z.1‖ ≤ X → ‖z.2‖ ≤ V →
            ∑ i ∈ (Finset.univ.filter fun i => ∃ t ∈ I,
              ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a (Z i)).1‖ ≤ y ∧
              ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a (Z i)).2‖ ≤ u) \ Q.biUnion hit,
              π i ≤ 2*(W+D) := by
  let f := fun i => signedEdgeKernel F L A Cf (kind i)
  let tests := signedPhaseGrid δ X V
  let test := signedTubeTest F.E.φ L.I.a L.I.a (L.I.a+L.I.h) (2*y) (2*u)
  let v := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
      (L.I.h*(2*y)^2*(2*u)*min 1 ((2*u)^3))
  have hC : 0 ≤ coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2 :=
    add_nonneg (coarseMassK_nonneg Cf cf h.env.data.C_pos.le)
      (mul_nonneg h.env.data.C_pos.le (sq_nonneg _))
  have hv : 0 ≤ v := by
    have : 0 ≤ min 1 ((2*u)^3) := le_min zero_le_one (by positivity)
    unfold v
    positivity
  have hle : L.I.a ≤ L.I.a+L.I.h := by linarith
  have ht (j) : MeasurableSet (test j) := signed_tube_test_meas h.env.flow ha hcov hle j
  have hpTest (j : Phase) (_ : j∈tests) : μ.real (test j) ≤ v := by
    have he : L.I.a+L.I.h-L.I.a=L.I.h := by ring
    have hh' : Cf*(L.I.a+L.I.h-L.I.a)^2 ≤ 1/4 := by rwa [he]
    have hyu' : 2*y ≤ (L.I.a+L.I.h-L.I.a)*(2*u) := by rw [he]; linarith
    simpa only [v,test,he] using signed_tube_test_probability h.env.data h.env.flow ha hcov hh'
      (by positivity : 0<2*y) (by positivity : 0<2*u) hyu' μ K hK hμ j
  obtain ⟨G,hG,hGP,htrim⟩ := signed_typed_placement L P Bs T pad Cf cf A h hpad hwin
    hsmall hscale hA μ K hK hμ parent hparent kind tests test ht v hv hpTest n p hn hp
  refine ⟨G,hG,hGP,?_⟩
  intro Z hZG w hw J hJ hinc
  obtain ⟨Q,hQ,hQcard,hQmass,hremain⟩ := htrim Z hZG w hw J hJ hinc
  refine ⟨Q,hQ,hQcard,hQmass,?_⟩
  intro z hX hV
  obtain ⟨g,hg,hgsub⟩ := signed_catalogue_covers h.env.data h.env.flow ha hh hh₁ hcov hhsmall
    hδ hy hu hyu hδy hδu z hX hV
  let hit := fun j => Finset.univ.filter fun i => Z i ∈ test j
  let raw := Finset.univ.filter fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
    ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a (Z i)).1‖ ≤ y ∧
    ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a (Z i)).2‖ ≤ u
  have hsub : raw \ Q.biUnion hit ⊆ hit g \ Q.biUnion hit := by
    intro i hi
    have hh := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hgsub (Finset.mem_filter.mp hh.1).2⟩,hh.2⟩
  have hπ (i) : 0 ≤ signedPlacement parent f w Z i := by
    unfold signedPlacement
    apply Finset.sum_nonneg
    intro t _
    split_ifs
    · apply mul_nonneg (hw t).1
      unfold coarseTupleValue
      split_ifs
      · exact (signed_tree_test_cap parent f (fun _ => 1) (fun _ => zero_le_one)
          (fun j => signed_edge_kernel_cap F L A Cf (kind j)) _ _).1
      · exact le_rfl
    · exact le_rfl
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hπ i)).trans (hremain g hg)

end ChaosF.S7
