module

public import ChaosF.Section7.Proofs.SignedRetainedPlacement

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

/-- Adaptive tube trimming for actual retained-list products.
The graph used in the incidence bound is the smaller actual suffix graph;
the enlarged envelopes are used only in the probability estimate. -/
theorem signed_actual_adaptive_tube_placement {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (Λ : ℝ) (hL : L.Ok F Λ) (hΛ : 1 ≤ Λ)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hA : 0 ≤ A) (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    {m : ℕ} (parent : Fin m → Fin (m+1)) (hparent : ∀ i, (parent i).val < i.val+1)
    (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool) (n p : ℕ) (hn : 1 ≤ n) (hp : 0 < p)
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
      ∀ Z ∈ G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
        ∀ c : (Fin (m+1) → Fin N) → ℝ, (∀ t, 0 ≤ c t ∧ c t ≤ 1) →
        let J := ((m:ℝ)+1)*Λ^m
        let K' := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
          else signedRetainedEdge (F:=F) L A Z S (kind j) i l
        let π := fun i => ∑ t : Fin (m+1) → Fin N,
          if t 0 = i ∧ Function.Injective t then c t*(∏ j, K' j (t (parent j)) (t j.succ)) else 0
        let hit := fun j => Finset.univ.filter fun i => Z i ∈ test j
        let D := 2*(n:ℝ)*(m+1)*J/(p:ℝ)
        ∃ Q ⊆ tests, Q.card < p ∧ (∑ i ∈ Q.biUnion hit, π i) ≤ 2*(p:ℝ)*D ∧
          ∀ z : Phase, ‖z.1‖ ≤ X → ‖z.2‖ ≤ V →
            ∑ i ∈ (Finset.univ.filter fun i => ∃ t ∈ I,
              ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a (Z i)).1‖ ≤ y ∧
              ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a (Z i)).2‖ ≤ u) \ Q.biUnion hit,
              π i ≤ 2*(W+D) := by
  classical
  have hwin := signed_suffix_subset hL
  obtain ⟨G,hG,hGP,htrim⟩ := signed_adaptive_tube_placement L P Bs T pad Cf cf A h hpad hwin
    hsmall hscale hA μ K hK hμ parent hparent kind n p hn hp δ X V y u hδ hy hu ha hh hh₁
    hcov hhsmall hyu hδy hδu
  refine ⟨G,hG,hGP,?_⟩
  intro Z hZG S hS c hc
  obtain ⟨w,hw,hprod,hinc⟩ := signed_retained_placement L P Bs T pad Cf cf A Λ h hL hpad hA
    Z S hS (by linarith) parent hparent kind swap c hc
  let J := ((m:ℝ)+1)*Λ^m
  have hJ : 0 < J := by unfold J; positivity
  have he (i : Fin N) : signedPlacement parent (fun j => signedEdgeKernel F L A Cf (kind j))
      w Z i = ∑ t : Fin (m+1) → Fin N, if t 0 = i ∧ Function.Injective t then
        c t*(∏ j, (if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) (t j.succ) (t (parent j))
            else signedRetainedEdge (F:=F) L A Z S (kind j) (t (parent j)) (t j.succ))) else 0 := by
    unfold signedPlacement
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t 0 = i
    · rw [if_pos ht,hprod t]
      simp only [ht,true_and]
    · simp only [ht,false_and,ite_false]
  have hh' := htrim Z hZG w hw J hJ hinc
  simp_rw [he] at hh'
  exact hh'

end ChaosF.S7
