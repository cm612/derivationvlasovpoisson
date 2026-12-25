module
public import ChaosF.Section7.Proofs.SignedActualAdaptiveTube
public import ChaosF.Section7.Proofs.SignedTrimUnion

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

/-- One event supplies the entire family of dyadic trimming tests.
The selected catalogue entries remove only receiver weights; the
union does not remove any source from the impulse. -/
theorem signed_simultaneous_tube_trimming {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (Λ : ℝ) (hL : L.Ok F Λ) (hΛ : 1 ≤ Λ)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hA : 0 ≤ A) (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    {m : ℕ} (parent : Fin m → Fin (m+1)) (hparent : ∀ i, (parent i).val < i.val+1)
    (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool) (n p : ℕ) (hn : 1 ≤ n) (hp : 0 < p)
    (δ X V : ℝ) (hδ : 0 < δ) {ι : Type*} (I : Finset ι) (y u : ι → ℝ)
    (hy : ∀ i∈I, 0 < y i) (hu : ∀ i∈I, 0 < u i)
    (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hh : 0 ≤ L.I.h) (hh₁ : L.I.h ≤ 1) (hcov : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad)
    (hhsmall : Cf*L.I.h^2 ≤ 1/4) (hyu : ∀ i∈I, y i ≤ L.I.h*u i)
    (hδy : ∀ i∈I, Real.exp (1+Cf)*δ ≤ y i) (hδu : ∀ i∈I, Real.exp (1+Cf)*δ ≤ u i) :
    let ν := Measure.pi fun _ : Fin N => μ
    let tests := signedPhaseGrid δ X V
    let U := (tests.powerset.filter fun Q => Q.card ≤ p)
    let M := fun i => signedEdgeCost N A K Cf cf (kind i)
    let v := fun j => (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
      (L.I.h*(2*y j)^2*(2*u j)*min 1 ((2*u j)^3))
    let W := fun j => 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ i, M i)*v j
    let J := ((m:ℝ)+1)*Λ^m
    let D := 2*(n:ℝ)*(m+1)*J/(p:ℝ)
    let test := fun j => signedTubeTest F.E.φ L.I.a L.I.a (L.I.a+L.I.h) (2*y j) (2*u j)
    ∃ G : Set (Config N), MeasurableSet G ∧
      ν Gᶜ ≤ (I.card:ℝ≥0∞)*(U.card:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      ∀ c : (Fin (m+1) → Fin N) → ℝ, (∀ t, 0 ≤ c t ∧ c t ≤ 1) →
      let E := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
      let π := fun i => ∑ t : Fin (m+1) → Fin N,
        if t 0 = i ∧ Function.Injective t then c t*(∏ j, E j (t (parent j)) (t j.succ)) else 0
      ∃ Q : ι → Finset Phase, (∀ j∈I, Q j⊆tests ∧ (Q j).card < p) ∧
        let exc := I.biUnion (fun j => (Q j).biUnion fun x => Finset.univ.filter fun i => Z i∈ test j x)
        (∑ i∈exc, π i) ≤ (I.card:ℝ)*(2*(p:ℝ)*D) ∧
        ∀ j∈I, ∀ z : Phase, ‖z.1‖≤X → ‖z.2‖≤V →
          ∑ i∈(Finset.univ.filter fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
            ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a (Z i)).1‖≤y j ∧
            ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a (Z i)).2‖≤u j) \ exc, π i ≤ 2*(W j+D) := by
  classical
  have htest (j) (hj : j∈I) := signed_actual_adaptive_tube_placement L P Bs T pad Cf cf A h
    hpad Λ hL hΛ hsmall hscale hA μ K hK hμ parent hparent kind swap n p hn hp δ X V (y j) (u j)
    hδ (hy j hj) (hu j hj) ha hh hh₁ hcov hhsmall (hyu j hj) (hδy j hj) (hδu j hj)
  choose G hG hGp hGt using htest
  let G' := ⋂ j : I, G j j.property
  refine ⟨G',MeasurableSet.iInter (fun j : I => hG j j.property),?_,?_⟩
  · unfold G'
    rw [compl_iInter]
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun (j : I) _ => hGp j j.property)).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_assoc]
  · intro Z hZ S hS c hc
    let E := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
      else signedRetainedEdge (F:=F) L A Z S (kind j) i l
    let π := fun i => ∑ t : Fin (m+1) → Fin N,
      if t 0 = i ∧ Function.Injective t then c t*(∏ j, E j (t (parent j)) (t j.succ)) else 0
    have hπ (i) : 0 ≤ π i := by
      unfold π
      apply Finset.sum_nonneg
      intro t _
      split_ifs
      · refine mul_nonneg (hc t).1 (Finset.prod_nonneg fun j _ => ?_)
        have hrow := (signed_retained_edge_rows L P Bs T pad Cf cf A Λ h (signed_suffix_subset hL)
          Z S hS (by linarith) (kind j)).1
        unfold E
        split_ifs <;> apply hrow
      · exact le_rfl
    have hLocal (j) (hj : j∈I) := hGt j hj Z (mem_iInter.mp hZ ⟨j,hj⟩) S hS c hc
    choose Q hQ hQn hMass hRemain using hLocal
    let Q' := fun j => if hj : j∈I then Q j hj else ∅
    refine ⟨Q',fun j hj => by simp only [Q',dif_pos hj]; exact ⟨hQ j hj,hQn j hj⟩,?_⟩
    let test := fun j => signedTubeTest F.E.φ L.I.a L.I.a (L.I.a+L.I.h) (2*y j) (2*u j)
    let cut := fun j => (Q' j).biUnion (fun x => Finset.univ.filter fun i => Z i∈test j x)
    let J := ((m:ℝ)+1)*Λ^m
    let D := 2*(n:ℝ)*(m+1)*J/(p:ℝ)
    let v := fun j => (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
      (L.I.h*(2*y j)^2*(2*u j)*min 1 ((2*u j)^3))
    let W := fun j => 2*Real.exp 1*(N:ℝ)^(m+1)*(∏ i, signedEdgeCost N A K Cf cf (kind i))*v j
    let tube := fun j z => Finset.univ.filter fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
      ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a (Z i)).1‖≤y j ∧
      ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a (Z i)).2‖≤u j
    have hcut (j) (hj : j∈I) : ∑ i∈cut j, π i ≤ 2*(p:ℝ)*D := by
      simpa only [cut,Q',dif_pos hj,test,π,E,J,D] using hMass j hj
    have htube (j) (hj : j∈I) (z : Phase) (hx : ‖z.1‖≤X) (hz : ‖z.2‖≤V) :
        ∑ i∈tube j z \ cut j, π i ≤ 2*(W j+D) := by
      simpa only [tube,cut,Q',dif_pos hj,test,π,E,J,D,W,v] using hRemain j hj z hx hz
    have hm := signed_trim_union I cut (fun _ => ∅) π hπ (fun _ => 2*(p:ℝ)*D) (fun _ => 0)
      hcut (by intro j hj; simp)
    change (∑ i∈I.biUnion cut, π i) ≤ _ ∧ _
    refine ⟨hm.1.trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul]; rfl),?_⟩
    intro j hj z hx hz
    have hc' : cut j ⊆ I.biUnion cut := fun i hi => Finset.mem_biUnion.mpr ⟨j,hj,hi⟩
    have hsub : tube j z \ I.biUnion cut ⊆ tube j z \ cut j := fun i hi =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1,fun ho => (Finset.mem_sdiff.mp hi).2 (hc' ho)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hπ i)).trans (htube j hj z hx hz)

end ChaosF.S7
