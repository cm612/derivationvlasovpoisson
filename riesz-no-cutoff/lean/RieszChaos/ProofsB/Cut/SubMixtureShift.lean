module

public import RieszChaos.ProofsB.Cut.DefectMixture

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 740000 in
/-- The shifted midpoint transport identity only needs the generating
frame and the two free drift identities. The observable's centring
and the sampling density may use a different, transported law. -/
theorem cut_sub_shifted_transport (D : CutTrial)
    {N : ℕ} {s : ℝ} (hs : s ∈ Icc 0 D.T) (Z : Config N) (hZ : IsCollisionFree Z)
    (p : ℝ → Phase → Phase → ℝ) (A : ℝ → Phase → Phase → Pos)
    (F : Phase → Phase → ℝ) (U R : Phase → Phase → Pos)
    (hp : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))))
    (hA : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => A q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))))
    (hpF : ∀ i j, HasDerivWithinAt (fun r => p r (D.flow.Φ r s i) (D.flow.Φ r s j))
      (F i j) (Icc 0 D.T) s)
    (hAF : ∀ i k, HasDerivWithinAt (fun r => A r (D.flow.Φ r s i) (D.flow.Φ r s k))
      (U i k-R i k) (Icc 0 D.T) s) :
    particleTransportDerivative D.T (D.S N) (midRawCorrection p A) s Z + midRetainedTerm (p s) R Z =
      (N:ℝ)⁻¹*midTripleSum (midShiftedResidualDensity D.α D.g s (p s) (A s) F U R Z) := by
  have hs' := profileTimeInterval_subset hs
  have hpd (i j : Phase) := hp.differentiableOn one_ne_zero (s,i,j) ⟨hs',mem_univ _⟩
  have hAd (i k : Phase) := hA.differentiableOn one_ne_zero (s,i,k) ⟨hs',mem_univ _⟩
  let V := midShiftedResidualDensity D.α D.g s (p s) (A s) F U R Z
  let W (i j k : Fin N) := fderiv ℝ (fun v : Pos => p s ((Z i).1,v) (Z j)) (Z i).2 (R (Z i) (Z k))
  have H (i j k : Fin N) (_hij : i ≠ j) (_hik : i ≠ k) (_hjk : j ≠ k) :
      HasDerivWithinAt (fun r =>
        p r (((D.S N (r-s) Z) i).1,((D.S N (r-s) Z) i).2 +
          (N:ℝ)⁻¹ • A r ((D.S N (r-s) Z) i) ((D.S N (r-s) Z) k)) ((D.S N (r-s) Z) j) -
        p r ((D.S N (r-s) Z) i) ((D.S N (r-s) Z) j))
        (V i j k-(N:ℝ)⁻¹*W i j k) (profileTimeInterval D.T) s :=
    mid_shifted_triple_transport D.hT D.frame (D.hS N) hs Z hZ p A F U R hpd hAd hpF hAF i j k
  have HT := mid_raw_correction_sum_derivative D.hT (D.S N) p A hs' Z
    (fun i j k => V i j k-(N:ℝ)⁻¹*W i j k) H
  rw [HT]
  unfold midRetainedTerm
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>V i j k-(N:ℝ)⁻¹*W i j k)+((N:ℝ)^2)⁻¹*midTripleSum W =
    (N:ℝ)⁻¹*midTripleSum V
  have he : midTripleSum (fun i j k=>V i j k-(N:ℝ)⁻¹*W i j k) =
      midTripleSum V-(N:ℝ)⁻¹*midTripleSum W := by
    rw [←mid_triple_sum_scale W ((N:ℝ)⁻¹)]
    unfold midTripleSum
    simp_rw [←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>?_)))
    split_ifs <;> simp
  rw [he]
  ring

end RieszChaos.ProofsB
