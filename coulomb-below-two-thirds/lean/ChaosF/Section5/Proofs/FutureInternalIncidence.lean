module
public import ChaosF.Section5.Proofs.FutureWeightedTest

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- Every actual internal tuple belongs to a star or chain in the
masked visit and near-edge graphs. A repeated edge in the star
covers the first-price family. The degree bound costs 4 L M². -/
theorem future_internal_incidence {N : ℕ} (J B : Fin N→Fin N→ℝ) (A : Finset (FutureQuad N))
    (back : Bool) (L M : ℝ) (hL : 0≤L) (hM : 0≤M)
    (hJ : ∀ i j,0≤J i j) (hB : ∀ i j,0≤B i j)
    (hJs : ∀ i j,J i j=J j i) (hBs : ∀ i j,B i j=B j i)
    (hJrow : ∀ i,∑ j,J i j≤L) (hBrow : ∀ i,∑ j,B i j≤M)
    (hEdges : ∀ p∈A,1≤J p.1 p.2.1 ∧ 1≤B p.1 p.2.2.1 ∧
      1≤B (if back then p.2.2.1 else p.1) p.2.2.2) :
    ∀ i,((A.filter (fun p=>i∈futureQuadSupport p)).card:ℝ)≤4*L*M^2 := by
  intro i
  let W := fun p : FutureQuad N=>J p.1 p.2.1*B p.1 p.2.2.1*B (if back then p.2.2.1 else p.1) p.2.2.2
  have hW (p : FutureQuad N) : 0≤W p := mul_nonneg (mul_nonneg (hJ _ _) (hB _ _)) (hB _ _)
  have h1 (p : FutureQuad N) (hp : p∈A) : 1≤W p := by
    obtain ⟨h₁,h₂,h₃⟩ := hEdges p hp
    unfold W; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) h₃
  calc
    _ = ∑ p∈A.filter (fun p=>i∈futureQuadSupport p),(1:ℝ) := by simp
    _ ≤ ∑ p∈A.filter (fun p=>i∈futureQuadSupport p),W p := sum_le_sum fun p hp=>h1 p (mem_filter.mp hp).1
    _ ≤ ∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),W p := sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (subset_univ _)) (fun p _ _=>hW p)
    _ ≤ _ := by
      cases back
      · exact future_star_incidence J B L M hL hM hJ hB hJs hBs hJrow hBrow i
      · exact future_chain_incidence J B L M hL hM hJ hB hJs hBs hJrow hBrow i
end ChaosF.Proofs
