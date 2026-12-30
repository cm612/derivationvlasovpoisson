module

public import RieszChaos.Proofs.GoodPoints

/-! # Posterior estimates for a general Riesz flow

Adapted from the corresponding posterior lemmas in Information and Proofs.
Only the measurable, volume-preserving flow and its inverse are used.
-/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Matrix Proofs
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology

variable {postα : ℝ}

theorem varSup_hoeffding_goodPoint_P0_proof :
    ∀ (c C Cstar : ℝ), 0 < c → 0 < C → 0 < Cstar →
      ∃ (C_h c_h : ℝ), 0 < C_h ∧ 0 < c_h ∧
        ∀ (N m ell : ℕ) (a t : ℝ) (D : ParameterizedLaw ell)
          (S : ℝ → Config N → Config N) (η : ParameterSpace ell),
          2 ≤ m →
          (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
          (ell : ℝ) ≤ C * (m : ℝ) ^ 6 →
          (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a →
          0 < t →
          η ∈ doubledParameterBox a ell →
          FisherSpectralBounds D a N t c C →
          PosteriorDensityAssumptions D a N t →
          PosteriorDerivativeBounds D a N t m Cstar →
          IsRieszParticleFlow postα S →
          particleLaw S (D.f0 η) t
              {X : Config N | ¬ goodPointP0 S D a t X η} ≤
            ENNReal.ofReal
              (C_h * (ell : ℝ) ^ 2 *
                Real.exp (-c_h * (N : ℝ) ^ ((1 : ℝ) / 50) /
                  (m : ℝ) ^ 48)) := by
  intro c C Cstar hc hC hCs
  refine ⟨4,1/(8*C^2*Cstar^2),by norm_num,by positivity,?_⟩
  intro N m ell a t D S η hm hmN hell ha ht hη hspec hD hder hS
  obtain ⟨hN,ha'⟩ := scale_N_a a hm hmN ha
  let bad := {Z : Config N | ¬ IsGoodPointOn (doubledParameterBox a ell)
    (fun y => Real.log (productDensity (D.f0 y) Z)) (fisherInitial D a η) N η}
  have H := product_goodpoint D.f0 a C Cstar m N N ha' hC hCs hN hN le_rfl hm hell
    hD.1 hD.2.2.1 hder.1 η hη (fisherInitial D a η) rfl
  have hbad : {X : Config N | ¬ goodPointP0 S D a t X η} = (S (-t)) ⁻¹' bad := by
    ext X; rfl
  rw [hbad,particleLaw,pushforwardLaw,Measure.map_apply (hS.measurable t) (H.1.preimage (hS.measurable (-t)))]
  have hμ : initialProductLaw (D.f0 η) N ≪ (volume : Measure (Config N)) := by
    rw [initialProductLaw,productMeasure_eq_withDensity (density_slice_measurable D.f0 a hD.2.2.1 η hη)]
    exact withDensity_absolutelyContinuous _ _
  have hfree : ∀ᵐ Z ∂(initialProductLaw (D.f0 η) N), IsCollisionFree Z := by
    have hfreeV : ∀ᵐ Z ∂(volume : Measure (Config N)), IsCollisionFree Z := by
      rw [ae_iff]; simpa [isCollisionFree_iff_not_mem_collisionSet] using volume_collisionSet_eq_zero N
    exact hμ.ae_le hfreeV
  have he : (S t) ⁻¹' ((S (-t)) ⁻¹' bad) =ᵐ[initialProductLaw (D.f0 η) N] bad := by
    filter_upwards [hfree] with Z hZ
    simp [hS.flow_neg_apply t hZ]
  rw [measure_congr he]
  exact H.2

end RieszChaos.ProofsB
