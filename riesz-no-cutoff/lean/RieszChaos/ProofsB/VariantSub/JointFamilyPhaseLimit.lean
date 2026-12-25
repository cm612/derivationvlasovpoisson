module

public import RieszChaos.ProofsB.VariantSub.JointPicardFamily
public import RieszChaos.ProofsB.VariantSub.PicardHigherRank
public import RieszChaos.ProofsB.VariantSub.PhaseSliceJets
public import RieszChaos.ProofsB.VariantSub.UniformPhaseRankLimit

/-! # Arbitrary finite phase rank of the same characteristic limit -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter CoulombCutoff
open scoped Topology

set_option maxHeartbeats 1100000 in
theorem variant_joint_family_phase_limit {T R A : ℝ} {k : ℕ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    ∃ D : ℝ,1 ≤ D ∧ ∀ {α ρ : ℝ} {χ : ℝ → ℝ} {ell : ℕ}
    {s : Set (ParameterSpace ell)} {g : ParameterSpace ell → Phase → ℝ}
    (F : VariantPicardFamily ell T R α ρ χ s g)
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hα₂ : α ≤ 2) (hρ : 0 ≤ ρ)
    (hs : IsOpen s) (hcv : Convex ℝ s)
    (hg : ContDiffOn ℝ ((k+1:ℕ):ℕ∞) (fun p : ParameterSpace ell×Phase=>g p.1 p.2) (s×ˢ univ))
    (hgb : ∀ j ≤ k+1,∀ p ∈ s×ˢ (univ : Set Phase),japaneseBracket p.2^10*
      ‖iteratedFDeriv ℝ j (fun q : ParameterSpace ell×Phase=>g q.1 q.2) p‖ ≤ A),
      ∀ p ∈ s,(∀ t,ContDiff ℝ (k:ℕ∞) (F.inverse p t)) ∧
        (∀ j ≤ k,Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (F.inverse p q.1) q.2)) ∧
        ∀ j,1 ≤ j→j ≤ k→∀ t z,‖iteratedFDeriv ℝ j (F.inverse p t) z‖ ≤ D := by
  obtain ⟨D,hD,hRank⟩ := VariantJointPicard.uniform_rank (J:=k+1) hT hR hR hA (k+1) (by omega) le_rfl
  refine ⟨D,hD,?_⟩
  intro α ρ χ ell s g F hχ hα hα₂ hρ hs hcv hg hgb
  let P := F.jointData hT hR hA hχ hα hα₂ hρ hs hcv hg hgb
  let Φ (n : ℕ) (q : s×ℝ) := P.φ n q.1 0 (clampLE T q.2)
  let Ψ (q : s×ℝ) := F.inverse q.1 q.2
  have hPhase (n : ℕ) (p : s) :=
    variant_phase_slice_jets P n p.2 (hRank P n).2.1
  have hBound (n : ℕ) (q : s×ℝ) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k+1) (z : Phase) :
      ‖iteratedFDeriv ℝ j (Φ n q) z‖ ≤ D :=
    ((hPhase n q.1).2.2 j hjk q.2 z).trans
      (P.path_bound_clamp n j (fun _=>D) ((hRank P n).2.2.2 j hj hjk) q.2 (q.1,z) q.1.2)
  have hCv : TendstoUniformly (fun n (q : (s×ℝ)×Phase)=>Φ n q.1 q.2)
      (fun q=>Ψ q.1 q.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp F.uniform_inverse ε hε] with n hn q
    exact hn (q.1.1,q.1.2,q.2)
  obtain ⟨hReg,hLim⟩ := variant_uniform_phase_rank_limit k Φ Ψ
    (fun n q=>(hPhase n q.1).1 q.2) (fun _=>D) (fun _=>zero_le_one.trans hD) hBound hCv
  intro p hp
  let q₀ : s := ⟨p,hp⟩
  refine ⟨fun t=>hReg (q₀,t),?_,?_⟩
  · intro j hj
    have hC : TendstoUniformly (fun n (q : ℝ×Phase)=>iteratedFDeriv ℝ j (Φ n (q₀,q.1)) q.2)
        (fun q=>iteratedFDeriv ℝ j (F.inverse p q.1) q.2) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp (hLim j hj) ε hε] with n hn q
      exact hn ((q₀,q.1),q.2)
    exact hC.continuous (Filter.Eventually.of_forall fun n=>(hPhase n q₀).2.1 j (by omega)).frequently
  · intro j hj hjk t z
    exact le_of_tendsto ((hLim j hjk).tendsto_at ((q₀,t),z)).norm
      (Filter.Eventually.of_forall fun n=>hBound n (q₀,t) j hj (by omega) z)

end RieszChaos.ProofsB
