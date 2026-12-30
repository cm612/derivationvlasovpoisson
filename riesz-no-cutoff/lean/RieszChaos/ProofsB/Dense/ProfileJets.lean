module

public import RieszChaos.Information.ShortDenseDefs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # The exact Fréchet topology is induced by bounded continuous jets -/

@[expose] public section
namespace RieszChaos
open Set Filter Topology
open scoped Topology

abbrev DenseJet (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => Phase) ℝ

abbrev DenseJetSpace := (n : ℕ) → (BoundedContinuousFunction Phase (DenseJet n))

noncomputable def dense_profile_jets (u : CbSmoothProfile) : DenseJetSpace := by
  classical
  intro n
  exact BoundedContinuousFunction.ofNormedAddCommGroup (iteratedFDeriv ℝ n (u:Phase→ℝ))
    (u.2.1.continuous_iteratedFDeriv (by simp)) (Classical.choose (u.2.2 n))
    (Classical.choose_spec (u.2.2 n)).2

theorem dense_profile_jets_apply (u : CbSmoothProfile) (n : ℕ) (x : Phase) :
    dense_profile_jets u n x = iteratedFDeriv ℝ n (u:Phase→ℝ) x := rfl

theorem dense_profile_jets_norm_sub (u v : CbSmoothProfile) (n : ℕ) :
    ‖dense_profile_jets u n-dense_profile_jets v n‖ = cbSmoothSeminorm n (u-v) := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm,cbSmoothSeminorm_apply,cbDerivSup]
  have he : (fun x=> (dense_profile_jets u n-dense_profile_jets v n) x) =
      iteratedFDeriv ℝ n ((u-v : CbSmoothProfile):Phase→ℝ) := by
    funext x
    change iteratedFDeriv ℝ n (u:Phase→ℝ) x - iteratedFDeriv ℝ n (v:Phase→ℝ) x =
      iteratedFDeriv ℝ n ((u:Phase→ℝ)-(v:Phase→ℝ)) x
    rw [iteratedFDeriv_sub (u.2.1.of_le (by simp)) (v.2.1.of_le (by simp))]
    rfl
  change sSup (range fun x=>‖(dense_profile_jets u n-dense_profile_jets v n) x‖) = _
  simp only [← he]

theorem dense_profile_jets_embedding : IsEmbedding dense_profile_jets := by
  refine ⟨isInducing_iff_nhds.2 (fun u=>?_ ),?_⟩
  · have h (l : Filter CbSmoothProfile) :
        l ≤ comap dense_profile_jets (𝓝 (dense_profile_jets u)) ↔ l ≤ 𝓝 u := by
      rw [← tendsto_iff_comap,← tendsto_id']
      rw [tendsto_pi_nhds,cbSmooth_withSeminorms.tendsto_nhds]
      have hdist (v : CbSmoothProfile) (i : ℕ) :
          dist (dense_profile_jets v i) (dense_profile_jets u i) = cbSmoothSeminorm i (v-u) := by
        exact (dist_eq_norm (dense_profile_jets v i) (dense_profile_jets u i)).trans
          (dense_profile_jets_norm_sub v u i)
      simp only [Metric.tendsto_nhds,hdist,id,cbSmoothSeminormFamily]
    exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)
  · intro u v huv
    have h := dense_profile_jets_norm_sub u v 0
    rw [huv] at h
    have hz : dense_profile_jets v 0-dense_profile_jets v 0 =
        (0 : BoundedContinuousFunction Phase (DenseJet 0)) := by
      ext x w
      change iteratedFDeriv ℝ 0 (v:Phase→ℝ) x w - iteratedFDeriv ℝ 0 (v:Phase→ℝ) x w = 0
      exact sub_self _
    rw [hz,BoundedContinuousFunction.norm_def,dist_self] at h
    exact sub_eq_zero.mp (cbSmoothSeminorm_zero_eq_imp_eq_zero _ h.symm)

end RieszChaos
