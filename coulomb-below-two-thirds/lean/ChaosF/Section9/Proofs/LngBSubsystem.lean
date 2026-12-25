module

public import ChaosF.Section9.Proofs.LngBForce

/-! # Part F, Section 9: the physical equations restricted to a group (L10032–10049) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open Set

/-- The acceleration contributed by the labels outside the selected subsystem. -/
noncomputable def lngB_exterior {N : ℕ} (D : Block N) (S : Finset (Fin N)) (u : ℝ) (i : Fin N) : Pos :=
  charge N • ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
    coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)

theorem lngB_subsystem {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (S : Finset (Fin N)) {t : ℝ} (ht : t ∈ Icc 0 D.tf) :
    Sparse.IsSystem D.ζ D.ε S 0 t D.γ (lngB_exterior D S) := by
  have hsub : Icc 0 t ⊆ Icc 0 D.tf := Icc_subset_Icc_right ht.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu i _ j _ hne
    exact hD.system.distinct u (hsub hu) i (Finset.mem_univ _) j (Finset.mem_univ _) hne
  · intro i _ u hu
    exact (hD.system.position i (Finset.mem_univ _) u (hsub hu)).mono hsub
  · intro i hi u hu
    let K := fun j => coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => j ∈ S) K
    have hinside : (Finset.univ.erase i).filter (fun j => j ∈ S) = S.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    have houtside : (Finset.univ.erase i).filter (fun j => j ∉ S) =
        Finset.univ.filter (fun j => j ∉ S) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨And.right, fun hj => ⟨by rintro rfl; exact hj hi, hj⟩⟩
    rw [hinside, houtside] at hsplit
    have hvel := (hD.system.velocity i (Finset.mem_univ _) u (hsub hu)).mono hsub
    simp only [add_zero] at hvel
    change HasDerivWithinAt (fun v => (D.γ v i).2)
      (charge N • ∑ j ∈ Finset.univ.erase i, K j) (Icc 0 t) u at hvel
    rw [← hsplit, smul_add] at hvel
    exact hvel
  · intro i hi
    unfold lngB_exterior
    refine ((continuousOn_finsetSum _ fun j hj => ?_).const_smul (charge N)).mono hsub
    have hjS := (Finset.mem_filter.1 hj).2
    exact lngB_force_cont D hD hN i j (fun hij => hjS (hij ▸ hi))

lemma lngB_ext_point {N : ℕ} (D : Block N) (S : Finset (Fin N)) (v : ℝ)
    (i : Fin N) (_hi : i ∈ S) :
    ‖lngB_exterior D S v i‖ ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ S), D.F v i j := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  rw [lngB_exterior, Finset.smul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg hq]
  exact le_rfl

#print axioms lngB_subsystem
#print axioms lngB_ext_point

end ChaosF.Proofs
