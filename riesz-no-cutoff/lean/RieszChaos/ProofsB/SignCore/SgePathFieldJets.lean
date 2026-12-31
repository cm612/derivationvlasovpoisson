module

public import RieszChaos.ProofsB.S5.Regularity.S5DerivativeContinuity
public import RieszChaos.ProofsB.ZeroSub.ZsbField
public import RieszChaos.ProofsB.Cut.PathField

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB

/-- The spatial jets of the field of the path profile are jointly continuous.
The zero-order case comes from the characteristic and each next order
uses the uniform Schwartz bound two orders higher. -/
theorem sge_path_field_jets {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f) :
    ∀ k : ℕ, ContinuousOn
      (fun p : ℝ × Pos => iteratedFDeriv ℝ k (fun y : Pos => rieszField α f p.1 y) p.2)
      (profileTimeInterval T ×ˢ Set.univ) := by
  intro k
  induction k with
  | zero =>
      have hc := (continuousMultilinearCurryFin0 ℝ Pos Pos).symm.continuous.comp_continuousOn
        (cut_path_field_continuous hf flow)
      exact hc.congr (fun p _ => by simp [iteratedFDeriv_zero_eq_comp, Function.comp_apply])
  | succ k ih =>
    let Wk := ContinuousMultilinearMap ℝ (fun _ : Fin k => Pos) Pos
    let G : ℝ → Pos → Wk := fun t x =>
      iteratedFDeriv ℝ k (fun y : Pos => rieszField α f t y) x
    have hc : ContinuousOn (fun p : ℝ × Pos => G p.1 p.2)
        (profileTimeInterval T ×ˢ Set.univ) := ih
    have hd : ∀ t ∈ profileTimeInterval T, Differentiable ℝ (G t) := by
      intro t ht
      have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
          (fun y : Pos => rieszField α f t y) :=
        zsb_contDiff_rieszField hα hf.schwartz ht (k + 1)
      exact hcd.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
    obtain ⟨K2, hK20, hK2⟩ := zsb_exists_rieszFieldIter_bound hα hf.schwartz (k + 2)
    have hH : ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
        ‖fderiv ℝ (G t) x - fderiv ℝ (G t) y‖ ≤ K2 * ‖x - y‖ ^ (1 : ℝ) := by
      intro t ht x y
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Pos) Pos
      have hfdx : fderiv ℝ (G t) x =
          e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) x) := by
        have h := fderiv_iteratedFDeriv (𝕜 := ℝ) (f := fun z : Pos => rieszField α f t z) (n := k)
        exact congrFun h x
      have hfdy : fderiv ℝ (G t) y =
          e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) y) := by
        have h := fderiv_iteratedFDeriv (𝕜 := ℝ) (f := fun z : Pos => rieszField α f t z) (n := k)
        exact congrFun h y
      rw [hfdx, hfdy]
      have hsub : e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) x) -
          e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) y) =
          e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) x -
            iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f t z) y) :=
        (e.map_sub _ _).symm
      rw [hsub, e.norm_map]
      have hcd2 : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞)
          (fun z : Pos => rieszField α f t z) :=
        zsb_contDiff_rieszField hα hf.schwartz ht (k + 2)
      let e' := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) => Pos) Pos
      let F : Pos → ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Pos) Pos :=
        fun z => iteratedFDeriv ℝ (k + 1) (fun w : Pos => rieszField α f t w) z
      have hFdiff : ∀ z ∈ (Set.univ : Set Pos), DifferentiableAt ℝ F z := by
        intro z _
        exact (hcd2.differentiable_iteratedFDeriv (m := k + 1)
          (by exact_mod_cast Nat.lt_succ_self (k + 1))).differentiableAt
      have hFbound : ∀ z ∈ (Set.univ : Set Pos), ‖fderiv ℝ F z‖ ≤ K2 := by
        intro z _
        have hder := fderiv_iteratedFDeriv (𝕜 := ℝ)
          (f := fun w : Pos => rieszField α f t w) (n := k + 1)
        have hval : fderiv ℝ F z =
            e' (iteratedFDeriv ℝ (k + 2) (fun w : Pos => rieszField α f t w) z) :=
          congrFun hder z
        rw [hval, e'.norm_map]
        exact hK2 t ht z
      have hlip := (convex_univ : Convex ℝ (Set.univ : Set Pos)).norm_image_sub_le_of_norm_fderiv_le
        hFdiff hFbound (Set.mem_univ x) (Set.mem_univ y)
      have hnorm : ‖F y - F x‖ ≤ K2 * ‖y - x‖ := hlip
      have hswap : ‖F x - F y‖ = ‖F y - F x‖ := by rw [norm_sub_rev]
      have hxy : ‖y - x‖ = ‖x - y‖ := by rw [norm_sub_rev]
      rw [Real.rpow_one]
      simpa [F, Wk, hswap, hxy] using hnorm
    have hcontder := continuousOn_fderiv_of_holder (G := G) (a := 0) (b := T + 1)
      (H := K2) (γ := 1) one_pos hc hd hH
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Pos) Pos
    have hcont' : ContinuousOn (fun p : ℝ × Pos => e.symm (fderiv ℝ (G p.1) p.2))
        (profileTimeInterval T ×ˢ Set.univ) :=
      e.symm.continuous.comp_continuousOn hcontder
    refine hcont'.congr ?_
    intro p hp
    have hfd : fderiv ℝ (G p.1) p.2 =
        e (iteratedFDeriv ℝ (k + 1) (fun z : Pos => rieszField α f p.1 z) p.2) := by
      have h := fderiv_iteratedFDeriv (𝕜 := ℝ)
        (f := fun z : Pos => rieszField α f p.1 z) (n := k)
      exact congrFun h p.2
    change iteratedFDeriv ℝ (k + 1) (fun y : Pos => rieszField α f p.1 y) p.2 =
      e.symm (fderiv ℝ (G p.1) p.2)
    rw [hfd]
    exact (e.symm_apply_apply _).symm


#print axioms sge_path_field_jets

end RieszChaos.ProofsB
