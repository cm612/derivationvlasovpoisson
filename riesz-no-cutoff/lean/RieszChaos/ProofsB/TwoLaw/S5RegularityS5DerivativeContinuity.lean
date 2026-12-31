module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.Regularity.S5DerivativeContinuity
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential
public import RieszChaos.ProofsB.TwoLaw.S5RegularityS5FieldJets

/-! Version for two laws of
`RieszChaos.ProofsB.S5.Regularity.S5DerivativeContinuity`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

open RieszChaos.ProofsB

lemma joint_continuous_iteratedFDeriv_rieszField_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPath α T f) :
    ∀ k : ℕ, 1 ≤ k → ContinuousOn
      (fun p : ℝ × Pos => iteratedFDeriv ℝ k (fun y : Pos => rieszField α f p.1 y) p.2)
      (profileTimeInterval T ×ˢ Set.univ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      have hcont : ContinuousOn (fun p : ℝ × Pos => rieszFieldDeriv α f p.1 p.2)
          (profileTimeInterval T ×ˢ Set.univ) :=
        rieszFieldDeriv_continuousOn_gen (f := f) hα (hf)
      have hcont' : ContinuousOn (fun p : ℝ × Pos =>
          (continuousMultilinearCurryFin1 ℝ Pos Pos).symm (rieszFieldDeriv α f p.1 p.2))
          (profileTimeInterval T ×ˢ Set.univ) :=
        (continuousMultilinearCurryFin1 ℝ Pos Pos).symm.continuous.comp_continuousOn hcont
      refine hcont'.congr ?_
      intro p hp
      have hderiv : fderiv ℝ (fun y : Pos => rieszField α f p.1 y) p.2 =
          rieszFieldDeriv α f p.1 p.2 :=
        (rieszField_hasFDerivAt_gen hα (hf) hp.1 p.2).fderiv
      change iteratedFDeriv ℝ 1 (fun y : Pos => rieszField α f p.1 y) p.2 =
        (continuousMultilinearCurryFin1 ℝ Pos Pos).symm (rieszFieldDeriv α f p.1 p.2)
      rw [← hderiv]
      ext m
      simp [iteratedFDeriv_one_apply]
    · have hkpos : 1 ≤ k := by omega
      let Wk := ContinuousMultilinearMap ℝ (fun _ : Fin k => Pos) Pos
      let G : ℝ → Pos → Wk := fun t x =>
        iteratedFDeriv ℝ k (fun y : Pos => rieszField α f t y) x
      have hc : ContinuousOn (fun p : ℝ × Pos => G p.1 p.2)
          (profileTimeInterval T ×ˢ Set.univ) := ih hkpos
      have hd : ∀ t ∈ profileTimeInterval T, Differentiable ℝ (G t) := by
        intro t ht
        have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
            (fun y : Pos => rieszField α f t y) :=
          contDiff_rieszField_gen hα hf ht (k + 1)
        exact hcd.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)
      obtain ⟨K2, hK20, hK2⟩ := exists_rieszFieldIter_bound_gen hα hf (k + 2)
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
          contDiff_rieszField_gen hα hf ht (k + 2)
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

end RieszChaos
