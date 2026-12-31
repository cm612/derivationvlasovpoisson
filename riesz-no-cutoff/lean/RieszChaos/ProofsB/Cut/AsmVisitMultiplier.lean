module

public import RieszChaos.ProofsB.Cut.AsmVisitReference

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- The normalized reference derivative written as a function of the two
edge marks, as required by the E5 triple statistic. -/
noncomputable def cut_asm_visit_multiplier (D : CutTrial) (N : ℕ) (s : ℝ)
    (z w : Phase) :=
  signm D.row N * fderiv ℝ (fun p : Phase × Phase => switchC D.χ D.row N p.1 p.2) (z,w)
    ((velocity z,rieszField D.α D.g s (position z)),(velocity w,rieszField D.α D.g s (position w)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem cut_asm_visit_multiplier_eq (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (s : ℝ)
    (i k : Fin N) (Z : Config N) :
    cut_asm_visit_multiplier D N s (Z i) (Z k) =
      signm D.row N * fderiv ℝ (fun X : Config N => switchC D.χ D.row N (X i) (X k)) Z
        (cut_asm_reference D s Z) := by
  let F (p : Phase × Phase) := switchC D.χ D.row N p.1 p.2
  let P := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k)
  have hF : Differentiable ℝ F := (swi_C_contDiff D.hχ D.row hN).differentiable (by norm_num)
  letI : ContinuousSMul ℝ Pos := inferInstance
  letI : ContinuousSMul ℝ Phase := Prod.continuousSMul
  letI : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  have hD := (hF (P Z)).hasFDerivAt.comp Z (P.hasFDerivAt (x := Z))
  change signm D.row N * fderiv ℝ F (P Z) (P (cut_asm_reference D s Z)) =
    signm D.row N * fderiv ℝ (F ∘ P) Z (cut_asm_reference D s Z)
  rw [hD.fderiv]
  rfl

theorem cut_asm_visit_multiplier_cont (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T) :
    Continuous (Function.uncurry (cut_asm_visit_multiplier D N s)) := by
  have hcts : ContinuousOn (fun x : Pos => rieszField D.α D.g s x) univ :=
    (cut_path_field_continuous hg D.flow).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : Pos => (s,x))).continuousOn
      (fun x _ => ⟨hs,mem_univ x⟩)
  let V (z : Phase) := (velocity z,rieszField D.α D.g s (position z))
  have hV : Continuous V := continuous_snd.prodMk ((continuousOn_univ.mp hcts).comp continuous_fst)
  have hd : Continuous (fderiv ℝ (fun p : Phase × Phase => switchC D.χ D.row N p.1 p.2)) :=
    (swi_C_contDiff D.hχ D.row hN).continuous_fderiv (by norm_num)
  have happly : Continuous (fun p : ((Phase × Phase) →L[ℝ] ℝ) × (Phase × Phase) => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  exact continuous_const.mul (happly.comp (hd.prodMk
    ((hV.comp continuous_fst).prodMk (hV.comp continuous_snd))))

/-- A phase-pair version of the normalized reference bound. -/
theorem cut_asm_visit_multiplier_bound (D : CutTrial) (hg : SgcPath D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      ∀ z w : Phase, |cut_asm_visit_multiplier D N s z w| ≤
        C*switchS D.row N z w*(1+‖velocity z-velocity w‖) := by
  obtain ⟨C,hC,H⟩ := cut_asm_ref_switch_edge D hg
  refine ⟨C,hC,?_⟩
  intro N hN s hs z w
  let i : Fin N := ⟨0,by omega⟩
  let k : Fin N := ⟨1,by omega⟩
  have hik : k ≠ i := by
    intro heq
    have := congrArg Fin.val heq
    simp [i,k] at this
  let Z (j : Fin N) := if j = i then z else w
  have hZi : Z i = z := if_pos rfl
  have hZk : Z k = w := if_neg hik
  have hN₀ : 1 ≤ N := by omega
  have h := H N hN₀ s hs i k Z
  rw [← hZi,← hZk,cut_asm_visit_multiplier_eq D hN₀ s i k Z,abs_mul,
    abs_of_nonneg (swi_m_pos D.row hN₀).le]
  exact h

end RieszChaos.ProofsB
