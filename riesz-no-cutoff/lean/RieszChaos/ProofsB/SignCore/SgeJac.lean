module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import RieszChaos.ProofsB.S6.Piola

/-! # Coordinate derivatives of the block endpoint map -/

@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def sgeJac (Y : (ι × κ → ℝ) → (ι × κ → ℝ)) (x : ι × κ → ℝ) :
    Matrix (ι × κ) (ι × κ) ℝ :=
  fun i j => sgqPd j (fun y => Y y i) x

theorem sge_pd_symm {g : (ι × κ → ℝ) → ℝ} {x : ι × κ → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (i j : ι × κ) :
    sgqPd i (sgqPd j g) x = sgqPd j (sgqPd i g) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let ev (c : ι × κ) : ((ι × κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply (𝕜 := ℝ) (E' := ι × κ → ℝ) (Fₗ' := ℝ) (Pi.single c 1)
  have he (c : ι × κ) : fderiv ℝ (sgqPd c g) x =
      (ev c).comp (fderiv ℝ (fderiv ℝ g) x) :=
    ((ev c).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  unfold sgqPd at he ⊢
  rw [he j, he i]
  exact hg.isSymmSndFDerivAt (by norm_num) (Pi.single i 1) (Pi.single j 1)

theorem sge_jac_symm {Y : (ι × κ → ℝ) → (ι × κ → ℝ)} {U : Set (ι × κ → ℝ)}
    (hU : IsOpen U) (hY : ContDiffOn ℝ ∞ Y U)
    {x : ι × κ → ℝ} (hx : x ∈ U) (i j c : ι × κ) :
    sgqPd c (fun y => sgeJac Y y i j) x = sgqPd j (fun y => sgeJac Y y i c) x := by
  have h : ContDiffAt ℝ 2 Y x :=
    (hY.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  exact sge_pd_symm (g := fun y => Y y i)
    ((ContinuousLinearMap.proj i : (ι × κ → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp x h) c j

#print axioms sge_pd_symm
#print axioms sge_jac_symm

end RieszChaos.ProofsB
