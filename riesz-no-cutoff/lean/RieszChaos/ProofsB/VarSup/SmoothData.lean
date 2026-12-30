module

public import RieszChaos.ProofsB.VarSup.SmoothScale
public import RieszChaos.ProofsB.VarSup.SmoothBumps
public import RieszChaos.ProofsB.VarSup.BlockLaw

/-! # Smooth data on the infinite product of dyadic meshes -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

noncomputable def varSupEll (j : ℕ) := varSupDim (2^j)

abbrev VarSupParams := VarSupParameters varSupEll

noncomputable def varSupMesh (j : ℕ) (i : Fin (varSupEll j)) : Phase → ℝ :=
  varSupBumpAt (2^j) (varSupSite (2^j) i)

noncomputable def varSupLayer (p : VarSupParams) (j : ℕ) (z : Phase) : ℝ :=
  ∑ i, p j i * varSupMesh j i z

noncomputable def varSupSeries (p : VarSupParams) (z : Phase) : ℝ :=
  ∑' j, varSupLayer p j z

noncomputable def varSupBackground (p : VarSupParams) (j : ℕ) : Phase → ℝ :=
  varSupSeries (Function.update p j 0)

noncomputable def varSupTilt (L : ℝ) (b : Phase → ℝ) (z : Phase) : ℝ :=
  Real.exp (-japaneseBracket z + Real.sin (L*(velocity z) 0) + b z)

noncomputable def varSupDatum (L : ℝ) (b : Phase → ℝ) (z : Phase) : ℝ :=
  varSupTilt L b z / ∫ w, varSupTilt L b w

theorem varSup_mesh_smooth (j : ℕ) (i : Fin (varSupEll j)) :
    ContDiff ℝ (⊤ : ℕ∞) (varSupMesh j i) :=
  varSup_bump_contDiff _ _

end RieszChaos.ProofsB
