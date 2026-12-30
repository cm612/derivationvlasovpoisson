module

public import RieszChaos.ProofsB.S4.S4Defs
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The scaled relative endpoint map for disjoint blocks

A block varies only its second mark. Holding the other inputs fixed reduces the
diagonal slice to the scaled one-particle family from S5, translated by the
first endpoint. This uses exact omission in the recursive prediction.
-/

@[expose] public section

namespace RieszChaos.ProofsB

def sgaLeft {N : ℕ} : SignBlock N → Fin N
  | .pair i _ _ => i
  | .triple i _ _ _ _ _ _ => i

def sgaRight {N : ℕ} : SignBlock N → Fin N
  | .pair _ j _ => j
  | .triple _ j _ _ _ _ _ => j

theorem sgaLeft_mem {N : ℕ} (B : SignBlock N) : sgaLeft B ∈ B.indices := by
  cases B <;> simp [sgaLeft, SignBlock.indices]

theorem sgaRight_mem {N : ℕ} (B : SignBlock N) : sgaRight B ∈ B.indices := by
  cases B <;> simp [sgaRight, SignBlock.indices]

theorem sgaLeft_ne_right {N : ℕ} (B : SignBlock N) : sgaLeft B ≠ sgaRight B := by
  cases B <;> assumption

theorem sgaRight_injective {N r : ℕ} {blocks : Fin r → SignBlock N}
    (hdisj : SignBlocksDisjoint blocks) : Function.Injective (sgaRight ∘ blocks) := by
  intro e f hef
  by_contra hne
  change sgaRight (blocks e) = sgaRight (blocks f) at hef
  exact Finset.disjoint_left.mp (hdisj hne) (sgaRight_mem (blocks e))
    (by simpa only [hef] using sgaRight_mem (blocks f))

theorem sgaLeft_ne_right_of_disjoint {N r : ℕ} {blocks : Fin r → SignBlock N}
    (hdisj : SignBlocksDisjoint blocks) (e f : Fin r) :
    sgaLeft (blocks e) ≠ sgaRight (blocks f) := by
  by_cases h : e = f
  · subst f
    exact sgaLeft_ne_right (blocks e)
  · intro hef
    exact Finset.disjoint_left.mp (hdisj h) (sgaLeft_mem (blocks e))
      (by simpa only [hef] using sgaRight_mem (blocks f))

section
variable {N r : ℕ} (row : ScalesRow) (blocks : Fin r → SignBlock N)

/-- Insert the unscaled right marks into the background configuration. -/
noncomputable def sgaConfig (Z : Config N) (w : Fin r → Phase) : Config N :=
  Function.extend (sgaRight ∘ blocks)
    (fun e => unscalePhase (signBPrime row N) (signH row N) (w e)) Z

theorem sgaConfig_right (hdisj : SignBlocksDisjoint blocks)
    (Z : Config N) (w : Fin r → Phase) (e : Fin r) :
    sgaConfig row blocks Z w (sgaRight (blocks e)) =
      unscalePhase (signBPrime row N) (signH row N) (w e) :=
  (sgaRight_injective hdisj).extend_apply _ _ e

theorem sgaConfig_left (hdisj : SignBlocksDisjoint blocks)
    (Z : Config N) (w : Fin r → Phase) (e : Fin r) :
    sgaConfig row blocks Z w (sgaLeft (blocks e)) = Z (sgaLeft (blocks e)) :=
  Function.extend_apply' _ _ _ (fun ⟨f, hf⟩ =>
    sgaLeft_ne_right_of_disjoint hdisj e f hf.symm)

theorem sgaConfig_update (hdisj : SignBlocksDisjoint blocks)
    (Z : Config N) (w : Fin r → Phase) (e : Fin r) (z : Phase) :
    sgaConfig row blocks Z (Function.update w e z) =
      Function.update (sgaConfig row blocks Z w) (sgaRight (blocks e))
        (unscalePhase (signBPrime row N) (signH row N) z) := by
  funext k
  by_cases hk : ∃ f, sgaRight (blocks f) = k
  · obtain ⟨f, rfl⟩ := hk
    by_cases hfe : f = e
    · subst f
      simp [sgaConfig_right row blocks hdisj]
    · have hj : sgaRight (blocks f) ≠ sgaRight (blocks e) :=
        fun h => hfe (sgaRight_injective hdisj h)
      simp [sgaConfig_right row blocks hdisj, Function.update_of_ne hfe,
        Function.update_of_ne hj]
  · have hke : k ≠ sgaRight (blocks e) := fun he => hk ⟨e, he.symm⟩
    simpa only [sgaConfig, Function.update_of_ne hke] using
      (Function.extend_apply' (f := sgaRight ∘ blocks)
        (fun f => unscalePhase (signBPrime row N) (signH row N)
          (Function.update w e z f)) Z k hk).trans
      (Function.extend_apply' (f := sgaRight ∘ blocks)
        (fun f => unscalePhase (signBPrime row N) (signH row N) (w f)) Z k hk).symm

end

/-- Relative predicted endpoints in scaled phase coordinates. -/
noncomputable def sgaEndpoint {N r : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ)
    (blocks : Fin r → SignBlock N) (u : Fin r → ℝ) (Z : Config N)
    (w : Fin r → Phase) : Fin r → Phase := fun e =>
  let i := sgaLeft (blocks e)
  let j := sgaRight (blocks e)
  let W := sgaConfig row blocks Z w
  scalePhase (signBPrime row N) (signH row N)
    (predictedPath α χ row Φ n s N i j j (u e) W -
      predictedPath α χ row Φ n s N i j i (u e) W)

section
variable {N r : ℕ} {α s : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
  {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {blocks : Fin r → SignBlock N}
  {u : Fin r → ℝ} {Z : Config N} {w : Fin r → Phase}

theorem sgaEndpoint_diagonal_slice (hdisj : SignBlocksDisjoint blocks)
    (e : Fin r) (z : Phase) :
    let i := sgaLeft (blocks e)
    let j := sgaRight (blocks e)
    let W := sgaConfig row blocks Z w
    sgaEndpoint α χ row Φ n s blocks u Z (Function.update w e z) e =
      scaledPath (signBPrime row N) (signH row N)
        (fun u z => testedPath α χ row Φ n s N i j j n u (Function.update W j z)) (u e) z -
      scalePhase (signBPrime row N) (signH row N)
        (predictedPath α χ row Φ n s N i j i (u e) W) := by
  dsimp only
  unfold sgaEndpoint
  dsimp only
  rw [sgaConfig_update row blocks hdisj, scalePhase_sub]
  have hij := sgaLeft_ne_right (blocks e)
  rw [predictedPath_left_omission (α := α) (χ := χ) (Φ := Φ) (n := n) (s := s) row hij
    (Z := Function.update (sgaConfig row blocks Z w) (sgaRight (blocks e))
      (unscalePhase (signBPrime row N) (signH row N) z))
    (Z' := sgaConfig row blocks Z w)
    (fun k hk => Function.update_of_ne hk _ _) (u e)]
  simp [predictedPath, hij, Ne.symm hij, scaledPath]

theorem sgaEndpoint_diagonal_slice_fderiv (hdisj : SignBlocksDisjoint blocks)
    (e : Fin r) :
    fderiv ℝ
      (fun z => sgaEndpoint α χ row Φ n s blocks u Z (Function.update w e z) e) (w e) =
    fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
      (fun v x => testedPath α χ row Φ n s N (sgaLeft (blocks e)) (sgaRight (blocks e))
        (sgaRight (blocks e)) n v (Function.update (sgaConfig row blocks Z w)
          (sgaRight (blocks e)) x)) (u e)) (w e) := by
  rw [show (fun z => sgaEndpoint α χ row Φ n s blocks u Z (Function.update w e z) e) =
      _ from funext (sgaEndpoint_diagonal_slice hdisj e)]
  exact fderiv_sub_const _

/-- Each block of the total differential is the derivative of its affine input
slice. In particular the diagonal slices compute the diagonal blocks of the
full Jacobian wherever the endpoint map is differentiable. -/
theorem sgaEndpoint_fderiv_block
    (hd : DifferentiableAt ℝ (sgaEndpoint α χ row Φ n s blocks u Z) w)
    (e f : Fin r) (v : Phase) :
    fderiv ℝ
        (fun z => sgaEndpoint α χ row Φ n s blocks u Z (Function.update w f z) e)
        (w f) v =
      fderiv ℝ (sgaEndpoint α χ row Φ n s blocks u Z) w (Pi.single f v) e := by
  have hw : Function.update w f (w f) = w := Function.update_eq_self f w
  have hF : HasFDerivAt (sgaEndpoint α χ row Φ n s blocks u Z)
      (fderiv ℝ (sgaEndpoint α χ row Φ n s blocks u Z) w)
      (Function.update w f (w f)) := by
    simpa only [hw] using hd.hasFDerivAt
  have hslice := ((ContinuousLinearMap.proj e).hasFDerivAt.comp _ hF).comp (w f)
    (hasFDerivAt_update w (i := f) (w f) (𝕜 := ℝ))
  have hv : (ContinuousLinearMap.pi
      (Pi.single f (ContinuousLinearMap.id ℝ Phase) : Fin r → Phase →L[ℝ] Phase)) v =
      Pi.single f v := by
    funext k
    by_cases hk : k = f
    · subst k; simp
    · simp [Pi.single_eq_of_ne hk]
  rw [← hv]
  exact congrArg (fun D : Phase →L[ℝ] Phase => D v) hslice.fderiv

theorem sgaEndpoint_zero_apply {T : ℝ} {f : ℝ → Phase → ℝ}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hs : s ∈ profileTimeInterval T)
    (hN : 1 ≤ N) (hdisj : SignBlocksDisjoint blocks) (e : Fin r) :
    sgaEndpoint α χ row Φ n s blocks (fun _ => 0) Z w e =
      w e - scalePhase (signBPrime row N) (signH row N) (Z (sgaLeft (blocks e))) := by
  unfold sgaEndpoint
  dsimp only
  rw [predictedPath_zero hΦ hs, predictedPath_zero hΦ hs, scalePhase_sub,
    sgaConfig_right row blocks hdisj, sgaConfig_left row blocks hdisj,
    scalePhase_unscalePhase (b := signBPrime row N) (h := signH row N)
      (lengthScale_pos row.bPrime hN).ne' (lengthScale_pos row.h hN).ne']

end

#print axioms sgaLeft_mem
#print axioms sgaRight_mem
#print axioms sgaLeft_ne_right
#print axioms sgaRight_injective
#print axioms sgaLeft_ne_right_of_disjoint
#print axioms sgaConfig_right
#print axioms sgaConfig_left
#print axioms sgaConfig_update
#print axioms sgaEndpoint_diagonal_slice
#print axioms sgaEndpoint_diagonal_slice_fderiv
#print axioms sgaEndpoint_fderiv_block
#print axioms sgaEndpoint_zero_apply

end RieszChaos.ProofsB
