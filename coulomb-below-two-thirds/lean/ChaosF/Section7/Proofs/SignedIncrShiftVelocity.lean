module

public import ChaosF.Section7.Proofs.SignedIncrPrimitiveDerivative
public import ChaosF.Section7.Proofs.SignedShiftRegular

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- The continuous extension of a summand of the suffix force
difference, with the impulse frozen at the coarse marks. -/
noncomputable def signedShiftForceExt {N : ℕ} (F : Pred) (L : Restart N)
    (Z : Config N) (w : Fin N → Phase) (i k : Fin N) (t : ℝ) : Pos :=
  let x := (predPathExt F L.I.a Z i t-predPathExt F L.I.a Z k t).1
  F.KR (x+signedUext F L Z w i t-signedUext F L Z w k t)-F.KR x

theorem signed_shift_force_ext_continuous {N : ℕ} (F : Pred) (L : Restart N)
    {pad Cf cf : ℝ} {Bs : ℕ → ℝ} (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs)
    (Z : Config N) (w : Fin N → Phase) (i k : Fin N) :
    Continuous (signedShiftForceExt F L Z w i k) := by
  let x (t : ℝ) := (predPathExt F L.I.a Z i t-predPathExt F L.I.a Z k t).1
  have hX : Continuous x := by
    exact (((predPathExt_continuous F h i).sub (predPathExt_continuous F h k)).fst).comp
      ((continuous_const (y := Z)).prodMk continuous_id)
  have hU (j : Fin N) : Continuous (signedUext F L Z w j) :=
    (signedUext_continuous F L h j).comp ((continuous_const (y := (Z,w))).prodMk continuous_id)
  exact (hF.trunc.smooth.continuous.comp ((hX.add (hU i)).sub (hU k))).sub
    (hF.trunc.smooth.continuous.comp hX)

/-- The velocity of the regular extended suffix shift is the
unweighted integral of the same force difference. -/
theorem signed_shift_ext_deriv {N : ℕ} (F : Pred) (L : Restart N)
    {pad Cf cf : ℝ} {Bs : ℕ → ℝ} (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs)
    (Z : Config N) (w : Fin N → Phase) (i j : Fin N) (t : ℝ) :
    HasDerivAt (signedShiftExt F L Z w i j)
      (charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
        ∫ u in L.I.b..t,signedShiftForceExt F L Z w i k u) t := by
  let A (k : Fin N) (q : ℝ) := ∫ u in L.I.b..q,(q-u) • signedShiftForceExt F L Z w i k u
  let A' (k : Fin N) := ∫ u in L.I.b..t,signedShiftForceExt F L Z w i k u
  have hd : ∀ k ∈ (Finset.univ.erase i).erase j, HasDerivAt (A k) (A' k) t := by
    intro k _
    exact signed_incr_weighted_primitive_deriv (signed_shift_force_ext_continuous F L h hF Z w i k) L.I.b t
  change HasDerivAt (fun q => charge N • ∑ k ∈ (Finset.univ.erase i).erase j, A k q)
    (charge N • ∑ k ∈ (Finset.univ.erase i).erase j, A' k) t
  exact (HasDerivAt.fun_sum hd).const_smul (charge N)

end ChaosF.S7
