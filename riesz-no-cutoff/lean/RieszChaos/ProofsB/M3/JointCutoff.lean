module

public import RieszChaos.ProofsB.MicTrunc

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The N9 choice between a joint cutoff and separate cutoffs. -/
noncomputable def mthree_cutoff {N : ℕ} (a b lam : ℝ)
    (P Z : ConfigObservable N) : ConfigObservable N :=
  if a ≤ b then micTruncObs micLambda lam (fun t X => P t X + Z t X)
  else fun t X => micTruncObs micLambda lam P t X + micTruncObs micLambda lam Z t X

theorem mthree_trunc_smooth {T : ℝ} {N : ℕ} {P : ConfigObservable N}
    (lam : ℝ) (hp : ContDiffOn ℝ 1 (Function.uncurry P)
      (profileTimeInterval T ×ˢ (univ : Set (Config N)))) :
    ContDiffOn ℝ 1 (Function.uncurry (micTruncObs micLambda lam P))
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) := by
  have hm : ContDiff ℝ 1 micLambda := micLambda_contDiff.of_le (by simp)
  have h : ContDiff ℝ 1 (micTrunc micLambda lam) :=
    contDiff_const.mul (hm.comp (contDiff_id.div_const lam))
  exact h.comp_contDiffOn hp

theorem mthree_cutoff_smooth {T : ℝ} {N : ℕ} {P Z : ConfigObservable N}
    (a b lam : ℝ) (hp : ContDiffOn ℝ 1 (Function.uncurry P)
      (profileTimeInterval T ×ˢ (univ : Set (Config N))))
    (hz : ContDiffOn ℝ 1 (Function.uncurry Z)
      (profileTimeInterval T ×ˢ (univ : Set (Config N)))) :
    ContDiffOn ℝ 1 (Function.uncurry (mthree_cutoff a b lam P Z))
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) := by
  unfold mthree_cutoff
  split
  · exact mthree_trunc_smooth (P := fun t X => P t X + Z t X) lam (hp.add hz)
  · exact (mthree_trunc_smooth lam hp).add (mthree_trunc_smooth lam hz)

theorem mthree_cutoff_congr {s : ℝ} {N : ℕ} {P Z P' Z' : ConfigObservable N}
    (a b lam : ℝ) (hp : P s = P' s) (hz : Z s = Z' s) :
    mthree_cutoff a b lam P Z s = mthree_cutoff a b lam P' Z' s := by
  funext X
  unfold mthree_cutoff
  split <;> simp only [micTruncObs, hp, hz]

end RieszChaos.ProofsB
