module
public import RieszChaos.ProofsB.SignCore.SgePathCharacteristic
public import RieszChaos.ProofsB.SignCore.SgePathCoordinates

@[expose] public section
open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The scaled independent path on all marks inherits time continuity of each
mark derivative by the linear change of coordinates. -/
theorem sge_path_independent_time {N J : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {row : ScalesRow}
    (hreg : CharacteristicHigherRegularity α T f Φ J)
    (htime : let S := profileTimeInterval T ×ˢ profileTimeInterval T
      ∀ k ≤ J, Continuous (fun p : S × Phase =>
        iteratedFDeriv ℝ k (Φ p.1.1.1 p.1.1.2) p.2))
    (p : Fin N) {s : ℝ} (hs : s ∈ Icc 0 T) (hh : signH row N ≤ 1)
    (k : ℕ) (hk : k ≤ J) (x : Config N) :
    ContinuousOn (fun r => iteratedFDeriv ℝ k
      (sgePathCoordinates row (fun u Z => independentPath Φ s u (Z p)) r) x)
      (Icc 0 (signH row N)) := by
  let b := signBPrime row N
  let h := signH row N
  let S := profileTimeInterval T ×ˢ profileTimeInterval T
  let U : Config N →L[ℝ] Phase := (unscalePhaseCLM b h).comp (ContinuousLinearMap.proj p)
  let O : Phase →L[ℝ] Phase := scalePhaseCLM b h
  let F : ℝ → Phase → Phase := fun r => Φ (s+r) s
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hr' : ∀ r ∈ Icc (0 : ℝ) h, s+r ∈ profileTimeInterval T := by
    intro r hr
    exact ⟨add_nonneg hs.1 hr.1, by linarith [hs.2, hr.2]⟩
  have hc : Continuous (fun r : Icc (0 : ℝ) h => (s+r.val,s)) :=
    (continuous_const.add continuous_subtypeVal).prodMk continuous_const
  have hmap : Continuous (fun r : Icc (0 : ℝ) h =>
      ((⟨(s+r.val,s),hr' r.val r.property,hs'⟩ : S), U x)) :=
    (hc.subtype_mk (fun r => ⟨hr' r.val r.property,hs'⟩)).prodMk continuous_const
  have hm : ContinuousOn (fun r => iteratedFDeriv ℝ k (F r) (U x)) (Icc 0 h) :=
    continuousOn_iff_continuous_restrict.mpr ((htime k hk).comp hmap)
  have hpre := (ContinuousMultilinearMap.compContinuousLinearMapL (F := Phase) (fun _ : Fin k => U)).continuous
  have hpost := O.continuous_postcomp_continuousMultilinearMap (E := fun _ : Fin k => Config N)
  refine (hpost.comp_continuousOn (hpre.comp_continuousOn hm)).congr ?_
  intro r hr
  have hcd : ContDiff ℝ (J : ℕ∞) (F r) := hreg.contDiff (s+r) (hr' r hr) s hs'
  have heq : sgePathCoordinates row (fun u Z => independentPath Φ s u (Z p)) r =
      O ∘ (F r ∘ U) := by
    funext z
    simp [sgePathCoordinates, independentPath, F, O, U, b, h, scalePhaseCLM_apply, unscalePhaseCLM_apply]
  have hk' : (k : WithTop ℕ∞) ≤ (J : WithTop ℕ∞) := by exact_mod_cast hk
  change iteratedFDeriv ℝ k
    (sgePathCoordinates row (fun u Z => independentPath Φ s u (Z p)) r) x =
    O.compContinuousMultilinearMap
      ((iteratedFDeriv ℝ k (F r) (U x)).compContinuousLinearMap (fun _ => U))
  rw [heq, O.iteratedFDeriv_comp_left (hcd.comp U.contDiff).contDiffAt hk',
    U.iteratedFDeriv_comp_right hcd x hk']

#print axioms sge_path_independent_time

end RieszChaos.ProofsB
