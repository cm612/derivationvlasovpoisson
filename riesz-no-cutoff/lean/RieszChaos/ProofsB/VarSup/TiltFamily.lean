module

public import RieszChaos.ProofsB.VarSup.ActiveLine
public import RieszChaos.ProofsB.VarSup.TiltScore
public import RieszChaos.ProofsB.VarSup.ScoreDensity
public import RieszChaos.ProofsB.VarSup.ScoreMajorant

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

set_option maxHeartbeats 150000 in
/-- The regular family with an exponential initial tilt has the centred
initial scores required by the active family. -/
theorem varSup_tilt_family {α κ L H E S c F D a : ℝ} {d : VarSupDirections} {m : ℕ}
    {g : ParameterSpace (varSupDim m) → ℝ → Phase → ℝ}
    (phys : ∀ η ∈ doubledParameterBox (2*a) _, VarSupPhysical α κ L H E S c F d (g η))
    (vel : ∀ t ∈ profileTimeInterval κ, ∀ z, ContinuousOn
      (fun η => velocityScore (g η) t z) (doubledParameterBox (2*a) _))
    (jets : ∀ t ∈ profileTimeInterval κ, VarSupLogJets (fun η => g η t) (2*a) (D*(m:ℝ)^9))
    (ha : 0 < a) (hD : 0 ≤ D) (hH : 0 ≤ H) (hS : 0 ≤ S) (hκ : 0 < κ+1)
    (b : Phase → ℝ)
    (he : ∀ η ∈ doubledParameterBox (2*a) _,
      g η 0 = varSupDatum d.L (fun z => b z + ∑ i, η i * varSupBumpAt m (varSupSite m i) z)) :
    VarSupActiveFamily α κ L H E S c F D d m a g := by
  have ht : (0 : ℝ) ∈ profileTimeInterval κ := ⟨le_rfl, hκ.le⟩
  have hz : ∀ η ∈ doubledParameterBox a (varSupDim m), ∀ i,
      Integrable (fun w => g η 0 w * fisherScore (fun ξ => g ξ 0) a η w i) ∧
        (∫ w, g η 0 w * fisherScore (fun ξ => g ξ 0) a η w i) = 0 := by
    intro η hη i
    obtain ⟨r, q, u, hline, hq, hu⟩ := varSup_regular_line phys vel jets ha hD hH hS hη i
    have hparam : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hline.hr, hline.hr⟩
    simpa only [hq, hu 0 ht] using
      varSup_density_zero hline hparam ht varSup_envelope_integrable
  refine ⟨phys, vel, jets, fun η hη i z => ?_⟩
  exact varSup_tilt_score ha (by positivity) (jets 0 ht)
    (fun ξ hξ => (phys ξ hξ).density 0 ht) hz b
    (fun j => varSupBumpAt m (varSupSite m j)) he η hη i z

end RieszChaos.ProofsB
