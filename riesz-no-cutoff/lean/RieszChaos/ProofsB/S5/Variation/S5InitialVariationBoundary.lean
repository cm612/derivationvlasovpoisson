module

public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationResults
public import RieszChaos.Setting.Linearised

/-!
# A boundary counterexample for the `u = 0` ambient derivative

`IsVlasovCharacteristicFamily` constrains the characteristic only on the
closed time strip `[0,T+1]`, so at the left endpoint `s = 0` the ambient
derivative in `deriv (fun r => Φ (s+r) s z) 0` need not exist.  We modify
free transport at negative times by a jump `e ≠ 0`: the resulting family is
still an `IsVlasovCharacteristicFamily` on `[0,T+1]`, its one-sided
derivative at `0` is the Vlasov field, but its ambient `deriv` at `0` is
Lean's junk value `0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- Free transport modified by a constant jump at negative times. -/
noncomputable def twistedFree (e : Phase) (t s : ℝ) (z : Phase) : Phase :=
  if t < 0 then freeCharacteristic t s z + e else freeCharacteristic t s z

lemma twistedFree_eq_free_of_nonneg {e : Phase} {t s : ℝ} {z : Phase} (ht : 0 ≤ t) :
    twistedFree e t s z = freeCharacteristic t s z := by
  simp [twistedFree, not_lt.mpr ht]

lemma twistedFree_isVlasovCharacteristicFamily (α T : ℝ) (e : Phase) (hT : 0 ≤ T) :
    IsVlasovCharacteristicFamily α T (fun _ _ => (0 : ℝ)) (twistedFree e) := by
  have hfree := freeCharacteristic_isVlasovCharacteristicFamily α T
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  refine
    { identity := ?_
      composition := ?_
      contDiffOn := ?_
      contDiffOn_backward := ?_
      deriv := ?_ }
  · intro s hs z
    rw [twistedFree_eq_free_of_nonneg hs.1]
    exact hfree.identity s hs z
  · intro t ht s hs r hr z
    rw [twistedFree_eq_free_of_nonneg ht.1]
    have hinner : twistedFree e s r z = freeCharacteristic s r z :=
      twistedFree_eq_free_of_nonneg hs.1
    rw [hinner]
    rw [hfree.composition t ht s hs r hr z]
    exact (twistedFree_eq_free_of_nonneg ht.1).symm
  · refine ContDiffOn.congr hfree.contDiffOn ?_
    intro p hp
    exact twistedFree_eq_free_of_nonneg hp.1.1
  · refine ContDiffOn.congr hfree.contDiffOn_backward ?_
    intro p _
    exact twistedFree_eq_free_of_nonneg (le_refl (0 : ℝ))
  · intro t ht s hs z
    have hder := hfree.deriv t ht s hs z
    have hval : twistedFree e t s z = freeCharacteristic t s z :=
      twistedFree_eq_free_of_nonneg ht.1
    have hder' : HasDerivWithinAt (fun r : ℝ => twistedFree e r s z)
        (vlasovField α (fun _ _ => (0 : ℝ)) t (freeCharacteristic t s z))
        (profileTimeInterval T) t :=
      hder.congr (f₁ := fun r : ℝ => twistedFree e r s z)
        (fun r hr => twistedFree_eq_free_of_nonneg hr.1)
        (twistedFree_eq_free_of_nonneg ht.1)
    rw [← hval] at hder'
    exact hder'

/-- At `s = 0`, the ambient derivative is the junk value `0` for a nonzero
jump, although the right derivative at `0` is the nonzero Vlasov field. -/
theorem exists_characteristicFamily_deriv_zero_ne_vlasovField :
    ∃ (Φ : ℝ → ℝ → Phase → Phase) (z : Phase),
      IsVlasovCharacteristicFamily 2 1 (fun _ _ => (0 : ℝ)) Φ ∧
        deriv (fun r : ℝ => Φ r 0 z) 0 = 0 ∧
        vlasovField 2 (fun _ _ => (0 : ℝ)) 0 z ≠ 0 := by
  classical
  let u : Pos := EuclideanSpace.single 0 (1 : ℝ)
  let z : Phase := ((0 : Pos), u)
  let e : Phase := (u, (0 : Pos))
  have hu : u ≠ 0 := by
    intro h
    have h1 : u 0 = (0 : Pos) 0 := by rw [h]
    simp [u] at h1
  have he : e ≠ 0 := by
    intro h
    have h1 : (e).1 = (0 : Phase).1 := by rw [h]
    simp [e, u] at h1
  refine ⟨twistedFree e, z, twistedFree_isVlasovCharacteristicFamily 2 1 e (by norm_num), ?_, ?_⟩
  · have hmem0 : (0 : ℝ) ∈ profileTimeInterval (1 : ℝ) := ⟨le_rfl, by norm_num⟩
    have hfree := freeCharacteristic_isVlasovCharacteristicFamily (2 : ℝ) (1 : ℝ)
    have hnotdiff : ¬ DifferentiableAt ℝ (fun r : ℝ => twistedFree e r 0 z) 0 := by
      intro hd
      have hcont : ContinuousAt (fun r : ℝ => twistedFree e r 0 z) 0 :=
        hd.continuousAt
      have hlim1 : Tendsto (fun r : ℝ => twistedFree e r 0 z)
          (𝓝[<] (0 : ℝ)) (𝓝 (twistedFree e 0 0 z)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hfreecont : ContinuousAt (fun r : ℝ => freeCharacteristic r 0 z + e) 0 := by
        have hc : Continuous (fun r : ℝ => freeCharacteristic r 0 z + e) := by
          unfold freeCharacteristic velocity
          fun_prop
        exact hc.continuousAt
      have hlim2 : Tendsto (fun r : ℝ => freeCharacteristic r 0 z + e)
          (𝓝[<] (0 : ℝ)) (𝓝 (freeCharacteristic 0 0 z + e)) :=
        hfreecont.tendsto.mono_left nhdsWithin_le_nhds
      have hagree : (fun r : ℝ => twistedFree e r 0 z) =ᶠ[𝓝[<] (0 : ℝ)]
          (fun r : ℝ => freeCharacteristic r 0 z + e) := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : r < 0 := hr
        simp [twistedFree, hr']
      have hlim2' : Tendsto (fun r : ℝ => twistedFree e r 0 z)
          (𝓝[<] (0 : ℝ)) (𝓝 (freeCharacteristic 0 0 z + e)) :=
        hlim2.congr' hagree.symm
      have hlim1' : Tendsto (fun r : ℝ => twistedFree e r 0 z)
          (𝓝[<] (0 : ℝ)) (𝓝 z) := by
        have h0 : twistedFree e 0 0 z = z := by
          simp [twistedFree, hfree.identity 0 hmem0 z]
        simpa [h0] using hlim1
      have hlim2'' : Tendsto (fun r : ℝ => twistedFree e r 0 z)
          (𝓝[<] (0 : ℝ)) (𝓝 (z + e)) := by
        have h0 : freeCharacteristic 0 0 z = z := hfree.identity 0 hmem0 z
        simpa [h0] using hlim2'
      have hze : z = z + e := tendsto_nhds_unique hlim1' hlim2''
      have he0 : e = 0 := by
        have := congrArg (fun p : Phase => p - z) hze
        simpa using this.symm
      exact he he0
    exact deriv_zero_of_not_differentiableAt hnotdiff
  · intro hv
    have h1 : velocity z = 0 := by
      simpa [vlasovField, position] using congrArg position hv
    exact hu (by simpa [z, velocity] using h1)

end RieszChaos.ProofsB.S10
