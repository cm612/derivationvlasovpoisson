module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SdyRevBase
public import RieszChaos.ProofsB.SoftReverse.SdyTaylor

/-! # The reversed kernel frame (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdy_rev_mem {t₀ T : ℝ} (h0 : 0 < t₀) (ht : t₀ ≤ T) {s : ℝ} (hs : s ∈ softTimeInterval t₀) :
    t₀ - s ∈ softTimeInterval T :=
  ⟨by linarith [hs.2], by linarith [hs.1, h0]⟩

lemma sdy_rev_mem_self {t₀ : ℝ} {s : ℝ} (hs : s ∈ softTimeInterval t₀) :
    t₀ - s ∈ softTimeInterval t₀ :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

lemma sdy_rev_mem_zero {t₀ T : ℝ} (h0 : 0 < t₀) (ht : t₀ ≤ T) : (0 : ℝ) ∈ softTimeInterval T :=
  ⟨le_rfl, by linarith⟩

lemma sdy_rev_mem_t0 {t₀ T : ℝ} (h0 : 0 < t₀) (ht : t₀ ≤ T) : t₀ ∈ softTimeInterval T :=
  ⟨h0.le, ht⟩

/-- Derivative of a flip-valued curve. -/
lemma sdyFlip_hasDerivWithinAt {f : ℝ → Phase} {f' : Phase} {S : Set ℝ} {r : ℝ}
    (h : HasDerivWithinAt f f' S r) :
    HasDerivWithinAt (fun u => sdyFlip (f u)) (sdyFlip f') S r :=
  (sdyFlipE.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt r h

lemma sdy_kernelRieszField_rev (K : Pos → Pos) (t₀ : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :
    kernelRieszField K (sdyRevG t₀ g) t x = kernelRieszField K g (t₀ - t) x := by
  unfold kernelRieszField
  simp only [sdy_spatialDensity_rev]

lemma sdy_rev_identity {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    ∀ s ∈ softTimeInterval t₀, ∀ z : Phase, sdyRevΦ t₀ Φ s s z = z := by
  intro s hs z
  show sdyFlip (Φ (t₀ - s) (t₀ - s) (sdyFlip z)) = z
  rw [hframe.identity _ (sdy_rev_mem h0 ht hs), sdy_flip_flip]

lemma sdy_rev_composition {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    ∀ t ∈ softTimeInterval t₀, ∀ s ∈ softTimeInterval t₀, ∀ r ∈ softTimeInterval t₀,
      ∀ z : Phase, sdyRevΦ t₀ Φ t s (sdyRevΦ t₀ Φ s r z) = sdyRevΦ t₀ Φ t r z := by
  intro t ht' s hs r hr z
  show sdyFlip (Φ (t₀ - t) (t₀ - s) (sdyFlip (sdyFlip (Φ (t₀ - s) (t₀ - r) (sdyFlip z))))) =
    sdyFlip (Φ (t₀ - t) (t₀ - r) (sdyFlip z))
  rw [sdy_flip_flip, hframe.composition _ (sdy_rev_mem h0 ht ht') _ (sdy_rev_mem h0 ht hs) _
    (sdy_rev_mem h0 ht hr)]

lemma sdy_rev_deriv {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    ∀ t ∈ softTimeInterval t₀, ∀ s ∈ softTimeInterval t₀, ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => sdyRevΦ t₀ Φ r s z)
        (kernelVlasovField K (sdyRevG t₀ g) t (sdyRevΦ t₀ Φ t s z)) (softTimeInterval t₀) t := by
  intro t ht' s hs z
  have hτ : t₀ - t ∈ softTimeInterval T := sdy_rev_mem h0 ht ht'
  have hσ : t₀ - s ∈ softTimeInterval T := sdy_rev_mem h0 ht hs
  have h1 := hframe.deriv (t₀ - t) hτ (t₀ - s) hσ (sdyFlip z)
  have hlin : HasDerivAt (fun r : ℝ => t₀ - r) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub t₀
  have hmaps : MapsTo (fun r : ℝ => t₀ - r) (softTimeInterval t₀) (softTimeInterval T) :=
    fun r hr => sdy_rev_mem h0 ht hr
  have h2 := h1.scomp t (hlin.hasDerivWithinAt (s := softTimeInterval t₀)) hmaps
  have h3 := sdyFlip_hasDerivWithinAt h2
  have hval : kernelVlasovField K (sdyRevG t₀ g) t (sdyRevΦ t₀ Φ t s z) =
      sdyFlip ((-1 : ℝ) • kernelVlasovField K g (t₀ - t) (Φ (t₀ - t) (t₀ - s) (sdyFlip z))) := by
    refine Prod.ext ?_ ?_
    · show velocity (sdyFlip (Φ (t₀ - t) (t₀ - s) (sdyFlip z))) = _
      rw [sdyFlip_velocity]
      simp [kernelVlasovField, sdyFlip, velocity]
    · show kernelRieszField K (sdyRevG t₀ g) t (position (sdyFlip (Φ (t₀ - t) (t₀ - s) (sdyFlip z)))) =
        _
      rw [sdy_kernelRieszField_rev, sdyFlip_position]
      simp [kernelVlasovField, sdyFlip]
  rw [hval]
  exact h3

end RieszChaos.ProofsB
