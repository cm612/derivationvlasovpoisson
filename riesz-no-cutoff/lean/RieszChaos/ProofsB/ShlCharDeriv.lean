module

public import RieszChaos.ProofsB.ShellVisits

/-!
# One-sided time derivatives of a characteristic (input to the M1 sup bound)

For `t ↦ Φ (s + t) s z`, the within-`[0,T+1]` ODE derivative gives a derivative within `Ici v`
(when `0 ≤ s + v < T + 1`) and within `Iic v` (when `0 < s + v < T + 1`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

theorem shl_char_Ici {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase)
    {v : ℝ} (h0 : 0 ≤ s + v) (h1 : s + v < T + 1) :
    HasDerivWithinAt (fun w : ℝ => Φ (s + w) s z)
      (vlasovField α f (s + v) (Φ (s + v) s z)) (Ici v) v := by
  have hτ : s + v ∈ profileTimeInterval T := ⟨h0, h1.le⟩
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hg := hframe.characteristics.deriv (s + v) hτ s hs' z
  have hh : HasDerivWithinAt (fun w : ℝ => s + w) 1 (Ici v ∩ Iio (T + 1 - s)) v :=
    ((hasDerivAt_id v).const_add s).hasDerivWithinAt
  have hvc : v < T + 1 - s := by linarith
  have hmaps : MapsTo (fun w : ℝ => s + w) (Ici v ∩ Iio (T + 1 - s))
      (profileTimeInterval T) := by
    intro w hw
    have hw1 : v ≤ w := hw.1
    have hw2 : w < T + 1 - s := hw.2
    exact ⟨by linarith, by linarith⟩
  have hcomp := HasDerivWithinAt.scomp (x := v) hg hh hmaps
  have hnhds : Ici v ∩ Iio (T + 1 - s) ∈ 𝓝[Ici v] v :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hvc))
  have hfin := hcomp.mono_of_mem_nhdsWithin hnhds
  have hfun : ((fun r : ℝ => Φ r s z) ∘ fun w : ℝ => s + w) = fun w : ℝ => Φ (s + w) s z := rfl
  rw [hfun, one_smul] at hfin
  exact hfin

theorem shl_char_Iic {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase)
    {v : ℝ} (h0 : 0 < s + v) (h1 : s + v < T + 1) :
    HasDerivWithinAt (fun w : ℝ => Φ (s + w) s z)
      (vlasovField α f (s + v) (Φ (s + v) s z)) (Iic v) v := by
  have hτ : s + v ∈ profileTimeInterval T := ⟨h0.le, h1.le⟩
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hg := hframe.characteristics.deriv (s + v) hτ s hs' z
  have hh : HasDerivWithinAt (fun w : ℝ => s + w) 1 (Iic v ∩ Ioi (-s)) v :=
    ((hasDerivAt_id v).const_add s).hasDerivWithinAt
  have hvc : -s < v := by linarith
  have hmaps : MapsTo (fun w : ℝ => s + w) (Iic v ∩ Ioi (-s))
      (profileTimeInterval T) := by
    intro w hw
    have hw1 : w ≤ v := hw.1
    have hw2 : -s < w := hw.2
    exact ⟨by linarith, by linarith⟩
  have hcomp := HasDerivWithinAt.scomp (x := v) hg hh hmaps
  have hnhds : Iic v ∩ Ioi (-s) ∈ 𝓝[Iic v] v :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvc))
  have hfin := hcomp.mono_of_mem_nhdsWithin hnhds
  have hfun : ((fun r : ℝ => Φ r s z) ∘ fun w : ℝ => s + w) = fun w : ℝ => Φ (s + w) s z := rfl
  rw [hfun, one_smul] at hfin
  exact hfin

end RieszChaos.ProofsB
