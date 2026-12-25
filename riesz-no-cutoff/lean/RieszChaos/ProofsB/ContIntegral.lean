module

public import RieszChaos.Main.ProcessData
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of parameter-dependent oriented interval integrals

For a function jointly continuous on `[0,T] × [0,T] × Phase`, the oriented
integral `∫ s in t₀..r, H (t₀, s, z) ds` is jointly continuous in `(t₀,r,z)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology

namespace RieszChaos.ProofsB

lemma continuousOn_intervalIntegral_param
    {T : ℝ} (hT0 : 0 ≤ T) {H : ℝ × ℝ × Phase → ℝ}
    (hH : ContinuousOn H
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))) :
    ContinuousOn (fun q : ℝ × ℝ × Phase =>
      ∫ s in q.1..q.2.1, H (q.1, s, q.2.2) ∂(volume : Measure ℝ))
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  set Q : Set ℝ := Set.Icc (0 : ℝ) T with hQ
  set D : Set (ℝ × ℝ × Phase) := Q ×ˢ (Q ×ˢ (Set.univ : Set Phase)) with hD
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : D =>
    ∫ s in (x.1 : ℝ × ℝ × Phase).1..(x.1 : ℝ × ℝ × Phase).2.1,
      H ((x.1 : ℝ × ℝ × Phase).1, s, (x.1 : ℝ × ℝ × Phase).2.2) ∂(volume : Measure ℝ))
  let proj : ℝ → ℝ := fun s => (Set.projIcc (0 : ℝ) T hT0 s : ℝ)
  have hproj_cont : Continuous proj :=
    continuous_subtypeVal.comp (continuous_projIcc (h := hT0))
  have hproj_mem : ∀ s : ℝ, proj s ∈ Q := fun s => (Set.projIcc (0 : ℝ) T hT0 s).2
  let K : D → ℝ → ℝ := fun x s => H (x.1.1, proj s, x.1.2.2)
  have hKcont : Continuous (Function.uncurry K) := by
    have h1 : Continuous (fun p : D × ℝ => (p.1 : ℝ × ℝ × Phase)) :=
      continuous_subtypeVal.comp continuous_fst
    have h2 : Continuous (fun p : D × ℝ => p.1.1.1) := continuous_fst.comp h1
    have h3 : Continuous (fun p : D × ℝ => p.1.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp h1)
    have hg : Continuous (fun p : D × ℝ => (p.1.1.1, proj p.2, p.1.1.2.2)) :=
      h2.prodMk ((hproj_cont.comp continuous_snd).prodMk h3)
    have hmem : ∀ p : D × ℝ, (p.1.1.1, proj p.2, p.1.1.2.2) ∈ D := by
      intro p
      have hxD : (p.1 : ℝ × ℝ × Phase) ∈ D := p.1.2
      exact ⟨hxD.1, hproj_mem p.2, Set.mem_univ _⟩
    have hcomp := hH.comp_continuous hg hmem
    change Continuous (fun p : D × ℝ => H (p.1.1.1, proj p.2, p.1.1.2.2))
    exact hcomp
  have hprim : Continuous (fun p : D × ℝ =>
      ∫ s in (0 : ℝ)..p.2, K p.1 s ∂(volume : Measure ℝ)) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hKcont
  have hc1 : Continuous (fun x : D => x.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)
  have hc2 : Continuous (fun x : D => x.1.1) :=
    continuous_fst.comp continuous_subtypeVal
  have hp1 : Continuous (fun x : D =>
      ∫ s in (0 : ℝ)..x.1.2.1, K x s ∂(volume : Measure ℝ)) :=
    hprim.comp (continuous_id.prodMk hc1)
  have hp2 : Continuous (fun x : D =>
      ∫ s in (0 : ℝ)..x.1.1, K x s ∂(volume : Measure ℝ)) :=
    hprim.comp (continuous_id.prodMk hc2)
  have hdiff : Continuous (fun x : D =>
      (∫ s in (0 : ℝ)..x.1.2.1, K x s ∂(volume : Measure ℝ)) -
        ∫ s in (0 : ℝ)..x.1.1, K x s ∂(volume : Measure ℝ)) :=
    hp1.sub hp2
  refine hdiff.congr fun x => ?_
  have ht0Q : x.1.1 ∈ Q := x.2.1
  have hrQ : x.1.2.1 ∈ Q := x.2.2.1
  have hHcont_t0_z : ContinuousOn (fun s : ℝ => H (x.1.1, s, x.1.2.2)) Q := by
    have hmap : Continuous (fun s : ℝ => (x.1.1, s, x.1.2.2)) := by fun_prop
    exact hH.comp hmap.continuousOn (fun s hs => ⟨ht0Q, hs, Set.mem_univ _⟩)
  have hcongr : ∀ a b : ℝ, (∀ s ∈ Set.uIcc a b, s ∈ Q) →
      (∫ s in a..b, K x s ∂(volume : Measure ℝ)) =
        ∫ s in a..b, H (x.1.1, s, x.1.2.2) ∂(volume : Measure ℝ) := by
    intro a b hab
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsQ : s ∈ Q := hab s hs
    have hproj : proj s = s := by
      change (Set.projIcc (0 : ℝ) T hT0 s : ℝ) = s
      rw [Set.projIcc_of_mem hT0 hsQ]
    simp only [K, hproj]
  have hsub0r : ∀ s ∈ Set.uIcc (0 : ℝ) x.1.2.1, s ∈ Q := by
    intro s hs
    rw [Set.uIcc_of_le hrQ.1] at hs
    exact ⟨hs.1, hs.2.trans hrQ.2⟩
  have hsub0t : ∀ s ∈ Set.uIcc (0 : ℝ) x.1.1, s ∈ Q := by
    intro s hs
    rw [Set.uIcc_of_le ht0Q.1] at hs
    exact ⟨hs.1, hs.2.trans ht0Q.2⟩
  have hi_r : IntervalIntegrable (fun s : ℝ => H (x.1.1, s, x.1.2.2))
      volume (0 : ℝ) x.1.2.1 :=
    (hHcont_t0_z.mono hsub0r).intervalIntegrable
  have hi_t : IntervalIntegrable (fun s : ℝ => H (x.1.1, s, x.1.2.2))
      volume (0 : ℝ) x.1.1 :=
    (hHcont_t0_z.mono hsub0t).intervalIntegrable
  rw [hcongr 0 x.1.2.1 hsub0r, hcongr 0 x.1.1 hsub0t]
  exact intervalIntegral.integral_interval_sub_left hi_r hi_t

end RieszChaos.ProofsB
