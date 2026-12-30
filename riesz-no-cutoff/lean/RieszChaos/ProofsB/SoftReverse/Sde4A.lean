module

public import RieszChaos.ProofsB.SoftReverse.SdoDefs
public import RieszChaos.Proofs.HSkernel
public import RieszChaos.Proofs.HSell
public import RieszChaos.Proofs.HSpath
public import RieszChaos.Proofs.BackwardTraceLog
public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.Proofs.RegBackwardData
public import RieszChaos.Proofs.Dyson
public import RieszChaos.Proofs.KleinMass
public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Infra.TraceLog

/-! # Trace identity for a general kernel `W`: measurability and Hilbert-Schmidt bounds
(prefix `sde4_`, part A)

Port of `ExactCoulombIdentityTrace.lean`. The operators are the `SdyOps` fields `O.Tt`, `O.U`,
`O.P`; the kernel `W` enters through the hypotheses `hWc` (joint continuity on `[0,T] × Phase²`)
and `hWb` (uniform bound on `[0,T]`), as in `sde2_P_deriv`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {C d T : ℝ} {W : ℝ → Phase → Phase → ℝ}

/-- Continuity of the slice `(z,z') ↦ W_s(z,z')` for `s ∈ [0,T]`. -/
lemma sde4_W_cont
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun p : Phase × Phase => W s p.1 p.2) := by
  have hc : ContinuousOn (fun p : Phase × Phase => W s p.1 p.2) univ :=
    ContinuousOn.comp (g := fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2) hWc
      (f := fun p : Phase × Phase => (s, p))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun p _ => ⟨hs, mem_univ _⟩)
  exact continuousOn_univ.mp hc

/-- Continuity in time of `s ↦ W_s(z,z')` on `[0,T]`. -/
lemma sde4_W_time
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (z z' : Phase) :
    ContinuousOn (fun u : ℝ => W u z z') (softTimeInterval T) :=
  ContinuousOn.comp (g := fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2) hWc
    (f := fun u : ℝ => (u, (z, z')))
    (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hu => ⟨hu, mem_univ _⟩)

/-- `T_s` is Hilbert-Schmidt for `s ∈ [0,T]`. -/
theorem sde4_T_HS (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {s : ℝ} (hs : s ∈ softTimeInterval T) :
    IsHilbertSchmidt (O.Tt s) :=
  hk_isHS (k := W s) (sde4_W_cont hWc hs).measurable
    (C := B) (fun z z' => by rw [Real.norm_eq_abs]; exact hWb s hs z z')
    (O.T_rep s hs)

/-- `P_R (U) s t` is Hilbert-Schmidt for `s, t ∈ [0,T]`. -/
theorem sde4_P_HS (O : SdyOps C d T μ W) {s t : ℝ}
    (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T) :
    IsHilbertSchmidt (P_R O.U s t) := by
  have hcont : Continuous (fun p : Phase × Phase => O.P s t p.1 p.2) :=
    (O.P_C1 s hs t ht).continuous
  exact hk_isHS (k := O.P s t) hcont.measurable
    (C := C / d) (fun z z' => by rw [Real.norm_eq_abs]; exact O.P_sup s hs t ht z z')
    (O.P_rep s hs t ht)

/-- Hilbert-Schmidt continuity of `s ↦ P_R (U) s t`. -/
theorem sde4_P_J_cont (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    ContinuousOn (fun s => hlJ e (P_R O.U s t)) (softTimeInterval T) := by
  refine hk_continuousOn e (S := softTimeInterval T) (Top := fun s => P_R O.U s t)
    (kk := fun s => O.P s t) (C := C / d) ?_ ?_ ?_ ?_
  · intro s hs
    exact (O.P_C1 s hs t ht).continuous.measurable
  · intro s hs z z'
    rw [Real.norm_eq_abs]
    exact O.P_sup s hs t ht z z'
  · intro s hs
    exact O.P_rep s hs t ht
  · intro z z'
    have hmap : ContinuousOn (fun s : ℝ => ((s, t), (z, z'))) (softTimeInterval T) :=
      ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
    refine O.P_cont.comp hmap ?_
    intro s hs
    exact ⟨⟨hs, ht⟩, Set.mem_univ _⟩

/-- Hilbert-Schmidt continuity of `s ↦ T_s`. -/
theorem sde4_T_J_cont (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    ContinuousOn (fun s => hlJ e (O.Tt s)) (softTimeInterval T) := by
  refine hk_continuousOn e (S := softTimeInterval T) (Top := O.Tt) (kk := W)
    (C := B) ?_ ?_ ?_ ?_
  · intro s hs
    exact (sde4_W_cont hWc hs).measurable
  · intro s hs z z'
    rw [Real.norm_eq_abs]
    exact hWb s hs z z'
  · intro s hs
    exact O.T_rep s hs
  · intro z z'
    exact sde4_W_time hWc z z'

end RieszChaos.ProofsB
