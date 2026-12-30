module

public import RieszChaos.ProofsB.S5.Counterexample.CounterexampleFinal
public import RieszChaos.ProofsB.StrongProfile.Dilation.SPDilationCore
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase

/-!
# Base-time derivatives on the ordered closed box

One-sided characteristic and total base-time derivative formulas on the
ordered closed time box, including its endpoints.  These within-set formulas
do not assert any ambient derivative at an off-strip corner.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal Real BigOperators ContDiff

namespace RieszChaos

open RieszChaos.I1 RieszChaos.ProofsB RieszChaos.ProofsB.S10 S5Counterexample

/-! ## Corner base-time derivative (self-contained copy of the closed-box lemma) -/

lemma corner_characteristic_fderiv_comp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 ≤ T)
    {t s : ℝ} (ht : t ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (z : Phase) :
    (fderiv ℝ (fun y : Phase => Φ t 0 y) (Φ 0 s z)).comp
        (fderiv ℝ (fun y : Phase => Φ 0 s y) z) =
      fderiv ℝ (fun y : Phase => Φ t s y) z := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hT]⟩
  let Ft : Phase → Phase := fun y => Φ t 0 y
  let Bs : Phase → Phase := fun y => Φ 0 s y
  have hFt : DifferentiableAt ℝ Ft (Bs z) := by
    have h := characteristic_forward_contDiff hΦ ht
    exact h.differentiable (by simp) (Bs z)
  have hBs : DifferentiableAt ℝ Bs z := by
    have h := characteristic_backward_contDiff hΦ hs
    exact h.differentiable (by simp) z
  have hcomp : HasFDerivAt (Ft ∘ Bs)
      ((fderiv ℝ Ft (Bs z)).comp (fderiv ℝ Bs z)) z :=
    hFt.hasFDerivAt.comp z hBs.hasFDerivAt
  have hfun : (Ft ∘ Bs) = fun y : Phase => Φ t s y := by
    funext y
    exact hΦ.composition t ht 0 h0 s hs y
  have hfd := hcomp.fderiv
  rw [hfun] at hfd
  exact hfd.symm

/-- Derivative of the backward characteristic in its base-time argument:
`∂_s Φ_{0,s} z = - D_z Φ_{0,s}(z) V_s(z)`. -/
lemma corner_hasDerivWithinAt_backward_source
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 ≤ T)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    HasDerivWithinAt (fun r : ℝ => Φ 0 r z)
      (-((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z)))
      (profileTimeInterval T) s := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hT]⟩
  have hTpos : (0 : ℝ) < T + 1 := by linarith [hT]
  have hu : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc hTpos) s hs
  let F : ℝ × Phase → Phase := fun p => Φ 0 p.1 p.2
  let W : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have hmemW : (s, z) ∈ W := ⟨hs, mem_univ _⟩
  have hFdiffW : DifferentiableWithinAt ℝ F W (s, z) :=
    (hΦ.contDiffOn_backward.differentiableOn (by norm_num)) (s, z) hmemW
  let L : ℝ × Phase →L[ℝ] Phase := fderivWithin ℝ F W (s, z)
  have hFd : HasFDerivWithinAt F L W (s, z) := hFdiffW.hasFDerivWithinAt
  -- the slice derivative in the phase variable
  have hc : HasFDerivWithinAt (fun y : Phase => ((s, y) : ℝ × Phase))
      ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase))
      (Set.univ : Set Phase) z :=
    ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)).hasFDerivWithinAt
  have hslice_within : HasFDerivWithinAt (fun y : Phase => F (s, y))
      (L.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)))
      (Set.univ : Set Phase) z :=
    hFd.comp z hc (fun y _ => ⟨hs, mem_univ _⟩)
  have hL_inr : ∀ w : Phase, L (0, w) =
      (fderiv ℝ (fun y : Phase => Φ 0 s y) z) w := by
    intro w
    have hfd_eq : fderiv ℝ (fun y : Phase => Φ 0 s y) z =
        L.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) := by
      have h := (hasFDerivWithinAt_univ.mp hslice_within).fderiv
      simpa [F] using h
    rw [hfd_eq]
    simp [ContinuousLinearMap.prod_apply]
  let V : Phase := vlasovField α f s z
  -- curve `r ↦ (r, Φ r s z)` has constant composite `Φ 0 s z`
  have hder_curve : HasDerivWithinAt (fun r : ℝ => ((r, Φ r s z) : ℝ × Phase))
      ((1 : ℝ), V) (profileTimeInterval T) s := by
    have hd := hΦ.deriv s hs s hs z
    rw [hΦ.identity s hs z] at hd
    exact (hasDerivWithinAt_id s (profileTimeInterval T)).prodMk hd
  have hmap : MapsTo (fun r : ℝ => ((r, Φ r s z) : ℝ × Phase))
      (profileTimeInterval T) W := fun r hr => ⟨hr, mem_univ _⟩
  have hFd' : HasFDerivWithinAt F L W (s, Φ s s z) := by
    rw [hΦ.identity s hs z]; exact hFd
  have hcomp := hFd'.comp_hasDerivWithinAt s hder_curve hmap
  have hconst : HasDerivWithinAt (fun r : ℝ => F (r, Φ r s z)) 0
      (profileTimeInterval T) s := by
    refine (hasDerivWithinAt_const s (profileTimeInterval T) (Φ 0 s z)).congr ?_ ?_
    · intro r hr
      exact hΦ.composition 0 h0 r hr s hs z
    · show F (s, Φ s s z) = Φ 0 s z
      simp [F, hΦ.identity s hs z]
  have hL1V : L ((1 : ℝ), V) = 0 :=
    UniqueDiffWithinAt.eq_deriv _ hu hcomp hconst
  -- curve `r ↦ (r, z)` has composite `r ↦ Φ 0 r z`
  have hcurve2 : HasDerivWithinAt (fun r : ℝ => ((r, z) : ℝ × Phase))
      ((1 : ℝ), (0 : Phase)) (profileTimeInterval T) s :=
    (hasDerivWithinAt_id s (profileTimeInterval T)).prodMk
      (hasDerivWithinAt_const s (profileTimeInterval T) z)
  have hmap2 : MapsTo (fun r : ℝ => ((r, z) : ℝ × Phase)) (profileTimeInterval T) W :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hcomp2 := hFd.comp_hasDerivWithinAt s hcurve2 hmap2
  change HasDerivWithinAt (fun r : ℝ => F (r, z)) _ _ _ at hcomp2
  have hfun2 : (fun r : ℝ => F (r, z)) = fun r : ℝ => Φ 0 r z := rfl
  rw [hfun2] at hcomp2
  have hsplit : ((1 : ℝ), (0 : Phase)) = ((1 : ℝ), V) - ((0 : ℝ), V) := by
    ext <;> simp
  have hL10 : L ((1 : ℝ), (0 : Phase)) =
      -((fderiv ℝ (fun y : Phase => Φ 0 s y) z) V) := by
    rw [hsplit, map_sub, hL1V, hL_inr V]
    abel
  have hfinal := hcomp2
  rw [hL10] at hfinal
  simpa [V] using hfinal


/-- Base-time derivative of `σ ↦ Φ(σ+u,σ) z` within `[0,T]`, valid at all
`s ∈ [0,T]`, `u ∈ [0,1]` (including the two corners). -/
lemma corner_hasDerivWithinAt_total_shifted_Icc
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hTpos : 0 < T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (z : Phase) :
    HasDerivWithinAt (fun σ : ℝ => Φ (σ + u) σ z)
      (vlasovField α f (s + u) (Φ (s + u) s z) -
        (fderiv ℝ (fun y : Phase => Φ (s + u) s y) z)
          (vlasovField α f s z))
      (Set.Icc (0 : ℝ) T) s := by
  let P : Set ℝ := Set.Icc (0 : ℝ) T
  let Pprof : Set ℝ := profileTimeInterval T
  have hsP : s ∈ P := hs
  have hT : 0 ≤ T := hTpos.le
  have h0P : (0 : ℝ) ∈ P := ⟨le_rfl, hT⟩
  have hsPprof : s ∈ Pprof := ⟨hs.1, by linarith [hs.2]⟩
  have htPprof : s + u ∈ Pprof :=
    ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩
  have h0Pprof : (0 : ℝ) ∈ Pprof := ⟨le_rfl, by linarith⟩
  have hTpos' : (0 : ℝ) < T + 1 := by linarith
  have hPP : P ⊆ Pprof := fun r hr => ⟨hr.1, by linarith [hr.2]⟩
  have hyP := (corner_hasDerivWithinAt_backward_source hΦ hT hsPprof z).mono hPP
  have hshift : HasDerivWithinAt (fun σ : ℝ => σ + u) (1 : ℝ) P s := by
    simpa using ((hasDerivWithinAt_id s P).add_const u)
  have hcurve : HasDerivWithinAt
      (fun σ : ℝ => ((σ + u, Φ 0 σ z) : ℝ × Phase))
      ((1 : ℝ), -((fderiv ℝ (fun y : Phase => Φ 0 s y) z)
        (vlasovField α f s z))) P s :=
    hshift.prodMk hyP
  let Fwd : ℝ × Phase → Phase := fun p => Φ p.1 0 p.2
  let W : Set (ℝ × Phase) := Pprof ×ˢ (Set.univ : Set Phase)
  have hmemW : (s + u, Φ 0 s z) ∈ W := ⟨htPprof, mem_univ _⟩
  have hFdiffW : DifferentiableWithinAt ℝ Fwd W (s + u, Φ 0 s z) :=
    (hΦ.contDiffOn.differentiableOn (by norm_num)) (s + u, Φ 0 s z) hmemW
  let L : ℝ × Phase →L[ℝ] Phase := fderivWithin ℝ Fwd W (s + u, Φ 0 s z)
  have hFd : HasFDerivWithinAt Fwd L W (s + u, Φ 0 s z) :=
    hFdiffW.hasFDerivWithinAt
  have hmap : MapsTo (fun σ : ℝ => ((σ + u, Φ 0 σ z) : ℝ × Phase)) P W := by
    intro σ hσ
    exact ⟨⟨by linarith [hσ.1, hu.1], by linarith [hσ.2, hu.2]⟩, mem_univ _⟩
  have hcomp := hFd.comp_hasDerivWithinAt s hcurve hmap
  -- slice derivative in `y`
  have hL_inr : ∀ w : Phase, L (0, w) =
      (fderiv ℝ (fun y : Phase => Φ (s + u) 0 y) (Φ 0 s z)) w := by
    intro w
    have hc : HasFDerivWithinAt (fun y : Phase => ((s + u, y) : ℝ × Phase))
        ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase))
        (Set.univ : Set Phase) (Φ 0 s z) :=
      ((hasFDerivAt_const (s + u) (Φ 0 s z)).prodMk
        (hasFDerivAt_id (Φ 0 s z))).hasFDerivWithinAt
    have hslice_within : HasFDerivWithinAt (fun y : Phase => Fwd (s + u, y))
        (L.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)))
        (Set.univ : Set Phase) (Φ 0 s z) :=
      hFd.comp (Φ 0 s z) hc (fun y _ => ⟨htPprof, mem_univ _⟩)
    have hfd_eq : fderiv ℝ (fun y : Phase => Φ (s + u) 0 y) (Φ 0 s z) =
        L.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) := by
      have h := (hasFDerivWithinAt_univ.mp hslice_within).fderiv
      simpa [Fwd] using h
    rw [hfd_eq]
    simp [ContinuousLinearMap.prod_apply]
  -- partial derivative in the first variable
  have huPprof : UniqueDiffWithinAt ℝ Pprof (s + u) :=
    (uniqueDiffOn_Icc hTpos') (s + u) htPprof
  have hL10 : L ((1 : ℝ), (0 : Phase)) =
      vlasovField α f (s + u) (Φ (s + u) 0 (Φ 0 s z)) := by
    have hcurve_t : HasDerivWithinAt (fun τ : ℝ => ((τ, Φ 0 s z) : ℝ × Phase))
        ((1 : ℝ), (0 : Phase)) Pprof (s + u) :=
      (hasDerivWithinAt_id (s + u) Pprof).prodMk
        (hasDerivWithinAt_const (s + u) Pprof (Φ 0 s z))
    have hmap_t : MapsTo (fun τ : ℝ => ((τ, Φ 0 s z) : ℝ × Phase)) Pprof W :=
      fun r hr => ⟨hr, mem_univ _⟩
    have hcomp_t := hFd.comp_hasDerivWithinAt (s + u) hcurve_t hmap_t
    have hcomp_t' : HasDerivWithinAt (fun τ : ℝ => Φ τ 0 (Φ 0 s z))
        (L ((1 : ℝ), (0 : Phase))) Pprof (s + u) := by
      simpa [Function.comp_def, Fwd] using hcomp_t
    have hder_t : HasDerivWithinAt (fun τ : ℝ => Φ τ 0 (Φ 0 s z))
        (vlasovField α f (s + u) (Φ (s + u) 0 (Φ 0 s z))) Pprof (s + u) :=
      hΦ.deriv (s + u) htPprof 0 h0Pprof (Φ 0 s z)
    exact UniqueDiffWithinAt.eq_deriv _ huPprof hcomp_t' hder_t
  have hLsplit : L ((1 : ℝ),
      -((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z))) =
      L ((1 : ℝ), (0 : Phase)) +
        L ((0 : ℝ),
          -((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z))) := by
    have hsplit : ((1 : ℝ),
        -((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z))) =
        ((1 : ℝ), (0 : Phase)) + ((0 : ℝ),
          -((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z))) := by
      ext <;> simp
    rw [hsplit, map_add]
  have hLneg : L ((0 : ℝ),
      -((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z))) =
      -((fderiv ℝ (fun y : Phase => Φ (s + u) s y) z) (vlasovField α f s z)) := by
    rw [hL_inr, map_neg]
    have hcomp_fd := corner_characteristic_fderiv_comp hΦ hT htPprof hsPprof z
    have h1 : (fderiv ℝ (fun y : Phase => Φ (s + u) 0 y) (Φ 0 s z))
        ((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z)) =
        ((fderiv ℝ (fun y : Phase => Φ (s + u) 0 y) (Φ 0 s z)).comp
          (fderiv ℝ (fun y : Phase => Φ 0 s y) z)) (vlasovField α f s z) := rfl
    rw [h1, hcomp_fd]
  have hvalue : L ((1 : ℝ),
      -((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z))) =
      vlasovField α f (s + u) (Φ (s + u) s z) -
        (fderiv ℝ (fun y : Phase => Φ (s + u) s y) z) (vlasovField α f s z) := by
    rw [hLsplit, hL10, hLneg]
    have hid : Φ (s + u) 0 (Φ 0 s z) = Φ (s + u) s z :=
      hΦ.composition (s + u) htPprof 0 h0Pprof s hsPprof z
    rw [hid]
    abel
  have hcompP : HasDerivWithinAt (fun σ : ℝ => Φ (σ + u) σ z)
      (L ((1 : ℝ),
        -((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z)))) P s := by
    refine hcomp.congr ?_ ?_
    · intro σ hσ
      have hσt : σ + u ∈ Pprof := by
        refine ⟨?_, ?_⟩
        · linarith [hσ.1, hu.1]
        · linarith [hσ.2, hu.2]
      exact (hΦ.composition (σ + u) hσt 0 h0Pprof σ (hPP hσ) z).symm
    · have hst : s + u ∈ Pprof := htPprof
      exact (hΦ.composition (s + u) hst 0 h0Pprof s hsPprof z).symm
  rw [hvalue] at hcompP
  exact hcompP





end RieszChaos
