module

public import VPFPChaos.Tracking.H2.PsiPreGenK

/-!
# H2 generator algebra: time derivative of the weighted test

On the interior of the backward slab, `u` is jointly `C²`; differentiating the weighted
test in time gives the sum of the partial time derivatives of `u` over the exterior labels.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- Joint `C²` at an interior point of the backward slab. -/
lemma trkH2_contDiffAt_u {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t) (w : Phase) :
    ContDiffAt ℝ 2 (fun p : ℝ × Phase => u p.1 p.2) (s, w) := by
  have hIoo : IsOpen (Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hmem : (s, w) ∈ Set.Ioo (0 : ℝ) t ×ˢ (Set.univ : Set Phase) := ⟨hs, Set.mem_univ _⟩
  have hnhds : (Set.Icc (0 : ℝ) t ×ˢ (Set.univ : Set Phase)) ∈ 𝓝 (s, w) :=
    mem_of_superset (hIoo.mem_nhds hmem)
      (fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩)
  exact hB.contDiffOn.contDiffAt hnhds

/-- The time slice `r ↦ u r w` is differentiable at an interior time. -/
lemma trkH2_hasDerivAt_u {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t) (w : Phase) :
    HasDerivAt (fun r : ℝ => u r w) (fderiv ℝ (fun r : ℝ => u r w) s 1) s := by
  have hjoint := trkH2_contDiffAt_u hB hs w
  have hline : ContDiffAt ℝ 2 (fun r : ℝ => ((r, w) : ℝ × Phase)) s := by
    fun_prop
  have hslice : ContDiffAt ℝ 2 (fun r : ℝ => u r w) s := by
    have h := hjoint.comp s hline
    simpa [Function.comp_def] using h
  exact (hslice.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt

/-- Time derivative of the weighted test. -/
lemma trkH2_timeDeriv_weightedTest {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (mfun : ℝ → ℝ) (α : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t)
    (z : Fin n → Phase) :
    fderiv ℝ (fun r : ℝ => trkH2_weightedTest (n := n) hk ψ u mfun t α r z) s 1 =
      trkH2_psiPre hk ψ z * Real.exp (α * trkH2_extPhi k u mfun t s z) *
        (α * ∑ j : Fin n, if k ≤ (j : ℕ) then
          fderiv ℝ (fun r : ℝ => u r (z j)) s 1 else 0) := by
  have hderiv_sum : HasDerivAt
      (fun r : ℝ => ∑ j : Fin n,
        if k ≤ (j : ℕ) then (u r (z j) - mfun t) else 0)
      (∑ j : Fin n, if k ≤ (j : ℕ) then
        fderiv ℝ (fun r : ℝ => u r (z j)) s 1 else 0) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    by_cases hj : k ≤ (j : ℕ)
    · have hd := (trkH2_hasDerivAt_u hB hs (z j)).sub_const (mfun t)
      simpa [hj] using hd
    · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s (0 : ℝ)
      simpa [hj] using h0
  have hderiv_exp : HasDerivAt
      (fun r : ℝ => Real.exp (α * trkH2_extPhi k u mfun t r z))
      (Real.exp (α * trkH2_extPhi k u mfun t s z) *
        (α * ∑ j : Fin n, if k ≤ (j : ℕ) then
          fderiv ℝ (fun r : ℝ => u r (z j)) s 1 else 0)) s := by
    have hmul := hderiv_sum.const_mul α
    exact hmul.exp
  have hderiv_test : HasDerivAt
      (fun r : ℝ => trkH2_weightedTest (n := n) hk ψ u mfun t α r z)
      (trkH2_psiPre hk ψ z *
        (Real.exp (α * trkH2_extPhi k u mfun t s z) *
          (α * ∑ j : Fin n, if k ≤ (j : ℕ) then
            fderiv ℝ (fun r : ℝ => u r (z j)) s 1 else 0))) s := by
    have hconst : HasDerivAt (fun _ : ℝ => trkH2_psiPre hk ψ z) 0 s :=
      hasDerivAt_const s (trkH2_psiPre hk ψ z)
    have hm := hconst.mul hderiv_exp
    have hfun : (fun r : ℝ => trkH2_weightedTest (n := n) hk ψ u mfun t α r z) =
        fun r : ℝ => (trkH2_psiPre hk ψ z) *
          Real.exp (α * trkH2_extPhi k u mfun t r z) := by
      funext r
      rfl
    rw [hfun]
    convert hm using 1
    ring
  rw [fderiv_apply_one_eq_deriv, hderiv_test.deriv]
  ring

end VPFPChaos.Tracking.H2
