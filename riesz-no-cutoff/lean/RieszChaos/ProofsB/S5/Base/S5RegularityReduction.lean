module

public import RieszChaos.ProofsB.S5.Base.S5IndependentBase
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- The precise flow regularity missing from `IsVlasovCharacteristicFamily`
(and not supplied by `StrongProfile`): phase `C^j` regularity and uniform
bounds for the first `j` phase derivatives of every shifted characteristic
`z ↦ Φ t s z` on the profile time strip. -/
structure CharacteristicHigherRegularity
    (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (j : ℕ) : Prop where
  contDiff : ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
    ContDiff ℝ (j : ℕ∞) (fun z : Phase => Φ t s z)
  deriv_bound : ∀ m, 1 ≤ m → m ≤ j → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ m (fun w : Phase => Φ t s w) z‖ ≤ C

/-- Conditional reduction: if the shifted characteristic has the missing
`C^j` phase regularity with uniform derivative bounds up to order `j`, then
the independent-flow path family satisfies `ScaledPathDerivInput` at order
`j`. This isolates the exact missing assumption; it is not used as a
hypothesis of the unconditional `j = 1` theorem. -/
noncomputable def scaledPathDerivInput_independent_of_regularity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (_hΦ : IsVlasovCharacteristicFamily α T f Φ) {j : ℕ}
    (hreg : CharacteristicHigherRegularity α T f Φ j)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {b h lval : ℝ}
    (hb : 0 < b) (hl : 0 < lval) (hhle : h ≤ 1) :
    ScaledPathDerivInput b h lval (fun r z => independentPath Φ s r z) j := by
  classical
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let S : Phase →L[ℝ] Phase := scalePhaseCLM b h
  let U : Phase →L[ℝ] Phase := unscalePhaseCLM b h
  let boundF : ℕ → ℝ := fun m =>
    if hm : 1 ≤ m ∧ m ≤ j then
      Classical.choose (hreg.deriv_bound m hm.1 hm.2)
    else 0
  let D : ℕ → ℝ := fun m =>
    if hm : 1 ≤ m ∧ m ≤ j then
      ‖S‖ * (boundF m * ‖U‖ ^ m) * (lval / b) ^ (m - 1)
    else 0
  have hboundF_nonneg : ∀ m, 0 ≤ boundF m := by
    intro m
    dsimp [boundF]
    split_ifs with hm
    · exact (Classical.choose_spec (hreg.deriv_bound m hm.1 hm.2)).1
    · exact le_rfl
  have hD_nonneg : ∀ m, 0 ≤ D m := by
    intro m
    dsimp [D]
    split_ifs with hm
    · have h1 : 0 ≤ ‖S‖ := norm_nonneg _
      have h2 : 0 ≤ boundF m := hboundF_nonneg m
      have h3 : 0 ≤ ‖U‖ ^ m := pow_nonneg (norm_nonneg _) m
      have h4 : 0 ≤ (lval / b) ^ (m - 1) :=
        pow_nonneg (div_nonneg hl.le hb.le) _
      positivity
    · exact le_rfl
  have hUle : ∀ {m : ℕ}, (m : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) → m ≤ j := by
    intro m hm
    exact_mod_cast hm
  refine ⟨D, hD_nonneg, ?_, ?_⟩
  · intro r hr
    have hrP : s + r ∈ profileTimeInterval T := by
      constructor
      · linarith [hs.1, hr.1]
      · linarith [hs.2, hr.2, hhle]
    have hFcd : ContDiff ℝ (j : ℕ∞) (fun z : Phase => Φ (s + r) s z) :=
      hreg.contDiff (s + r) hrP s hsP
    have hfun : scaledPath b h (fun r z => independentPath Φ s r z) r =
        (⇑S) ∘ ((fun z : Phase => Φ (s + r) s z) ∘ ⇑U) := by
      funext z
      rw [scaledPath_eq_clm]
      rfl
    rw [hfun]
    have hFU : ContDiff ℝ (j : ℕ∞)
        ((fun z : Phase => Φ (s + r) s z) ∘ ⇑U) :=
      hFcd.comp_continuousLinearMap
    exact S.contDiff.comp hFU
  · intro r hr m hm1 hmj z
    have hrP : s + r ∈ profileTimeInterval T := by
      constructor
      · linarith [hs.1, hr.1]
      · linarith [hs.2, hr.2, hhle]
    have hFcd : ContDiff ℝ (j : ℕ∞) (fun z : Phase => Φ (s + r) s z) :=
      hreg.contDiff (s + r) hrP s hsP
    have hmj' : (m : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hmj
    have hmem : 1 ≤ m ∧ m ≤ j := ⟨hm1, hmj⟩
    let F : Phase → Phase := fun z => Φ (s + r) s z
    have hFcd' : ContDiff ℝ (j : WithTop ℕ∞) F := hFcd
    have hFcomp : ContDiff ℝ (j : WithTop ℕ∞) (F ∘ ⇑U) :=
      hFcd'.comp_continuousLinearMap
    have hfun : scaledPath b h (fun r z => independentPath Φ s r z) r =
        (⇑S) ∘ (F ∘ ⇑U) := by
      funext w
      rw [scaledPath_eq_clm]
      rfl
    have hiterS : iteratedFDeriv ℝ m ((⇑S) ∘ (F ∘ ⇑U)) z =
        S.compContinuousMultilinearMap (iteratedFDeriv ℝ m (F ∘ ⇑U) z) :=
      S.iteratedFDeriv_comp_left hFcomp.contDiffAt hmj'
    have hiterU : iteratedFDeriv ℝ m (F ∘ ⇑U) z =
        (iteratedFDeriv ℝ m F (U z)).compContinuousLinearMap (fun _ : Fin m => U) :=
      U.iteratedFDeriv_comp_right hFcd' z hmj'
    have hnormS : ‖iteratedFDeriv ℝ m ((⇑S) ∘ (F ∘ ⇑U)) z‖ ≤
        ‖S‖ * ‖iteratedFDeriv ℝ m (F ∘ ⇑U) z‖ := by
      rw [hiterS]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le S _
    have hnormU : ‖iteratedFDeriv ℝ m (F ∘ ⇑U) z‖ ≤
        ‖iteratedFDeriv ℝ m F (U z)‖ * ‖U‖ ^ m := by
      rw [hiterU]
      have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ m F (U z)) (fun _ : Fin m => U)
      refine h.trans_eq ?_
      congr 1
      simp [Finset.prod_const]
    have hFbound : ‖iteratedFDeriv ℝ m F (U z)‖ ≤ boundF m := by
      dsimp [boundF]
      simp [hmem]
      simpa [F] using (Classical.choose_spec (hreg.deriv_bound m hm1 hmj)).2
        (s + r) hrP s hsP (U z)
    have hraw : ‖iteratedFDeriv ℝ m
        (scaledPath b h (fun r z => independentPath Φ s r z) r) z‖ ≤
        ‖S‖ * (boundF m * ‖U‖ ^ m) := by
      rw [hfun]
      calc ‖iteratedFDeriv ℝ m ((⇑S) ∘ (F ∘ ⇑U)) z‖
          ≤ ‖S‖ * ‖iteratedFDeriv ℝ m (F ∘ ⇑U) z‖ := hnormS
        _ ≤ ‖S‖ * (‖iteratedFDeriv ℝ m F (U z)‖ * ‖U‖ ^ m) := by
            gcongr
        _ ≤ ‖S‖ * (boundF m * ‖U‖ ^ m) := by
            gcongr
    have hDval : D m =
        ‖S‖ * (boundF m * ‖U‖ ^ m) * (lval / b) ^ (m - 1) := by
      dsimp [D]
      simp [hmem]
    have hpow_cancel : (b / lval) ^ (m - 1) * (lval / b) ^ (m - 1) = 1 := by
      rw [← mul_pow]
      have : (b / lval) * (lval / b) = 1 := by field_simp [hb.ne', hl.ne']
      rw [this, one_pow]
    refine hraw.trans_eq ?_
    rw [hDval]
    calc ‖S‖ * (boundF m * ‖U‖ ^ m)
        = ‖S‖ * (boundF m * ‖U‖ ^ m) * 1 := (mul_one _).symm
      _ = ‖S‖ * (boundF m * ‖U‖ ^ m) *
            ((b / lval) ^ (m - 1) * (lval / b) ^ (m - 1)) := by
          rw [hpow_cancel]
      _ = ‖S‖ * (boundF m * ‖U‖ ^ m) * (lval / b) ^ (m - 1) *
            (b / lval) ^ (m - 1) := by ring

end RieszChaos
