module

public import CoulombCutoff.Long.S4Pair.ShortAverageMediumWeightedWindow
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Use the moving-window estimate without changing observation times in the
stopped trajectory or the velocity shift. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- Weighted window bound on an absolute-time block, with a potentially
longer interval for the continued trajectory. -/
theorem shortAvg_medium_weighted_block {c : AvgCtx} {X V : ℝ → Pos} (u : Pos)
    {a b J Cv r N m M Λ : ℝ} (hJ : 0 ≤ J) (hCv : 0 < Cv) (hr : 0 < r)
    (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1) (hu : 0 < ‖u‖) (hM : 0 ≤ M)
    (hMU : m*M ≤ ‖u‖) (hMR : m^2*M ≤ r) (hΛ : 0 ≤ Λ)
    (hX : ∀ s, HasDerivAt X (V s) s)
    (hv : ∀ s ∈ Icc a (a+J), ‖V s-u‖ ≤ ‖u‖/2)
    (z z' : ℝ → Phase) (H : Set ℝ) (B Gx Gv bx bv : ℝ → ℝ)
    (hpair : ∀ t ∈ Icc a b, t ∈ H →
      let v := ‖(z t).2 - (z' t).2‖
      let w := visitTimeR c (3*r) m t (z t) (z' t)
      v ≤ 2*‖u‖ ∧ 0 ≤ Gx t ∧ 0 ≤ Gv t ∧ bx t ≤ m*M ∧ bv t ≤ M ∧
      B t ≤ Λ*(v/(N*m*r^2))*w ∧
      Gx t ≤ Λ*((1/r^2+v/r^3)/N)*w ∧ Gv t ≤ Λ*((1/r^2+m*v/r^3)/N)*w)
    (htravel : ∀ t ∈ Icc a b, t ∈ H → ∀ s ∈ Ioc 0 m,
      ‖c.relPos t s (z t) (z' t)‖ ≤ 3*r → t+s ∈ Icc a (a+J) ∧ ‖X (t+s)‖ ≤ Cv*r) :
    ∃ major : ℝ → ℝ≥0∞, Measurable major ∧
      (∀ t ∈ Icc a b, H.indicator (fun t => ENNReal.ofReal (B t+Gx t*bx t+Gv t*bv t)) t ≤ major t) ∧
      (∫⁻ t in Icc a b, major t) ≤ ENNReal.ofReal ((4*Λ)*(32*Cv/(N*r))) := by
  let shift : ℝ → ℝ := fun t => a+t
  let H' := shift ⁻¹' H
  have hin (t : ℝ) (ht : t ∈ Icc 0 (b-a)) : a+t ∈ Icc a b :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvel (s : ℝ) (hs : s ∈ Icc 0 J) : ‖V (a+s)-u‖ ≤ ‖u‖/2 :=
    hv (a+s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨major, hmeas, hdom, hbudget⟩ :=
    shortAvg_medium_weighted_window (c := c) (X := X ∘ shift) (V := V ∘ shift) (t₀ := a)
      (a := 0) (b := b-a) u hJ hCv hr hN hm hm1 hu hM hMU hMR hΛ
      (fun s => HasDerivAt.comp_const_add a s (hX (a+s))) hvel
      (z ∘ shift) (z' ∘ shift) H' (B ∘ shift) (Gx ∘ shift) (Gv ∘ shift) (bx ∘ shift) (bv ∘ shift)
      (fun t ht hH => hpair (a+t) (hin t ht) hH) (by
        intro t ht hH s hs hpos
        obtain ⟨hmem, hXb⟩ := htravel (a+t) (hin t ht) hH s hs hpos
        exact ⟨⟨by linarith [hmem.1], by linarith [hmem.2]⟩, by
          simpa only [Function.comp_apply, shift, ← add_assoc] using hXb⟩)
  refine ⟨fun t => major (t-a), hmeas.comp (measurable_id.sub_const a), ?_, ?_⟩
  · intro t ht
    have hrel : t-a ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    have heq : shift (t-a) = t := by dsimp [shift]; ring
    have h := hdom (t-a) hrel
    by_cases hH : t ∈ H
    · have hH' : t-a ∈ H' := by change shift (t-a) ∈ H; rwa [heq]
      simpa only [indicator_of_mem hH', indicator_of_mem hH, Function.comp_apply, heq] using h
    · simp only [indicator_of_notMem hH, zero_le]
  · have hp : MeasurePreserving (fun t : ℝ => t-a) volume volume :=
      measurePreserving_sub_right volume a
    have hpre : (fun t : ℝ => t-a) ⁻¹' Icc 0 (b-a) = Icc a b := by
      ext t
      change (t-a ∈ Icc 0 (b-a)) ↔ t ∈ Icc a b
      simp only [mem_Icc, sub_nonneg, sub_le_sub_iff_right]
    rw [← hpre, hp.setLIntegral_comp_preimage measurableSet_Icc hmeas]
    exact hbudget

end CoulombCutoff
