module

public import VPFPChaos.Tracking.X2.X2SignedStoppedDefs

/-!
# X2: setup estimates for the stopped signed Dynkin identity

Measurability and elementary bounds for the time-dependent coefficients used in
the stopped signed Dynkin argument.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

section Setup
variable {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
  {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
  (hS : StoppedSys hk σ ν W ζ Z b C M)
  {ψ : (Fin k → Phase) → ℝ} (hψ : IsC3b ψ K)
  {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
  (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
  (hcb : ∀ u p, |c u p| ≤ Cc)
  {A : ℝ≥0 → Samp U N → ℝ}
  (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
  (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))

include hAdef hcb hCc in
/-- Elementary bound `|A r p| ≤ Cc * r` on the cumulative signed rate. -/
lemma trkX2_signed_hA_bound :
    ∀ r p, |A r p| ≤ Cc * (r : ℝ) := by
  intro r p
  rw [hAdef p r]
  have hg_bd : ∀ u : ℝ, |(if live (ζ p) u then c u.toNNReal p else 0)| ≤ Cc := by
    intro u
    split_ifs with h
    · exact hcb u.toNNReal p
    · simpa using hCc
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (r : ℝ)) (C := Cc)
    (f := fun u : ℝ => (if live (ζ p) u then c u.toNNReal p else 0))
    (fun u _ => by rw [Real.norm_eq_abs]; exact hg_bd u)
  simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg r.2] using hni

include hS in
/-- Joint measurability of `u ↦ stopClock(u⁺)`. -/
lemma trkX2_signed_hjoint_S :
    Measurable fun q : ℝ × Samp U N => trkX2_stopClock hk hS q.1.toNNReal q.2 := by
  have hζm : Measurable ζ := trkX2_measurable_stopTime' hS.stop
  have hfun : (fun q : ℝ × Samp U N => trkX2_stopClock hk hS q.1.toNNReal q.2)
      = fun q => (min ((q.1.toNNReal : ℝ≥0) : ℝ≥0∞) (ζ q.2)).toReal := by
    funext q
    exact trkX2_stopClock_eq_min hk hS q.1.toNNReal q.2
  rw [hfun]
  refine ENNReal.measurable_toReal.comp ?_
  exact ((measurable_real_toNNReal.comp measurable_fst).coe_nnreal_ennreal).min
    (hζm.comp measurable_snd)

include hS hCc hcm hcb hAdef hAad in
/-- Joint measurability of `u ↦ A(u⁺)`. -/
lemma trkX2_signed_hjoint_A :
    Measurable fun q : ℝ × Samp U N => A q.1.toNNReal q.2 := by
  let x0 : ℝ := max Cc 0
  let κ := trkX2_killRate_shift hS hCc hcm hcb hAdef hAad (x := x0) le_rfl
  have hjoint_A' : Measurable fun q : ℝ × Samp U N =>
      (fun r p => A r p + x0 * trkX2_stopClock hk hS r p) q.1.toNNReal q.2 :=
    Dynkin.measurable_jointA κ
  have hjoint_S : Measurable fun q : ℝ × Samp U N =>
      trkX2_stopClock hk hS q.1.toNNReal q.2 := trkX2_signed_hjoint_S hS
  have h := hjoint_A'.sub (hjoint_S.const_mul x0)
  convert h using 1
  funext q
  simp only [Pi.sub_apply]
  ring

include hcm in
/-- Joint measurability of `u ↦ c(u⁺)`. -/
lemma trkX2_signed_hjoint_c :
    Measurable fun q : ℝ × Samp U N => c q.1.toNNReal q.2 :=
  hcm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

include hS in
/-- Joint measurability of `u ↦ Z(u⁺)`. -/
lemma trkX2_signed_hjoint_Z :
    Measurable fun q : ℝ × Samp U N => Z q.1.toNNReal q.2 :=
  Dynkin.measurable_jointZ hS

include hS hψ in
/-- Joint measurability of `u ↦ genK(Z(u⁺), b(u⁺))`. -/
lemma trkX2_signed_hjoint_gen :
    Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) :=
  Dynkin.measurable_jointGen hS hψ

include hS hψ in
/-- Joint measurability of `u ↦ ψ(Z(u⁺))`. -/
lemma trkX2_signed_hjoint_ψ :
    Measurable fun q : ℝ × Samp U N => ψ (Z q.1.toNNReal q.2) :=
  hψ.contDiff.continuous.measurable.comp (trkX2_signed_hjoint_Z hS)

include hS in
/-- Joint measurability of the live event in `(u, p)`. -/
lemma trkX2_signed_hlive :
    MeasurableSet {q : ℝ × Samp U N | live (ζ q.2) q.1} :=
  trkX2_measurableSet_live_real hS.stop

/-- Measurability of the time-interval event `(s,t]`. -/
lemma trkX2_signed_hInT (s t : ℝ≥0) :
    MeasurableSet {q : ℝ × Samp U N | q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ)} :=
  measurable_fst measurableSet_Ioc

end Setup

end VPFPChaos.Tracking.X2
