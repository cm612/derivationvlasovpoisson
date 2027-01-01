module

public import VPFPChaos.Tracking.Interface.A4
public import VPFPChaos.Tracking.S2.RefFlow
public import VPFPChaos.Tracking.S2.SpatialDensityFlow

/-!
# A4 support: adapter from the A4 reference flow to the S2 canonical flow

The frozen A4 interface quantifies over a path-valued family
`Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase` whose paths solve the fixed-noise
reference equation (`trkA4_Flow`).  The S2 block has already constructed the canonical
fixed-noise flow and proved uniqueness.  This file builds the bridge between the two:
from the A4 hypotheses we assemble the S2 field data, read `trkA4_Flow` as an S2 flow
equation for the endpoint map, and transport the S2 uniqueness/Lipschitz/bijectivity
statements to `Φ`.  No reference equation, volume-preservation or C¹-flow result is
reproved here.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- The A4 reference equation is the S2 reference equation (same fields, in the same
order). -/
lemma trkA4_toS2IsRefFrom {ν : ℝ} {E : ℝ → Pos → Pos} {s t : ℝ} {z : Phase}
    {w : C(ℝ≥0, Pos)} {γ : ℝ → Phase} (h : trkA4_IsRefFrom ν E s t z w γ) :
    trkS2IsRefFrom ν E s t z w γ :=
  ⟨h.continuousOn, h.integrable, h.start, h.position, h.velocity⟩

/-- The A4 hypotheses on the field give the S2 Carathéodory field data: bounded,
Lipschitz in `x`, continuous in `x`, and measurable in time at every fixed `x`. -/
lemma trkA4_fieldData {T C₀ : ℝ} (hT : 0 ≤ T) {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) :
    trkS2_FieldData T C₀ E := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT⟩ 0)
  refine ⟨hE_bdd, hE_lip, ?_, ?_⟩
  · intro t ht
    have hLip : LipschitzWith ⟨C₀, hC₀⟩ (E t) := by
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      exact hE_lip t ht x y
    exact hLip.continuous
  · intro x
    have hpair : Measurable (fun t : ℝ => (t, x)) :=
      measurable_id.prodMk measurable_const
    simpa [Function.comp_def] using hE_meas.comp hpair

/-- The endpoint map of an A4 path-valued flow: `trkA4_end Φ p s t z` is the phase at
time `t` of the path `Φ s t z p`. -/
noncomputable def trkA4_end
    (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase)
    (p : C(ℝ≥0, Pos)) (s t : ℝ) (z : Phase) : Phase :=
  (Φ s t z p) t

/-- The A4 flow, read through its endpoint map, satisfies the S2 reference flow
equation. -/
lemma trkA4_flowToS2FlowEq {ν T : ℝ} {E : ℝ → Pos → Pos}
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) :
    trkS2FlowEq ν E T (trkA4_end Φ) := by
  intro p s t hs hst htT z
  refine ⟨Φ s t z p, trkA4_toS2IsRefFrom (hΦ.isRefFrom s t hs hst htT z p), ?_⟩
  rfl

/-- Any A4 flow agrees with the S2 canonical fixed-noise flow in its endpoint map. -/
theorem trkA4_end_eq_flowMap {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (z : Phase) :
    trkA4_end Φ p s t z =
      trkS2_flowMap (trkA4_fieldData hT hE_meas hE_bdd hE_lip) hT hν p s t z := by
  have hEdata : trkS2_FieldData T C₀ E := trkA4_fieldData hT hE_meas hE_bdd hE_lip
  have hEq := trkS2_flowEq_eq_flowMap hEdata hT hν (trkA4_flowToS2FlowEq hΦ) p hs hst htT
  exact congrFun hEq z

/-- The A4 endpoint map is uniformly Lipschitz in the initial phase. -/
lemma trkA4_end_lipschitz {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : Phase,
      ‖trkA4_end Φ p s t z₁ - trkA4_end Φ p s t z₂‖ ≤ C * ‖z₁ - z₂‖ := by
  have hEdata : trkS2_FieldData T C₀ E := trkA4_fieldData hT hE_meas hE_bdd hE_lip
  exact trkS2_flowEq_lipschitz hEdata hν hT (trkA4_flowToS2FlowEq hΦ) p hs hst htT

/-- The A4 endpoint map is continuous in the initial phase. -/
lemma trkA4_end_continuous {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Continuous (trkA4_end Φ p s t) := by
  have hEdata : trkS2_FieldData T C₀ E := trkA4_fieldData hT hE_meas hE_bdd hE_lip
  exact trkS2_flowEq_continuous hEdata hν hT (trkA4_flowToS2FlowEq hΦ) p hs hst htT

/-- The A4 endpoint map is a bijection of phase space. -/
lemma trkA4_end_bijective {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Function.Bijective (trkA4_end Φ p s t) := by
  have hEdata : trkS2_FieldData T C₀ E := trkA4_fieldData hT hE_meas hE_bdd hE_lip
  exact trkS2_flowEq_bijective hEdata hν hT (trkA4_flowToS2FlowEq hΦ) p hs hst htT

/-- The backward velocity-shift bound for the A4 flow: the initial velocity is
recovered from the endpoint velocity and the noise increment up to `C₀ (t-s)`. -/
lemma trkA4_end_velocity_shift {T C₀ ν : ℝ}
    (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (z : Phase) :
    ‖z.2 - ((trkA4_end Φ p s t z).2 - trkS2_noise ν p s t)‖ ≤ C₀ * (t - s) := by
  exact trkS2_flowEq_velocity_shift hC₀ hE_bdd (trkA4_flowToS2FlowEq hΦ) p hs hst htT z

/-- The A4 reference flow is time-local: the path `Φ s t z p` restricted to `[s,r]`
solves the reference equation from `s` to `r`. -/
lemma trkA4_restrict_isRefFrom {ν : ℝ} {E : ℝ → Pos → Pos} {s r t : ℝ} {z : Phase}
    {p : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hγ : trkA4_IsRefFrom ν E s t z p γ) (hsr : s ≤ r) (hrt : r ≤ t) :
    trkA4_IsRefFrom ν E s r z p γ := by
  refine ⟨hγ.continuousOn.mono (Icc_subset_Icc le_rfl hrt), ?_, hγ.start, ?_, ?_⟩
  · exact hγ.integrable.mono_set (by
      rw [uIcc_of_le hsr, uIcc_of_le (hsr.trans hrt)]
      exact Icc_subset_Icc le_rfl hrt)
  · intro u hu
    exact hγ.position u ⟨hu.1, hu.2.trans hrt⟩
  · intro u hu
    exact hγ.velocity u ⟨hu.1, hu.2.trans hrt⟩

end VPFPChaos.Tracking.A4
