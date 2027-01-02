module

public import VPFPChaos.Tracking.BackwardRefData
public import VPFPChaos.Tracking.Core.Unique.Repr
public import VPFPChaos.Tracking.A4.FlowAdapter
public import VPFPChaos.Tracking.H4.H4InitialTransfer

/-!
# H4 closing: the velocity gradient `G` is the A4 gradient of the reference flow

For a backward solution `(u, G)` of the `trkH4_Backward` predicate with terminal value
`u t = J_a(y₀, ·)`, the representation `trkC_backward_repr` gives `u s` as the integral of
`J_a` along the canonical flow, and `G = ∇_v u`. Hence `G s z` equals `trkA4_G` for the
A4-style flow `trkP3_flowA4` built from the field data of `trkP3_RefData`.

Main declaration: `trkH4f_G_eq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3 VPFPChaos.Tracking.A4
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Core

/-- The P3 mollifier predicate of an H4 mollifier. -/
lemma trkH4f_mollifier_toP3 {φ : Pos → ℝ} (h : trkH4_Mollifier φ) : trkP3_Mollifier φ :=
  ⟨h.nonneg, h.radial, h.contDiff, h.support, h.integral⟩

/-- `trkH4` and `trkP3` agree on the constants `a` and the functions `J_a`. -/
lemma trkH4f_a_eq (N : ℕ) : trkH4_a N = trkP3_a N := rfl

lemma trkH4f_Ja_eq (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (jc : Fin 3) :
    trkH4_Ja φ a y x jc = trkP3_Ja φ a y x jc := rfl

/-- **Item (d).** The velocity gradient of a backward solution with terminal value `J_a(y₀,·)`
is the A4 gradient of the canonical flow, for every `s ∈ [0,t]`. -/
theorem trkH4f_G_eq {T C0 m κ ν C₀' : ℝ} {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hN : 2 ≤ N)
    {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH4_Backward ν t E u Gfun)
    (y0 : Pos) (jc0 : Fin 3)
    (hu : ∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0) :
    ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      Gfun s z = trkA4_G φ (trkH4_a N) W
        (trkP3_flowA4 (trkA4_fieldData hT.le (trkP3_RefData_field_measurable hD)
          hD.field_le hD.field_lip) hT.le hν0) s t y0 jc0 z := by
  rw [trkH4f_a_eq N]
  intro s hs z
  have ha : 0 < trkP3_a N := trkP3_a_pos hN
  have hFld := trkA4_fieldData hT.le (trkP3_RefData_field_measurable hD) hD.field_le hD.field_lip
  have hterm : ∀ z : Phase, u t z = trkP3_Ja φ (trkP3_a N) y0 z.1 jc0 := fun z => by
    rw [hu z]; rfl
  have hrep := trkC_backward_repr hT hν0 hν1 hFld hD.E_smooth hD.E_deriv_bounded hD.wiener ht
    hB (trkH4f_mollifier_toP3 hφ) ha y0 jc0 hterm
  have hs' : s ∈ Icc (0 : ℝ) t := hs
  rw [hB.grad_eq s z]
  unfold trkA4_G
  congr 1
  funext v
  rw [hrep s hs' (z.1, v)]
  unfold trkA4_u
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [trkP3_Ja_eq_A4]
  have hΦt : (trkP3_flowA4 hFld hT.le hν0 s t (z.1, v) w) t =
      trkS2_flowMap hFld hT.le hν0 w s t (z.1, v) := by
    simp only [trkP3_flowA4_apply, trkP3_flowMap_eq_refFlow hFld hT.le hν0
      (s := s) (t := t) ⟨hs'.1, hs'.2.trans ht.2⟩ ⟨hs'.2, ht.2⟩ (z.1, v) w]
  rw [hΦt]

end VPFPChaos.Tracking.H4.Close
