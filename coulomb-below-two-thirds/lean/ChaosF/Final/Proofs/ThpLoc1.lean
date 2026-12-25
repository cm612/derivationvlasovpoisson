module

public import ChaosF.Final.Proofs.ThpAp1
public import CoulombCutoff.Infra.VP.LocalClass

/-! # Job T2, part 1: local data with tail bounds (no logarithms)

Tail versions of the Part A definitions of the local theory (`LocalClass`, `Continuation`):
* `IsLocalDatum'`: `IsLocalDatum` with `grad_log_bdd` replaced by the tail bound `grad_le`
  on `Df` itself (`‖Df‖ ≤ B₁ e^{-c|v|}`);
* `IsLEClass'`: `IsLEClass` with `log_holder` replaced by the Hölder bound on `f` itself,
  weighted by `e^{-c|v|}`;
* `TheTail.isLocalDatum'`: a tail datum is a local datum (one line);
* `thp_isLocalDatum_of_solutionOn`: the restart lemma (Part A `isLocalDatum_of_solutionOn`), with
  the gradient bound of the time slice as a hypothesis, as in Part A.

`clampLE` and the other log-free Part A lemmas are imported, not copied. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology

/-- Local datum with tail bounds (Part A `IsLocalDatum`, `grad_log_bdd` ↦ `grad_le`). -/
structure IsLocalDatum' (A c : ℝ) (fin : Phase → ℝ) : Prop where
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- Positivity. -/
  pos : ∀ z, 0 < fin z
  /-- `C¹` regularity. -/
  contDiff : ContDiff ℝ 1 fin
  /-- Integrability. -/
  integrable : Integrable fin
  /-- Unit mass. -/
  integral_eq_one : ∫ z, fin z = 1
  /-- Pointwise exponential velocity tail. -/
  le_exp : ∀ z, fin z ≤ A * Real.exp (-(c * ‖z.2‖))
  /-- `‖Df‖ ≤ B₁ e^{-c|v|}` (qualitative constant `B₁`). -/
  grad_le : ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ fin z‖ ≤ B₁ * Real.exp (-(c * ‖z.2‖))

/-- A tail datum is a local datum (`C²` gives `C¹`; the gradient tail is `grad_le`). -/
theorem TheTail.isLocalDatum' {c A G : ℝ} {fin : Phase → ℝ} (h : TheTail c A G fin) :
    IsLocalDatum' A c fin :=
  ⟨h.c_pos, h.pos, h.contDiff.of_le (by norm_num), h.integrable, h.integral_eq_one, h.le_exp,
    ⟨G, h.grad_le⟩⟩

/-- The iteration class of the tail local theory (Part A `IsLEClass`): `log_holder` is replaced
by the Hölder bound of `f` itself, weighted by the tail `e^{-c|v|}`; `H₀ ≥ 0` is recorded. -/
structure IsLEClass' (δ A c H₀ α : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Clamped in time. -/
  clamp : ∀ t, f t = f (clampLE δ t)
  /-- Joint continuity. -/
  continuous : Continuous (fun p : ℝ × Phase => f p.1 p.2)
  /-- Positivity. -/
  pos : ∀ t z, 0 < f t z
  /-- Tail: displacement at most `1` from a datum with tail `A e^{-c|v|}`. -/
  le_exp : ∀ t z, f t z ≤ A * Real.exp (-(c * max 0 (‖z.2‖ - 1)))
  /-- Integrability. -/
  integrable : ∀ t, Integrable (f t)
  /-- Unit mass. -/
  integral_eq_one : ∀ t, ∫ z, f t z = 1
  /-- The Hölder constant is nonnegative. -/
  H₀_nonneg : 0 ≤ H₀
  /-- Hölder bound of `f_t` at distance `≤ 1`, weighted by the tail (replaces `log_holder`). -/
  holder : ∀ t (z z' : Phase), ‖z - z'‖ ≤ 1 →
    |f t z - f t z'| ≤ H₀ * Real.exp (-(c * ‖z.2‖)) * ‖z - z'‖ ^ α

/-- Restart lemma (Part A `isLocalDatum_of_solutionOn`): the time-`t` slice of a classical solution
with tail datum `TheTail c M B` is a local datum with constant `A` depending only on
`ω, T, c, M, B`, provided its gradient is tail-bounded. -/
theorem thp_isLocalDatum_of_solutionOn {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T c M B : ℝ) :
    ∃ A : ℝ, ∀ (J : Set ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ),
      TheTail c M B fin → IsClassicalVPSolutionOn ω J f → (0 : ℝ) ∈ J → t ∈ J → 0 ≤ t →
      t ≤ T → f 0 = fin →
      (∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ B₁ * Real.exp (-(c * ‖z.2‖))) →
      IsLocalDatum' A c (f t) := by
  obtain ⟨C, hC⟩ := vpFlowOn_apriori hω T c M B
  obtain ⟨A₀, hA₀0, hA₀⟩ := TheTail.exists_le_exp c M B
  refine ⟨A₀ * Real.exp (c * (|C| * |T|)), fun J fin f t hfin hf h0 ht ht0 htT hf0 hB₁ => ?_⟩
  have hc := hfin.c_pos
  obtain ⟨G, φ, hfl⟩ := exists_vpFlowOn hf h0 ht ht0 hf0
  have htI : t ∈ Icc 0 t := ⟨ht0, le_rfl⟩
  -- velocity displacement on `[0, t]`: `‖E_s‖ ≤ C` there
  have hdisp : DispLe φ t (|C| * |T|) := by
    intro s hs z
    have hd' : ∀ r, HasDerivAt (fun r => (φ r 0 z).2) (G r (φ r 0 z).1) r := fun r =>
      (hfl.deriv 0 z r).snd
    have hd : ∀ r ∈ Icc 0 s,
        HasDerivWithinAt (fun r => (φ r 0 z).2) (G r (φ r 0 z).1) (Icc 0 s) r :=
      fun r _ => (hd' r).hasDerivWithinAt
    have hbd : ∀ r ∈ Ico 0 s, ‖G r (φ r 0 z).1‖ ≤ |C| := by
      intro r hr
      have hr' : r ∈ Icc 0 t := ⟨hr.1, hr.2.le.trans hs.2⟩
      rw [hfl.field_eq r hr']
      exact (hC fin f t G φ hfin hfl htT r hr' _).2.trans (le_abs_self C)
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd s ⟨hs.1, le_rfl⟩
    simp only [hfl.self, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hs.2.trans (htT.trans (le_abs_self T)))
      (abs_nonneg C))
  have htail := hfl.le_exp_of_dispLe hA₀0.le (hA₀ fin hfin) hc.le le_rfl hdisp t htI
  have hft : f t = fin ∘ φ 0 t := funext fun z => hfl.transport t htI z
  refine ⟨hc, fun z => ?_, ?_, hf.integrable t ht, ?_, fun z => ?_, hB₁⟩
  · rw [hft]; exact hfin.pos _
  · -- `C¹` of the slice, from joint `C¹` on the open set `J × Phase`
    have hopen : IsOpen (J ×ˢ (univ : Set Phase)) := hf.isOpen.prod isOpen_univ
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
      hf.contDiffOn.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ z⟩)
    exact h1.comp z (contDiffAt_const.prodMk contDiffAt_id)
  · rw [hft]
    exact ((hfl.measurePreserving 0 t).integral_comp (hfl.measurableEmbedding 0 t) fin).trans
      hfin.integral_eq_one
  · refine (htail z).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA₀0.le
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := le_max_right 0 (‖z.2‖ - |C| * |T|)
    nlinarith

end CoulombCutoff.Thp
