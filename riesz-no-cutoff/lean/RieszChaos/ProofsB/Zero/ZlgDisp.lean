module

public import RieszChaos.ProofsB.Zero.ZlgDeriv

/-! # Displacement, field bound and product-weight decay for the transported envelope (PLAN-ZERO Z5). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace ENNReal

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

/-- The product weight `P(z) = ((1+|x|²)^4 (1+|v|²)^4)⁻¹` on phase space. -/
noncomputable def zlgP (z : Phase) : ℝ := ((1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4)⁻¹

theorem zlg_X_bounds (z : Phase) :
    (1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4 ≤ (1 + ‖z‖) ^ 16 ∧
      (1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4 ≤ (1 + phaseNormSq z) ^ 8 := by
  have hz : ‖z‖ = max ‖z.1‖ ‖z.2‖ := Prod.norm_def z
  have ha : 0 ≤ ‖z.1‖ := norm_nonneg _
  have hb : 0 ≤ ‖z.2‖ := norm_nonneg _
  have hps : phaseNormSq z = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := rfl
  have hprod : (1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4 =
      ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4 := by ring
  rw [hprod]
  constructor
  · rw [hz]
    set M := max ‖z.1‖ ‖z.2‖ with hM
    have hM0 : 0 ≤ M := le_trans ha (le_max_left _ _)
    have ea : ‖z.1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha (le_max_left _ _) 2
    have eb : ‖z.2‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hb (le_max_right _ _) 2
    have h1 : (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) ≤ (1 + M) ^ 4 := by
      have e1 : (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) ≤ (1 + M ^ 2) * (1 + M ^ 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have e2 : (1 + M ^ 2) ≤ (1 + M) ^ 2 := by nlinarith
      have e3 : (1 + M ^ 2) * (1 + M ^ 2) ≤ (1 + M) ^ 2 * (1 + M) ^ 2 :=
        mul_le_mul e2 e2 (by positivity) (by positivity)
      calc (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) ≤ (1 + M ^ 2) * (1 + M ^ 2) := e1
        _ ≤ (1 + M) ^ 2 * (1 + M) ^ 2 := e3
        _ = (1 + M) ^ 4 := by ring
    calc ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4 ≤ ((1 + M) ^ 4) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ = (1 + M) ^ 16 := by ring
  · rw [hps]
    have h1 : (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) ≤
        (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg ‖z.2‖)]
    calc ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 4 ≤ ((1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ = (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) ^ 8 := by ring

/-- The field of the clamped Vlasov flow is bounded in terms of the Riesz field bound. -/
theorem zlg_field_norm {α T : ℝ} {f : ℝ → Phase → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α f r x‖ ≤ M)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) (y : Phase) :
    ‖CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f) r y‖ ≤ ‖y‖ + M := by
  have hc : CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f) r y =
      (velocity y, rieszField α f r (position y)) := by
    simp [CoulombCutoff.vlasovField, RieszChaos.FlatM4.pr_G, flowClamp_eq_of_mem hr, velocity,
      position]
  rw [hc, Prod.norm_def]
  refine max_le ?_ ?_
  · have hv : ‖y.2‖ ≤ ‖y‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    show ‖y.2‖ ≤ _
    linarith [norm_nonneg y]
  · exact (hM r hr _).trans (by linarith [norm_nonneg y])

/-- A uniform bound on the Riesz field on `[0,T+1]`. -/
theorem zlg_fieldBound {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α f r x‖ ≤ M := by
  obtain ⟨K, hK0, hK⟩ := zfl_exists_rieszFieldIter_bound hα h 0
  refine ⟨K, hK0, fun r hr x => ?_⟩
  have := hK r hr x
  rwa [norm_iteratedFDeriv_zero] at this

/-- Gronwall displacement bound: `‖Φ t 0 w‖ ≤ C (1 + ‖w‖)` uniformly on `[0,T+1]`. -/
theorem zlg_disp {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {φ : ℝ → ℝ → Phase → Phase}
    (hφflow : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField
      (RieszChaos.FlatM4.pr_G α T f)) φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖φ t 0 w‖ ≤ C * (1 + ‖w‖) := by
  obtain ⟨M, hM0, hM⟩ := zlg_fieldBound hα h
  refine ⟨(1 + M) * Real.exp (T + 1), by positivity, fun t ht w => ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  have hcont : ContinuousOn (fun r => φ r 0 w) (Icc 0 t) := fun r _ =>
    (hφflow.deriv 0 w r).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ico 0 t, HasDerivWithinAt (fun r => φ r 0 w)
      (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f) x (φ x 0 w)) (Ici x) x :=
    fun x _ => (hφflow.deriv 0 w x).hasDerivWithinAt
  have hstart : ‖(fun r => φ r 0 w) 0‖ ≤ ‖w‖ := by
    show ‖φ 0 0 w‖ ≤ ‖w‖
    rw [hφflow.self 0 w]
  have hbound : ∀ x ∈ Ico 0 t,
      ‖CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f) x (φ x 0 w)‖ ≤
        1 * ‖(fun r => φ r 0 w) x‖ + M := by
    intro x hx
    have hxI : x ∈ profileTimeInterval T := ⟨hx.1, by linarith [hx.2, ht1]⟩
    have := zlg_field_norm hM0 hM hxI (φ x 0 w)
    simp only [one_mul]
    linarith
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r => φ r 0 w)
    (f' := fun x => CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f) x (φ x 0 w))
    (δ := ‖w‖) (K := 1) (ε := M) (a := 0) (b := t) hcont hder hstart hbound t ⟨ht0, le_rfl⟩
  have hg : gronwallBound ‖w‖ 1 M (t - 0) = ‖w‖ * Real.exp t + M * (Real.exp t - 1) := by
    simp [gronwallBound]
  rw [hg] at key
  have he : Real.exp t ≤ Real.exp (T + 1) := Real.exp_le_exp.mpr ht1
  have he0 : 0 ≤ Real.exp t := (Real.exp_pos t).le
  have ha1 : (‖w‖ + M) * Real.exp t ≤ ((1 + ‖w‖) * (1 + M)) * Real.exp (T + 1) := by
    have hh : ‖w‖ + M ≤ (1 + ‖w‖) * (1 + M) := by nlinarith [norm_nonneg w]
    exact mul_le_mul hh he he0 (by positivity)
  have hfin : ‖w‖ * Real.exp t + M * (Real.exp t - 1) ≤ (1 + M) * Real.exp (T + 1) * (1 + ‖w‖) := by
    nlinarith [mul_nonneg hM0 he0]
  exact key.trans hfin

/-- Decay of `f_t` against the product weight, uniformly on `[0,T+1]`. -/
theorem zlg_f_decay {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z ≤ C * zlgP z := by
  obtain ⟨C, hC0, hC⟩ := h.schwartz.bound 0 16
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h1 := hC t ht z
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (h.nonnegative t ht z)] at h1
  have hjb : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
  have h16 : japaneseBracket z ^ 16 = (1 + phaseNormSq z) ^ 8 := by
    rw [show (16 : ℕ) = 2 * 8 from rfl, pow_mul, hjb]
  rw [h16] at h1
  have hps : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
  have hP8 : 0 < (1 + phaseNormSq z) ^ 8 := by positivity
  have hX := (zlg_X_bounds z).2
  have hXpos : 0 < (1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4 := by positivity
  have e2 : f t z ≤ C / (1 + phaseNormSq z) ^ 8 :=
    (le_div_iff₀ hP8).mpr (by linarith [mul_comm (f t z) ((1 + phaseNormSq z) ^ 8)])
  have e3 : C / (1 + phaseNormSq z) ^ 8 ≤ C / ((1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4) :=
    div_le_div_of_nonneg_left hC0 hXpos hX
  have e4 : C / ((1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4) = C * zlgP z := by
    rw [div_eq_mul_inv]
    rfl
  linarith

/-- Decay of the transported envelope `G_t` against the product weight, uniformly on `[0,T+1]`. -/
theorem zlg_G_decay {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      zlgG hα h g0 t z ≤ C * zlgP z := by
  obtain ⟨C16, hC16⟩ := hE.decay 0 16
  have hg16 : ∀ w : Phase, g0 w * (1 + ‖w‖) ^ 16 ≤ C16 := fun w => by
    have := hC16 w
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hE.pos w).le, mul_comm] at this
    exact this
  have hC16nn : 0 ≤ C16 := le_trans (by have := hE.pos 0; positivity) (hg16 0)
  obtain ⟨Cd, hCd0, hCd⟩ := zlg_disp hα h (zlgPhi_spec hα h).2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  refine ⟨(1 + Cd) ^ 16 * C16, by positivity, fun t ht z => ?_⟩
  have hcomp : zlgPhi hα h t 0 (zlgPhi hα h 0 t z) = z := by
    have := (zlgPhi_spec hα h).1.composition t ht 0 h0 t ht z
    rw [(zlgPhi_spec hα h).1.identity t ht z] at this
    exact this
  have hz1 : 1 + ‖z‖ ≤ (1 + Cd) * (1 + ‖zlgPhi hα h 0 t z‖) := by
    have := hCd t ht (zlgPhi hα h 0 t z)
    rw [hcomp] at this
    nlinarith [norm_nonneg (zlgPhi hα h 0 t z)]
  have hpow : (1 + ‖z‖) ^ 16 ≤ (1 + Cd) ^ 16 * (1 + ‖zlgPhi hα h 0 t z‖) ^ 16 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hz1 16
  have hGw : g0 (zlgPhi hα h 0 t z) * (1 + ‖z‖) ^ 16 ≤ (1 + Cd) ^ 16 * C16 := by
    calc g0 (zlgPhi hα h 0 t z) * (1 + ‖z‖) ^ 16
        ≤ g0 (zlgPhi hα h 0 t z) * ((1 + Cd) ^ 16 * (1 + ‖zlgPhi hα h 0 t z‖) ^ 16) :=
          mul_le_mul_of_nonneg_left hpow (hE.pos _).le
      _ = (1 + Cd) ^ 16 * (g0 (zlgPhi hα h 0 t z) * (1 + ‖zlgPhi hα h 0 t z‖) ^ 16) := by ring
      _ ≤ (1 + Cd) ^ 16 * C16 := mul_le_mul_of_nonneg_left (hg16 _) (by positivity)
  have hX := (zlg_X_bounds z).1
  have hXpos : 0 < (1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4 := by positivity
  show g0 (zlgPhi hα h 0 t z) ≤ (1 + Cd) ^ 16 * C16 * ((1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hXpos]
  calc g0 (zlgPhi hα h 0 t z) * ((1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4)
      ≤ g0 (zlgPhi hα h 0 t z) * (1 + ‖z‖) ^ 16 :=
        mul_le_mul_of_nonneg_left hX (hE.pos _).le
    _ ≤ (1 + Cd) ^ 16 * C16 := hGw

end RieszChaos
