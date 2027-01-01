module

public import VPFPChaos.Tracking.A4.A4U2PsiReduction
public import VPFPChaos.Tracking.A4.A4Residuals
public import VPFPChaos.Tracking.A4.UniformBackward
public import VPFPChaos.Tracking.A4.A4Arithmetic

/-!
# A4 support: the Dynkin/ψ route to the second `U` branch

The paper proves `‖G(s)‖ ≤ C a⁻² / √(ν (t-s))` by integrating the differentiated
backward equation along the process and applying Cauchy–Schwarz to the pointwise
energy identity.  This file isolates those two Dynkin identities as the single
predicate `trkA4_DynkinU2Inputs` and proves that it implies the exact frozen
`trkA4_U2Branch` through the real-analytic lemma `trkA4_psi_energy_bound`.

The quantities along the process started at `z` at time `s` are
`trkA4_pathG φ a W Φ s t y k z u = √(∫_W ‖G(s+u, Z_{s+u})‖² dW)`, where
`Z_{s+u} = trkA4_end Φ w s (s+u) z`.  The predicate requires
* the differentiated-equation estimate
  `‖G(s)‖ ≤ (2/h) ∫_0^h A + C₀ ∫_0^h (u(h-u)/h) A`,
* the pointwise energy identity `2ν ∫_0^h A² ≤ (C a⁻²)²`,
* and the interval integrability of `A` and `A²`.

Both are statements about the same A4 flow; their proof (smooth approximation of the
field plus killed Dynkin) is the remaining analytic obligation.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The process slice `A(u) = √(∫_W ‖G(s+u, Z_{s+u})‖² dW)` along the flow started
at `z` at time `s`, with terminal time `t`. -/
noncomputable def trkA4_pathG (φ : Pos → ℝ) (a : ℝ)
    (W : Measure C(ℝ≥0, Pos))
    (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase)
    (s t : ℝ) (y : Pos) (k : Fin 3) (z : Phase) (u : ℝ) : ℝ :=
  Real.sqrt (∫ w : C(ℝ≥0, Pos),
    (‖trkA4_G φ a W Φ (s + u) t y k (trkA4_end Φ w s (s + u) z)‖) ^ 2 ∂W)

/-- The two Dynkin/backward-equation inputs to the second `U` branch, with the
exact quantifier order needed by `trkA4_U2Branch`. -/
def trkA4_DynkinU2Inputs : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
          ∀ s : ℝ, 0 ≤ s → s < t → ∀ z : Phase,
            let a := trkA4_a N
            let h := t - s
            let A : ℝ → ℝ := trkA4_pathG φ a W Φ s t y k z
            IntervalIntegrable A volume 0 h ∧
            IntervalIntegrable (fun u : ℝ => A u ^ 2) volume 0 h ∧
            ‖trkA4_G φ a W Φ s t y k z‖ ≤
              (2 / h) * (∫ u in (0 : ℝ)..h, A u) +
                C₀ * (∫ u in (0 : ℝ)..h, ((u * (h - u)) / h) * A u) ∧
            2 * ν * (∫ u in (0 : ℝ)..h, A u ^ 2) ≤ (C * ((a) ^ 2)⁻¹) ^ 2

/-- **Dynkin/ψ reduction.** The two pointwise Dynkin inputs `trkA4_DynkinU2Inputs`
imply the frozen second branch `trkA4_U2Branch`. -/
theorem trkA4_U2Branch_of_dynkinU2Inputs (hD : trkA4_DynkinU2Inputs) :
    trkA4_U2Branch := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨CD, hCDpos, hCD⟩ := hD T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨CU, hCU0, hU⟩ := trkA4_G_norm_le_h_uniform hφ T C₀ hT.le
  let K : ℝ := Real.sqrt 2 + |C₀| * T ^ 2 / (4 * Real.sqrt 2)
  let C : ℝ := max (K * CD) CU + 1
  have hKpos : 0 < K := by
    have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : 0 ≤ |C₀| * T ^ 2 / (4 * Real.sqrt 2) := by
      have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
      positivity
    dsimp [K]; linarith
  have hCpos : 0 < C := by
    have h1 : 0 ≤ K * CD := mul_nonneg hKpos.le hCDpos.le
    have h2 : 0 ≤ CU := hCU0
    have := le_max_left (K * CD) CU
    dsimp [C]; linarith
  have hCgeKCD : K * CD ≤ C := by
    have := le_max_left (K * CD) CU
    dsimp [C]; linarith
  have hCgeCU : CU ≤ C := by
    have := le_max_right (K * CD) CU
    dsimp [C]; linarith
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT s hs hst z
  let a : ℝ := trkA4_a N
  have ha : 0 < a := trkA4_a_pos hN
  by_cases hst_eq : s = t
  · subst hst_eq
    have h1 := hU ν hν.le E hE_meas hE_bdd hE_lip W hW Φ hΦ s s hs le_rfl htT y k a ha z
    have hzero : ‖trkA4_G φ a W Φ s s y k z‖ ≤ 0 := by simpa using h1
    have hR : C * (((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (s - s))) = 0 := by simp
    rw [hR]
    exact hzero
  · have hlt : s < t := lt_of_le_of_ne hst hst_eq
    have hpos : 0 < t - s := sub_pos.mpr hlt
    let h : ℝ := t - s
    let A : ℝ → ℝ := trkA4_pathG φ a W Φ s t y k z
    obtain ⟨hAint, hA2int, hpsiG, hen⟩ :=
      hCD ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT s hs hlt z
    have hAnn : ∀ u ∈ Icc (0 : ℝ) h, 0 ≤ A u := by
      intro u hu
      dsimp [A, trkA4_pathG]
      exact Real.sqrt_nonneg _
    have hG_le : ‖trkA4_G φ a W Φ s t y k z‖ ≤
        (2 / h) * (∫ u in (0 : ℝ)..h, A u) +
          C₀ * (∫ u in (0 : ℝ)..h, ((u * (h - u)) / h) * A u) := by
      simpa [Real.norm_eq_abs] using hpsiG
    have hL : 0 ≤ CD * ((a) ^ 2)⁻¹ := by
      have ha2 : 0 ≤ (a ^ 2)⁻¹ := by positivity
      exact mul_nonneg hCDpos.le ha2
    have hpsi := trkA4_psi_energy_bound (C₀ := C₀) (T := T) (h := h) (ν := ν)
      (L := CD * ((a) ^ 2)⁻¹) (G0 := ‖trkA4_G φ a W Φ s t y k z‖)
      (by have hC₀ : 0 ≤ C₀ := by
            have := hE_bdd 0 ⟨le_rfl, hT.le⟩ 0
            exact (norm_nonneg (E 0 0)).trans this
          exact hC₀)
      (by dsimp [h]; exact hpos) (by dsimp [h]; linarith) hν hL hAint hA2int hAnn
      (by
        have hm : |‖trkA4_G φ a W Φ s t y k z‖| =
            ‖trkA4_G φ a W Φ s t y k z‖ := abs_of_nonneg (norm_nonneg _)
        rw [hm]; exact hG_le)
      (by simpa [h] using hen)
    -- rewrite the bound to the frozen shape `C * (a ^ 2)⁻¹ / √(ν (t-s))`
    have hfinal : ‖trkA4_G φ a W Φ s t y k z‖ ≤
        C * (((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
      have hpsi' : ‖trkA4_G φ a W Φ s t y k z‖ ≤
          (Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2)) *
            (CD * ((a) ^ 2)⁻¹) / Real.sqrt (ν * h) := by
        have hm : |‖trkA4_G φ a W Φ s t y k z‖| =
            ‖trkA4_G φ a W Φ s t y k z‖ := abs_of_nonneg (norm_nonneg _)
        rw [← hm]
        exact hpsi
      have h1 : ‖trkA4_G φ a W Φ s t y k z‖ ≤
          K * (CD * ((a) ^ 2)⁻¹) / Real.sqrt (ν * h) := by
        have hKle : Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2) ≤ K := by
          dsimp [K]
          have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
          have habs : C₀ ≤ |C₀| := le_abs_self C₀
          have hden : 0 < 4 * Real.sqrt 2 := by positivity
          have h1' : C₀ * T ^ 2 / (4 * Real.sqrt 2) ≤
              |C₀| * T ^ 2 / (4 * Real.sqrt 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habs hT2) hden.le
          linarith
        have hLnn : 0 ≤ CD * ((a) ^ 2)⁻¹ := hL
        have hsqrtpos : 0 < Real.sqrt (ν * h) := by
          have hhpos : 0 < h := by dsimp [h]; exact hpos
          exact Real.sqrt_pos.mpr (mul_pos hν hhpos)
        have hcoef : (Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2)) *
              (CD * ((a) ^ 2)⁻¹) ≤ K * (CD * ((a) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hKle hLnn
        calc ‖trkA4_G φ a W Φ s t y k z‖
            ≤ (Real.sqrt 2 + C₀ * T ^ 2 / (4 * Real.sqrt 2)) *
                (CD * ((a) ^ 2)⁻¹) / Real.sqrt (ν * h) := hpsi'
          _ ≤ K * (CD * ((a) ^ 2)⁻¹) / Real.sqrt (ν * h) :=
              div_le_div_of_nonneg_right hcoef hsqrtpos.le
      have h2 : K * (CD * ((a) ^ 2)⁻¹) / Real.sqrt (ν * h) =
          (K * CD) * ((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (t - s)) := by
        dsimp [h, a]
        ring
      rw [h2] at h1
      have h3 : (K * CD) * ((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (t - s)) ≤
          C * ((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (t - s)) := by
        have hsqrtpos : 0 < Real.sqrt (ν * (t - s)) :=
          Real.sqrt_pos.mpr (mul_pos hν hpos)
        have h4 : (K * CD) * ((trkA4_a N) ^ 2)⁻¹ ≤
            C * ((trkA4_a N) ^ 2)⁻¹ := by
          have hnn : 0 ≤ ((trkA4_a N) ^ 2)⁻¹ := by positivity
          exact mul_le_mul_of_nonneg_right hCgeKCD hnn
        exact div_le_div_of_nonneg_right h4 hsqrtpos.le
      simpa [mul_div_assoc] using h1.trans h3
    exact hfinal

end VPFPChaos.Tracking.A4
