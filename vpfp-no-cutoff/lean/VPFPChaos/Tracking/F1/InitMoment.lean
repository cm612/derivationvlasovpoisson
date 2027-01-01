module

public import VPFPChaos.Tracking.F1.InitPair

/-!
# Block F1: centred-sum moment estimates for the initial restriction

This file proves the fourth-moment tail bound for sums of centered copies of the
truncated kernel around a fixed centre, with the explicit constant `trkF1_centerKfar`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A measurable bounded function is integrable for a finite measure. -/
private lemma trkF1_integrable_of_bound' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hC x

/-- Fourth-moment tail bound for a sum of centered copies of a bounded measurable function. -/
private theorem trkF1_centered_sum_tail {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (g : α → ℝ) (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hgb : ∀ y, |g y| ≤ B) (hmean : ∫ y, g y ∂ν = 0)
    (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin d => ν)
        {z : Fin d → α | t ≤ trkF1_partSum (m := d) g z}
      ≤ ENNReal.ofReal (((d : ℝ) * (∫ y, g y ^ 4 ∂ν)
          + 3 * (d : ℝ) * ((d : ℝ) - 1) * (∫ y, g y ^ 2 ∂ν) ^ 2) / t ^ 4) := by
  classical
  let μ : Measure (Fin d → α) := Measure.pi fun _ : Fin d => ν
  let S : (Fin d → α) → ℝ := fun z => trkF1_partSum (m := d) g z
  have hSmeas : Measurable S := by
    unfold S trkF1_partSum
    exact Finset.measurable_sum _ fun j _ => hg.comp (measurable_pi_apply j)
  have habs : ∀ z, |S z| ≤ (d : ℝ) * B := by
    intro z
    calc |S z| ≤ ∑ j : Fin d, |g (z j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, B := Finset.sum_le_sum fun j _ => hgb (z j)
      _ = (d : ℝ) * B := by simp
  have hS4_int : Integrable (fun z : Fin d → α => (S z) ^ 4) μ := by
    refine trkF1_integrable_of_bound' ((hSmeas.pow_const 4)) (C := ((d : ℝ) * B) ^ 4) ?_
    intro z
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg (S z)) (habs z) 4
  have hnn : ∀ z : Fin d → α, 0 ≤ (S z) ^ 4 := fun z => by positivity
  set E : ℝ := (d : ℝ) * (∫ y, g y ^ 4 ∂ν)
    + 3 * (d : ℝ) * ((d : ℝ) - 1) * (∫ y, g y ^ 2 ∂ν) ^ 2 with hEdef
  have hIntEq : ∫ z : Fin d → α, (S z) ^ 4 ∂μ = E := by
    exact (trkF1_moment_identities ν g hg hB hgb hmean d).2.2
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun z => (S z) ^ 4) (Filter.Eventually.of_forall hnn) hS4_int (t ^ 4)
  have hsetmeas : MeasurableSet {z : Fin d → α | t ≤ S z} :=
    measurableSet_le measurable_const hSmeas
  have hsub : {z : Fin d → α | t ≤ S z} ⊆ {z : Fin d → α | t ^ 4 ≤ (S z) ^ 4} := by
    intro z hz
    exact pow_le_pow_left₀ ht.le hz 4
  have ht4pos : 0 < t ^ 4 := pow_pos ht 4
  have hreal : μ.real {z : Fin d → α | t ≤ S z} ≤ E / t ^ 4 := by
    have hmono : μ.real {z : Fin d → α | t ≤ S z}
        ≤ μ.real {z : Fin d → α | t ^ 4 ≤ (S z) ^ 4} := measureReal_mono hsub
    have hmark' : t ^ 4 * μ.real {z : Fin d → α | t ^ 4 ≤ (S z) ^ 4} ≤ E := by
      have := hmark
      rw [hIntEq] at this
      exact this
    have hlt : t ^ 4 * μ.real {z : Fin d → α | t ≤ S z} ≤ E :=
      le_trans (mul_le_mul_of_nonneg_left hmono ht4pos.le) hmark'
    rw [le_div_iff₀ ht4pos, mul_comm]
    exact hlt
  have hfin : μ {z : Fin d → α | t ≤ S z} ≠ ⊤ := measure_ne_top _ _
  rw [show μ {z : Fin d → α | t ≤ S z} =
      ENNReal.ofReal (μ.real {z : Fin d → α | t ≤ S z}) from by
    rw [measureReal_def, ENNReal.ofReal_toReal hfin]]
  exact ENNReal.ofReal_le_ofReal hreal


/-- Explicit constant in the centred-sum fourth-moment tail bound. -/
noncomputable def trkF1_centerKfar (C m : ℝ) : ℝ :=
  trkF1_cutK4 C m
    + (6 * (trkF1_cutK1 C m) ^ 2 * (trkF1_cutK1 C m) + (trkF1_cutK1 C m) ^ 4)
    + 3 * ((trkF1_cutK1 C m) + (trkF1_cutK1 C m) ^ 2) ^ 2

/-- Nonnegativity of the explicit centred-sum tail constant. -/
theorem trkF1_centerKfar_nonneg {C m : ℝ} (hC : 0 ≤ C) (hm : 3 < m) :
    0 ≤ trkF1_centerKfar C m := by
  have hK1 := trkF1_cutK1_nonneg hC hm
  have hK4 := trkF1_cutK4_nonneg hC hm
  unfold trkF1_centerKfar
  have h1 : 0 ≤ 6 * (trkF1_cutK1 C m) ^ 2 * (trkF1_cutK1 C m) := by positivity
  have h2 : 0 ≤ (trkF1_cutK1 C m) ^ 4 := by positivity
  have h3 : 0 ≤ (trkF1_cutK1 C m) + (trkF1_cutK1 C m) ^ 2 := by positivity
  have h4 : 0 ≤ 3 * ((trkF1_cutK1 C m) + (trkF1_cutK1 C m) ^ 2) ^ 2 := by positivity
  linarith

/-- Uniform tail bound for the centred sum of truncated kernels around one fixed centre. -/
theorem trkF1_center_sum_tail {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))) :
    0 ≤ trkF1_centerKfar Cρ m ∧
      ∀ (N : ℕ), 0 < N → ∀ (d : ℕ), (d : ℝ) ≤ (N : ℝ) → ∀ x : Pos,
        ∀ {t : ℝ}, 0 < t →
          (Measure.pi fun _ : Fin d => marginalX (initialMeasure fIn))
            {Y : Fin d → Pos | t ≤ ∑ j : Fin d,
              (trkF1_cut N (x - Y j) - ∫ y : Pos, trkF1_cut N (x - y)
                ∂(marginalX (initialMeasure fIn)))}
          ≤ ENNReal.ofReal (trkF1_centerKfar Cρ m * (N : ℝ) ^ 2 / t ^ 4) := by
  classical
  obtain ⟨hK1pos, hK4pos, hmom⟩ :=
    trkF1_cut_real_moment_bounds_fixed hfm hCρ hm hρ
  let C4 : ℝ := 6 * (trkF1_cutK1 Cρ m) ^ 2 * (trkF1_cutK1 Cρ m)
    + (trkF1_cutK1 Cρ m) ^ 4
  have hC4 : 0 ≤ C4 := by
    have h1 : 0 ≤ 6 * (trkF1_cutK1 Cρ m) ^ 2 * (trkF1_cutK1 Cρ m) := by positivity
    have h2 : 0 ≤ (trkF1_cutK1 Cρ m) ^ 4 := by positivity
    dsimp [C4]
    linarith
  let Kfar : ℝ := trkF1_cutK4 Cρ m + C4
    + 3 * (trkF1_cutK1 Cρ m + (trkF1_cutK1 Cρ m) ^ 2) ^ 2
  have hKfar : 0 ≤ Kfar := by
    have h1 : 0 ≤ trkF1_cutK4 Cρ m + C4 := add_nonneg hK4pos hC4
    have h2 : 0 ≤ 3 * (trkF1_cutK1 Cρ m + (trkF1_cutK1 Cρ m) ^ 2) ^ 2 := by positivity
    dsimp [Kfar]
    linarith
  have hKfar_eq : Kfar = trkF1_centerKfar Cρ m := rfl
  refine ⟨by rw [← hKfar_eq]; exact hKfar, ?_⟩
  intro N hN d hd x t ht
  rw [← hKfar_eq]
  set c : ℝ := ∫ y : Pos, trkF1_cut N (x - y)
    ∂(marginalX (initialMeasure fIn)) with hcdef
  let g : Pos → ℝ := fun y => trkF1_cut N (x - y) - c
  have hspec := trkF1_cut_spec N hN
  have hcutm : Measurable (trkF1_cut N) := hspec.2.2.2.2
  have hgmeas : Measurable g :=
    (hcutm.comp (measurable_const.sub measurable_id)).sub measurable_const
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact integral_nonneg fun y => hspec.1 (x - y)
  have hmomN := hmom N hN x
  have hcK1 : c ≤ (trkF1_cutK1 Cρ m) := hmomN.1
  have hYint : Integrable (fun y : Pos => trkF1_cut N (x - y))
      (marginalX (initialMeasure fIn)) := by
    simpa only [pow_one] using trkF1_cut_pow_integrable hN 1 x
  have hcN : c ≤ (N : ℝ) := by
    have hconstN : Integrable (fun _ : Pos => (N : ℝ))
        (marginalX (initialMeasure fIn)) := integrable_const _
    have hle : c ≤ ∫ _ : Pos, (N : ℝ) ∂(marginalX (initialMeasure fIn)) := by
      rw [hcdef]
      exact integral_mono hYint hconstN fun y => hspec.2.1 (x - y)
    simpa using hle
  have hgb : ∀ y, |g y| ≤ (N : ℝ) := by
    intro y
    have hy0 : 0 ≤ trkF1_cut N (x - y) := hspec.1 (x - y)
    have hyN : trkF1_cut N (x - y) ≤ (N : ℝ) := hspec.2.1 (x - y)
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [abs_le]
    constructor <;> linarith
  have hgmean : ∫ y, g y ∂(marginalX (initialMeasure fIn)) = 0 := by
    have hcint : Integrable (fun _ : Pos => c) (marginalX (initialMeasure fIn)) :=
      integrable_const c
    calc ∫ y, g y ∂(marginalX (initialMeasure fIn))
        = ∫ y, (trkF1_cut N (x - y) - c) ∂(marginalX (initialMeasure fIn)) := rfl
      _ = (∫ y, trkF1_cut N (x - y) ∂(marginalX (initialMeasure fIn)))
            - ∫ _ : Pos, c ∂(marginalX (initialMeasure fIn)) :=
          integral_sub hYint hcint
      _ = c - c := by simp [hcdef]
      _ = 0 := sub_self c
  have htail := trkF1_centered_sum_tail (marginalX (initialMeasure fIn)) g hgmeas
    (Nat.cast_nonneg N) hgb hgmean d ht
  have hseteq : {Y : Fin d → Pos | t ≤ ∑ j : Fin d,
        (trkF1_cut N (x - Y j) - ∫ y : Pos, trkF1_cut N (x - y)
          ∂(marginalX (initialMeasure fIn)))}
      = {Y : Fin d → Pos | t ≤ trkF1_partSum (m := d) g Y} := by
    ext Y
    simp only [Set.mem_setOf_eq, trkF1_partSum, g, hcdef]
  rw [hseteq]
  refine htail.trans ?_
  -- Bounds on the centred moments
  have hIY2 : Integrable (fun y : Pos => (trkF1_cut N (x - y)) ^ 2)
      (marginalX (initialMeasure fIn)) := trkF1_cut_pow_integrable hN 2 x
  have hIY4 : Integrable (fun y : Pos => (trkF1_cut N (x - y)) ^ 4)
      (marginalX (initialMeasure fIn)) := trkF1_cut_pow_integrable hN 4 x
  have hIg2 : Integrable (fun y : Pos => (g y) ^ 2)
      (marginalX (initialMeasure fIn)) := by
    refine trkF1_integrable_of_bound' (hgmeas.pow_const 2) (C := (N : ℝ) ^ 2) fun y => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg (g y)) (hgb y) 2
  have hIg4 : Integrable (fun y : Pos => (g y) ^ 4)
      (marginalX (initialMeasure fIn)) := by
    refine trkF1_integrable_of_bound' (hgmeas.pow_const 4) (C := (N : ℝ) ^ 4) fun y => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg (g y)) (hgb y) 4
  have hg2_le : ∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn)) ≤ (trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2 := by
    have hsumint : Integrable
        (fun y : Pos => (trkF1_cut N (x - y)) ^ 2 + c ^ 2)
        (marginalX (initialMeasure fIn)) := hIY2.add (integrable_const _)
    have hpt : ∀ y : Pos, (g y) ^ 2 ≤ (trkF1_cut N (x - y)) ^ 2 + c ^ 2 := by
      intro y
      have hy0 : 0 ≤ trkF1_cut N (x - y) := hspec.1 (x - y)
      dsimp [g]
      nlinarith [mul_nonneg hy0 hc0]
    have hc2 : c ^ 2 ≤ (trkF1_cutK1 Cρ m) ^ 2 := pow_le_pow_left₀ hc0 hcK1 2
    calc ∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn))
        ≤ ∫ y : Pos, ((trkF1_cut N (x - y)) ^ 2 + c ^ 2)
            ∂(marginalX (initialMeasure fIn)) := integral_mono hIg2 hsumint hpt
      _ = (∫ y : Pos, (trkF1_cut N (x - y)) ^ 2 ∂(marginalX (initialMeasure fIn)))
            + c ^ 2 := by
          rw [integral_add hIY2 (integrable_const _)]
          simp
      _ ≤ (trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2 := add_le_add hmomN.2.1 hc2
  have hg4_le : ∫ y : Pos, (g y) ^ 4 ∂(marginalX (initialMeasure fIn))
      ≤ (trkF1_cutK4 Cρ m) * (N : ℝ) + C4 := by
    have hmid : Integrable
        (fun y : Pos => 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2)
        (marginalX (initialMeasure fIn)) := hIY2.const_mul (6 * c ^ 2)
    have hsumint : Integrable
        (fun y : Pos => (trkF1_cut N (x - y)) ^ 4
          + 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2 + c ^ 4)
        (marginalX (initialMeasure fIn)) :=
      (hIY4.add hmid).add (integrable_const _)
    have hpt : ∀ y : Pos, (g y) ^ 4 ≤
        (trkF1_cut N (x - y)) ^ 4
          + 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2 + c ^ 4 := by
      intro y
      have hy0 : 0 ≤ trkF1_cut N (x - y) := hspec.1 (x - y)
      dsimp [g]
      have h1 : 0 ≤ 4 * c * (trkF1_cut N (x - y)) ^ 3 := by positivity
      have h2 : 0 ≤ 4 * c ^ 3 * (trkF1_cut N (x - y)) := by positivity
      nlinarith [h1, h2]
    have hc2 : c ^ 2 ≤ (trkF1_cutK1 Cρ m) ^ 2 := pow_le_pow_left₀ hc0 hcK1 2
    have hc4 : c ^ 4 ≤ (trkF1_cutK1 Cρ m) ^ 4 := pow_le_pow_left₀ hc0 hcK1 4
    have hIY2_nn : 0 ≤ ∫ y : Pos, (trkF1_cut N (x - y)) ^ 2
        ∂(marginalX (initialMeasure fIn)) :=
      integral_nonneg fun y => pow_nonneg (hspec.1 (x - y)) 2
    have hprod : 6 * c ^ 2 * (∫ y : Pos, (trkF1_cut N (x - y)) ^ 2
        ∂(marginalX (initialMeasure fIn)))
        ≤ 6 * (trkF1_cutK1 Cρ m) ^ 2 * (trkF1_cutK1 Cρ m) := by
      have h := mul_le_mul hc2 hmomN.2.1 hIY2_nn (pow_nonneg hK1pos 2)
      nlinarith [h]
    calc ∫ y : Pos, (g y) ^ 4 ∂(marginalX (initialMeasure fIn))
        ≤ ∫ y : Pos, ((trkF1_cut N (x - y)) ^ 4
            + 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2 + c ^ 4)
            ∂(marginalX (initialMeasure fIn)) := integral_mono hIg4 hsumint hpt
      _ = (∫ y : Pos, (trkF1_cut N (x - y)) ^ 4 ∂(marginalX (initialMeasure fIn)))
            + 6 * c ^ 2 * (∫ y : Pos, (trkF1_cut N (x - y)) ^ 2
              ∂(marginalX (initialMeasure fIn))) + c ^ 4 := by
          have hstep1 : (∫ y : Pos, ((trkF1_cut N (x - y)) ^ 4
                + 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2 + c ^ 4)
              ∂(marginalX (initialMeasure fIn)))
              = (∫ y : Pos, ((trkF1_cut N (x - y)) ^ 4
                + 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2)
                ∂(marginalX (initialMeasure fIn)))
                + c ^ 4 := by
            have := integral_add (μ := marginalX (initialMeasure fIn))
              (f := fun y : Pos => (trkF1_cut N (x - y)) ^ 4
                + 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2)
              (g := fun _ : Pos => c ^ 4) (hIY4.add hmid) (integrable_const _)
            simpa using this
          have hstep2 : (∫ y : Pos, ((trkF1_cut N (x - y)) ^ 4
                + 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2)
              ∂(marginalX (initialMeasure fIn)))
              = (∫ y : Pos, (trkF1_cut N (x - y)) ^ 4 ∂(marginalX (initialMeasure fIn)))
                + 6 * c ^ 2 * (∫ y : Pos, (trkF1_cut N (x - y)) ^ 2
                  ∂(marginalX (initialMeasure fIn))) := by
            have := integral_add (μ := marginalX (initialMeasure fIn))
              (f := fun y : Pos => (trkF1_cut N (x - y)) ^ 4)
              (g := fun y : Pos => 6 * c ^ 2 * (trkF1_cut N (x - y)) ^ 2)
              hIY4 hmid
            rw [this, integral_const_mul]
          rw [hstep1, hstep2]
      _ ≤ (trkF1_cutK4 Cρ m) * (N : ℝ) + 6 * (trkF1_cutK1 Cρ m) ^ 2 * (trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 4 := by
          have := add_le_add hmomN.2.2 (add_le_add hprod hc4)
          linarith
      _ = (trkF1_cutK4 Cρ m) * (N : ℝ) + C4 := by dsimp [C4]; ring
  -- Bound the numerator by Kfar * N^2.
  have hdd : (d : ℝ) * ((d : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by
    cases d with
    | zero => simpa using (sq_nonneg (N : ℝ))
    | succ d' =>
        have hx1 : (1 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d')
        have hx0 : 0 ≤ ((d' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hle : (d' + 1 : ℕ) ≤ N := by exact_mod_cast hd
        have hleR : ((d' + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
        have h1 : ((d' + 1 : ℕ) : ℝ) * (((d' + 1 : ℕ) : ℝ) - 1)
            ≤ ((d' + 1 : ℕ) : ℝ) * ((d' + 1 : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hx0
        have h2 : ((d' + 1 : ℕ) : ℝ) * ((d' + 1 : ℕ) : ℝ)
            ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hleR hleR hx0 (Nat.cast_nonneg N)
        nlinarith [h1, h2]
  have hd_nonneg : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    cases d with
    | zero => simp
    | succ d' =>
        have hx1 : (1 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d')
        have hx0 : 0 ≤ ((d' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
  have hB2 : 0 ≤ (trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2 := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hfirst_nonneg : 0 ≤ (trkF1_cutK4 Cρ m) * (N : ℝ) + C4 := by
    have : 0 ≤ (trkF1_cutK4 Cρ m) * (N : ℝ) := mul_nonneg hK4pos (Nat.cast_nonneg N)
    linarith
  have hfirst : (d : ℝ) * (∫ y : Pos, (g y) ^ 4 ∂(marginalX (initialMeasure fIn)))
      ≤ (N : ℝ) * ((trkF1_cutK4 Cρ m) * (N : ℝ) + C4) := by
    exact mul_le_mul hd hg4_le (integral_nonneg fun y => by positivity) (Nat.cast_nonneg N)
  have hfirst' : (N : ℝ) * ((trkF1_cutK4 Cρ m) * (N : ℝ) + C4)
      ≤ (N : ℝ) ^ 2 * ((trkF1_cutK4 Cρ m) + C4) := by
    have hC4N : C4 ≤ C4 * (N : ℝ) := le_mul_of_one_le_right hC4 hN1
    have hsum : (trkF1_cutK4 Cρ m) * (N : ℝ) + C4 ≤ ((trkF1_cutK4 Cρ m) + C4) * (N : ℝ) := by
      have h := add_le_add (le_refl ((trkF1_cutK4 Cρ m) * (N : ℝ))) hC4N
      calc (trkF1_cutK4 Cρ m) * (N : ℝ) + C4 ≤ (trkF1_cutK4 Cρ m) * (N : ℝ) + C4 * (N : ℝ) := h
        _ = ((trkF1_cutK4 Cρ m) + C4) * (N : ℝ) := by ring
    have h := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N)
    calc (N : ℝ) * ((trkF1_cutK4 Cρ m) * (N : ℝ) + C4)
        ≤ (N : ℝ) * (((trkF1_cutK4 Cρ m) + C4) * (N : ℝ)) := h
      _ = (N : ℝ) ^ 2 * ((trkF1_cutK4 Cρ m) + C4) := by ring
  have hsquare_le : (∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn))) ^ 2
      ≤ ((trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (integral_nonneg fun y => sq_nonneg (g y)) hg2_le 2
  have hprod2 : (d : ℝ) * ((d : ℝ) - 1)
        * (∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn))) ^ 2
      ≤ (N : ℝ) ^ 2 * ((trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2) ^ 2 :=
    mul_le_mul hdd hsquare_le (sq_nonneg _) (sq_nonneg (N : ℝ))
  have hnum : (d : ℝ) * (∫ y : Pos, (g y) ^ 4 ∂(marginalX (initialMeasure fIn)))
        + 3 * (d : ℝ) * ((d : ℝ) - 1)
          * (∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn))) ^ 2
      ≤ Kfar * (N : ℝ) ^ 2 := by
    have hA : 3 * ((d : ℝ) * ((d : ℝ) - 1)
          * (∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn))) ^ 2)
        ≤ 3 * ((N : ℝ) ^ 2 * ((trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hprod2 (by norm_num)
    have h1 : (d : ℝ) * (∫ y : Pos, (g y) ^ 4 ∂(marginalX (initialMeasure fIn)))
        ≤ (N : ℝ) ^ 2 * ((trkF1_cutK4 Cρ m) + C4) := hfirst.trans hfirst'
    have h2 : 3 * (d : ℝ) * ((d : ℝ) - 1)
          * (∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn))) ^ 2
        = 3 * ((d : ℝ) * ((d : ℝ) - 1)
          * (∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn))) ^ 2) := by ring
    have h3 : 3 * ((N : ℝ) ^ 2 * ((trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2) ^ 2)
        = 3 * ((trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2) ^ 2 * (N : ℝ) ^ 2 := by ring
    calc (d : ℝ) * (∫ y : Pos, (g y) ^ 4 ∂(marginalX (initialMeasure fIn)))
          + 3 * (d : ℝ) * ((d : ℝ) - 1)
            * (∫ y : Pos, (g y) ^ 2 ∂(marginalX (initialMeasure fIn))) ^ 2
        ≤ (N : ℝ) ^ 2 * ((trkF1_cutK4 Cρ m) + C4)
            + 3 * ((N : ℝ) ^ 2 * ((trkF1_cutK1 Cρ m) + (trkF1_cutK1 Cρ m) ^ 2) ^ 2) := by
          rw [h2]
          exact add_le_add h1 hA
      _ = Kfar * (N : ℝ) ^ 2 := by
          dsimp [Kfar]
          rw [h3]
          ring
  have ht4nn : 0 ≤ t ^ 4 := pow_nonneg ht.le 4
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hnum ht4nn)

end VPFPChaos.Tracking.F1
