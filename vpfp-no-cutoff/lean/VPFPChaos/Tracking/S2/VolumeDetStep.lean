module

public import VPFPChaos.Tracking.S2.VolumeTraceBound
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Determinant of the S2 variational flow equals one

This file assembles the small-step determinant bound over a uniform grid and passes to the
limit of vanishing mesh size, proving that the variational endpoint map `trkS2_varLin s t`
has determinant `1` for every trace-free Carathéodory linearized field.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Topology

namespace VPFPChaos.Tracking.S2
/-- The variational map over a zero-length interval is the identity. -/
lemma trkS2_varLin_self {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    trkS2_varLin hFB hC1 hγ hs hsT 0 s ⟨le_rfl, hsT⟩ = (1 : Phase →L[ℝ] Phase) := by
  refine ContinuousLinearMap.ext fun y => ?_
  rw [trkS2_varLin_apply]
  have h0 := (trkS2_varSol_spec hFB hC1 hγ hs hsT y).2.1
  rw [h0]
  rfl

/-- The determinant of the zero-length variational map is `1`. -/
lemma trkS2_varLin_det_self {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 s ⟨le_rfl, hsT⟩ :
      Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) = 1 := by
  rw [trkS2_varLin_self hFB hC1 hγ hs hsT]
  simp

/-- Multiplicativity of the determinant for the variational map over adjacent time intervals. -/
lemma trkS2_varLin_det_comp {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ)
    {s u w : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hu : u ∈ Icc s T) (hw : w ∈ Icc u T) :
    LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 w ⟨hu.1.trans hw.1, hw.2⟩ :
      Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) =
    LinearMap.det ((trkS2_varLin hFB hC1 hγ (hs.trans hu.1) hu.2 0 w hw :
      Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) *
    LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 u hu :
      Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) := by
  set L1 := trkS2_varLin hFB hC1 hγ hs hsT 0 w ⟨hu.1.trans hw.1, hw.2⟩
  set L2 := trkS2_varLin hFB hC1 hγ hs hsT 0 u hu
  set L3 := trkS2_varLin hFB hC1 hγ (hs.trans hu.1) hu.2 0 w hw
  have hcomp : (L1 : Phase →ₗ[ℝ] Phase) =
      (L3 : Phase →ₗ[ℝ] Phase).comp (L2 : Phase →ₗ[ℝ] Phase) := by
    refine LinearMap.ext fun y => ?_
    have h := trkS2_varSol_semigroup hFB hC1 hγ hs hsT hu hw y
    simpa [L1, L2, L3, trkS2_varLin_apply] using h
  rw [hcomp, LinearMap.det_comp]


/-- The determinant of the variational map from `s` to `u`, set to `0` outside `[s,T]`. -/
noncomputable def trkS2_varDet {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (u : ℝ) : ℝ :=
  if hu : u ∈ Icc s T then
    LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 u hu :
      Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase)
  else 0

/-- Value of `trkS2_varDet` on `[s,T]`. -/
lemma trkS2_varDet_eq {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    {u : ℝ} (hu : u ∈ Icc s T) :
    trkS2_varDet hFB hC1 hγ hs hsT u =
      LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 u hu :
        Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) := by
  unfold trkS2_varDet
  rw [dif_pos hu]

/-- `trkS2_varDet` at the initial time equals `1`. -/
lemma trkS2_varDet_self {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    trkS2_varDet hFB hC1 hγ hs hsT s = 1 := by
  rw [trkS2_varDet_eq hFB hC1 hγ hs hsT ⟨le_rfl, hsT⟩]
  exact trkS2_varLin_det_self hFB hC1 hγ hs hsT

/-- On a uniform grid of step `h`, the determinant of the variational map from `s` to `s+k h`
is within `exp (C k h²) - 1` of `1`. -/
lemma trkS2_det_varLin_grid_bound {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (htr : ∀ r ∈ Icc (0 : ℝ) T, ∀ w : Phase,
      LinearMap.trace ℝ Phase (fderiv ℝ (F r) w) = 0)
    {γ : ℝ → Phase} (hγ : Measurable γ)
    {δs Cs : ℝ} (hCs_nn : 0 ≤ Cs)
    (hstep : ∀ {a u : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (hu : u ∈ Icc a T),
      u - a ≤ δs →
      |LinearMap.det ((trkS2_varLin hFB hC1 hγ ha haT 0 u hu :
          Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) - 1| ≤ Cs * (u - a) ^ 2)
    {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    ∀ (m : ℕ) (h : ℝ) (hh : 0 ≤ h) (hhδ : h ≤ δs), s + (m : ℝ) * h ≤ T →
      ∀ k : ℕ, k ≤ m →
        |trkS2_varDet hFB hC1 hγ hs hsT (s + (k : ℝ) * h) - 1|
          ≤ Real.exp (Cs * (k : ℝ) * h ^ 2) - 1 := by
  intro m h hh hhδ hmT k hk_le
  have hmem : ∀ j : ℕ, j ≤ m → s + (j : ℝ) * h ∈ Icc s T := by
    intro j hj
    constructor
    · have hj0 : (0 : ℝ) ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh
      linarith
    · have hj' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
      have hmul : (j : ℝ) * h ≤ (m : ℝ) * h :=
        mul_le_mul_of_nonneg_right hj' hh
      linarith
  induction k with
  | zero =>
      have hz : s + ((0 : ℕ) : ℝ) * h = s := by simp
      rw [hz, trkS2_varDet_self hFB hC1 hγ hs hsT]
      have : Cs * ((0 : ℕ) : ℝ) * h ^ 2 = 0 := by simp
      simp [this]
  | succ k ih =>
      have hk_le' : k ≤ m := Nat.le_of_succ_le hk_le
      have ih_bound := ih hk_le'
      set u : ℝ := s + (k : ℝ) * h with hu_def
      set w : ℝ := s + ((k + 1 : ℕ) : ℝ) * h with hw_def
      have hw_eq : w = u + h := by
        simp only [hw_def, hu_def]; push_cast; ring
      have hu_mem : u ∈ Icc s T := hmem k hk_le'
      have hw_mem_sT : w ∈ Icc s T := hmem (k + 1) hk_le
      have hw_mem : w ∈ Icc u T := ⟨by rw [hw_eq]; linarith [hh], hw_mem_sT.2⟩
      let D₀ : ℝ := trkS2_varDet hFB hC1 hγ hs hsT u
      let D₁ : ℝ := trkS2_varDet hFB hC1 hγ hs hsT w
      let D₂ : ℝ := trkS2_varDet hFB hC1 hγ (hs.trans hu_mem.1) hu_mem.2 w
      have hD₀_eq : D₀ = LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 u hu_mem :
          Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) :=
        trkS2_varDet_eq hFB hC1 hγ hs hsT hu_mem
      have hD₁_eq : D₁ = LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 w hw_mem_sT :
          Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) :=
        trkS2_varDet_eq hFB hC1 hγ hs hsT hw_mem_sT
      have hD₂_eq : D₂ = LinearMap.det ((trkS2_varLin hFB hC1 hγ (hs.trans hu_mem.1)
          hu_mem.2 0 w hw_mem : Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) :=
        trkS2_varDet_eq hFB hC1 hγ (hs.trans hu_mem.1) hu_mem.2 hw_mem
      have hprod : D₁ = D₂ * D₀ := by
        rw [hD₁_eq, hD₂_eq, hD₀_eq]
        exact trkS2_varLin_det_comp hFB hC1 hγ hs hsT hu_mem hw_mem
      have hw_diff : w - u = h := by rw [hw_eq]; ring
      have hb_bound : |D₂ - 1| ≤ Cs * h ^ 2 := by
        rw [hD₂_eq]
        have hs_b := hstep (hs.trans hu_mem.1) hu_mem.2 hw_mem (by rw [hw_diff]; exact hhδ)
        simpa [hw_diff] using hs_b
      have ha_bound : |D₀ - 1| ≤ Real.exp (Cs * (k : ℝ) * h ^ 2) - 1 := by
        exact ih_bound
      have hx_nn : 0 ≤ Cs * h ^ 2 := mul_nonneg hCs_nn (sq_nonneg h)
      have hy_nn : 0 ≤ Cs * (k : ℝ) * h ^ 2 :=
        mul_nonneg (mul_nonneg hCs_nn (Nat.cast_nonneg k)) (sq_nonneg h)
      have hEk_nn : 0 ≤ Real.exp (Cs * (k : ℝ) * h ^ 2) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp hy_nn)
      have hgoal_abs : |D₁ - 1| ≤ Cs * h ^ 2 * (1 + |D₀ - 1|) + |D₀ - 1| := by
        rw [hprod]
        have heq : D₂ * D₀ - 1 = (D₂ - 1) * D₀ + (D₀ - 1) := by ring
        rw [heq]
        have htri := abs_add_le ((D₂ - 1) * D₀) (D₀ - 1)
        have hD₀_abs : |D₀| ≤ 1 + |D₀ - 1| := by
          have h := abs_add_le (D₀ - 1) 1
          have heq2 : (D₀ - 1) + 1 = D₀ := by ring
          rw [heq2] at h
          simpa [add_comm] using h
        have hmul : |(D₂ - 1) * D₀| ≤ Cs * h ^ 2 * (1 + |D₀ - 1|) := by
          rw [abs_mul]
          exact mul_le_mul hb_bound hD₀_abs (abs_nonneg _) hx_nn
        linarith
      have hgoal_exp : |D₁ - 1| ≤
          Cs * h ^ 2 + (1 + Cs * h ^ 2) * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) := by
        have h1 : (1 + Cs * h ^ 2) * |D₀ - 1| ≤
            (1 + Cs * h ^ 2) * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) :=
          mul_le_mul_of_nonneg_left ha_bound (by linarith)
        nlinarith [hgoal_abs]
      have hstep_exp : Cs * h ^ 2 + (1 + Cs * h ^ 2) * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1)
          ≤ Real.exp (Cs * ((k + 1 : ℕ) : ℝ) * h ^ 2) - 1 := by
        have hExp1 : 1 + Cs * h ^ 2 ≤ Real.exp (Cs * h ^ 2) := by
          have := Real.add_one_le_exp (Cs * h ^ 2); linarith
        have hExp2 : Cs * h ^ 2 ≤ Real.exp (Cs * h ^ 2) - 1 := by
          have := Real.add_one_le_exp (Cs * h ^ 2); linarith
        have hmul1 : (1 + Cs * h ^ 2) * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) ≤
            Real.exp (Cs * h ^ 2) * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) :=
          mul_le_mul_of_nonneg_right hExp1 hEk_nn
        have hmul2 : Cs * h ^ 2 * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) ≤
            (Real.exp (Cs * h ^ 2) - 1) * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) :=
          mul_le_mul_of_nonneg_right hExp2 hEk_nn
        have hE : Real.exp (Cs * h ^ 2) * Real.exp (Cs * (k : ℝ) * h ^ 2) =
            Real.exp (Cs * ((k + 1 : ℕ) : ℝ) * h ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast; ring
        have hcalc : Cs * h ^ 2 + (1 + Cs * h ^ 2) * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1)
            = Cs * h ^ 2 + (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) +
              Cs * h ^ 2 * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) := by ring
        have hcomb : Cs * h ^ 2 + (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) +
              Cs * h ^ 2 * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1)
            ≤ Real.exp (Cs * h ^ 2) * Real.exp (Cs * (k : ℝ) * h ^ 2) - 1 := by
          have h3 : Cs * h ^ 2 + (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) +
              Cs * h ^ 2 * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1)
              = Cs * h ^ 2 + Real.exp (Cs * (k : ℝ) * h ^ 2) *
                (Cs * h ^ 2 + 1) - 1 - Cs * h ^ 2 := by ring
          -- simpler use hExp2 and hEk_nn
          have h4 : Cs * h ^ 2 * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) ≤
              (Real.exp (Cs * h ^ 2) - 1) * (Real.exp (Cs * (k : ℝ) * h ^ 2)) := by
            have := mul_le_mul_of_nonneg_right hExp2 (show 0 ≤ Real.exp (Cs * (k : ℝ) * h ^ 2) - 1 + 1 by
              linarith [Real.exp_pos (Cs * (k : ℝ) * h ^ 2)])
            nlinarith [hEk_nn, Real.exp_pos (Cs * (k : ℝ) * h ^ 2)]
          nlinarith [hExp2, hEk_nn, h4, Real.exp_pos (Cs * h ^ 2),
            Real.exp_pos (Cs * (k : ℝ) * h ^ 2)]
        calc Cs * h ^ 2 + (1 + Cs * h ^ 2) * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1)
            = Cs * h ^ 2 + (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) +
              Cs * h ^ 2 * (Real.exp (Cs * (k : ℝ) * h ^ 2) - 1) := hcalc
          _ ≤ Real.exp (Cs * h ^ 2) * Real.exp (Cs * (k : ℝ) * h ^ 2) - 1 := hcomb
          _ = Real.exp (Cs * ((k + 1 : ℕ) : ℝ) * h ^ 2) - 1 := by rw [hE]
      exact hgoal_exp.trans hstep_exp

/-- **Liouville formula for the linearized flow**: the determinant of the variational map
`Φ(s,t)` equals `1`, as the coefficient is trace-free. -/
lemma trkS2_varLin_det_eq_one {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (htr : ∀ r ∈ Icc (0 : ℝ) T, ∀ w : Phase,
      LinearMap.trace ℝ Phase (fderiv ℝ (F r) w) = 0)
    {γ : ℝ → Phase} (hγ : Measurable γ)
    {s t : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (ht : t ∈ Icc s T) :
    LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 t ht :
      Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase) = 1 := by
  classical
  rcases eq_or_lt_of_le ht.1 with h_eq | h_lt
  · -- t = s
    have hts : t = s := h_eq.symm
    subst hts
    exact trkS2_varLin_det_self hFB hC1 hγ hs hsT
  · -- t > s
    obtain ⟨δs, Cs, hδs_pos, hCs_nn, hstep⟩ := trkS2_varLin_det_step_bound hFB hC1 htr hγ
    set D : ℝ := LinearMap.det ((trkS2_varLin hFB hC1 hγ hs hsT 0 t ht :
      Phase →L[ℝ] Phase) : Phase →ₗ[ℝ] Phase)
    have hD_val : D = trkS2_varDet hFB hC1 hγ hs hsT t := by
      rw [trkS2_varDet_eq hFB hC1 hγ hs hsT ht]
    -- sequence bound
    have hbound : ∀ n : ℕ, 1 ≤ n → (t - s) / (n : ℝ) ≤ δs →
        |D - 1| ≤ Real.exp (Cs * (t - s) ^ 2 / (n : ℝ)) - 1 := by
      intro n hn hnδ
      have hnpos : 0 < n := Nat.pos_of_ne_zero (by omega)
      have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnreal
      set h : ℝ := (t - s) / (n : ℝ) with hhdef
      have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr h_lt.le) (le_of_lt hnreal)
      have hmT : s + (n : ℝ) * h ≤ T := by
        have heq : s + (n : ℝ) * h = t := by
          simp only [hhdef]
          field_simp [hn0]
          ring
        rw [heq]
        exact ht.2
      have hgrid := trkS2_det_varLin_grid_bound hFB hC1 htr hγ hCs_nn hstep hs hsT
        n h hh_nn hnδ hmT n le_rfl
      -- endpoint s + n*h = t and exponent rewrite
      have heq : s + (n : ℝ) * h = t := by
        simp only [hhdef]
        field_simp [hn0]
        ring
      have hexp : Cs * (n : ℝ) * h ^ 2 = Cs * (t - s) ^ 2 / (n : ℝ) := by
        simp only [hhdef]
        field_simp [hn0]
      rw [heq, hexp] at hgrid
      rwa [hD_val]
    -- exponential bound tends to zero
    have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have hexp_tend : Filter.Tendsto (fun n : ℕ => Cs * (t - s) ^ 2 / (n : ℝ))
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (Cs * (t - s) ^ 2) * (n : ℝ)⁻¹)
          Filter.atTop (𝓝 ((Cs * (t - s) ^ 2) * 0)) :=
        Filter.Tendsto.const_mul _ hinv
      simpa [div_eq_mul_inv] using h1
    have hlim : Filter.Tendsto (fun n : ℕ => Real.exp (Cs * (t - s) ^ 2 / (n : ℝ)))
        Filter.atTop (𝓝 1) := by
      have hc := (Real.continuous_exp.tendsto 0).comp hexp_tend
      simpa [Function.comp_def] using hc
    have hlim0 : Filter.Tendsto (fun n : ℕ => Real.exp (Cs * (t - s) ^ 2 / (n : ℝ)) - 1)
        Filter.atTop (𝓝 0) := by
      have := hlim.sub_const 1
      simpa using this
    -- eventually the bound holds
    have hsmall : ∀ᶠ n : ℕ in Filter.atTop, (t - s) / (n : ℝ) ≤ δs := by
      have hh_tend : Filter.Tendsto (fun n : ℕ => (t - s) / (n : ℝ)) Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (t - s) * (n : ℝ)⁻¹)
            Filter.atTop (𝓝 ((t - s) * 0)) := Filter.Tendsto.const_mul _ hinv
        simpa [div_eq_mul_inv] using h1
      have hmem : Set.Iic δs ∈ 𝓝 (0 : ℝ) := by
        -- 0 < δs, so Iic δs is a neighborhood of 0
        exact Iic_mem_nhds hδs_pos
      exact hh_tend.eventually hmem
    have hevent : ∀ᶠ n : ℕ in Filter.atTop, |D - 1| ≤
        Real.exp (Cs * (t - s) ^ 2 / (n : ℝ)) - 1 := by
      filter_upwards [hsmall, Filter.eventually_ge_atTop 1] with n hn hn1
      exact hbound n hn1 hn
    have hle : |D - 1| ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 ?_
      filter_upwards [hevent] with n hn
      exact hn
    have hzero : |D - 1| = 0 := le_antisymm hle (abs_nonneg _)
    have hD1 : D = 1 := sub_eq_zero.mp (abs_eq_zero.mp hzero)
    exact hD1


end VPFPChaos.Tracking.S2
