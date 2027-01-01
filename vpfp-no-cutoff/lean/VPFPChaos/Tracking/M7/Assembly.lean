module
public import VPFPChaos.Tracking.M7.Pullback
public import VPFPChaos.Tracking.M7.NumericParameters




/-!
# Block L (m7): assembly of `TrackLowerClaim`

This file combines the explicit numerical parameters of `Numeric.lean`, the fraction
estimate transported to the sample law (`Pullback.lean`), and the time-zero force
reduction to prove `TrackLowerClaim` under the single `S2` continuity input `hcont_all`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- Under `IsData` the constant `C₀` is positive. -/
lemma trkM7_isData_C₀_pos {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) : 0 < C₀ := by
  by_contra hC
  have hC0 : C₀ ≤ 0 := le_of_not_gt hC
  have hfzero : ∀ z : Phase, fIn z = 0 := by
    intro z
    have hb := hdata.bound z
    have hpoly : 0 < (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hexp : 0 < Real.exp (-(κ * ‖z.2‖ ^ 2)) := Real.exp_pos _
    have hprod : C₀ * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)) ≤ 0 := by
      have h1 : C₀ * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC0 hpoly.le
      exact mul_nonpos_of_nonpos_of_nonneg h1 hexp.le
    exact le_antisymm (hb.trans hprod) (hdata.nonneg z)
  have hmass0 : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 0 := by
    simp [hfzero]
  rw [hdata.mass] at hmass0
  exact one_ne_zero hmass0

/-- **First half of `TrackLowerClaim`**: the `L^p` lower bound for `0 < p < 3/2`. -/
theorem trkM7_trackLower_lp (T C₀ m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hcont_all : ∀ (ν : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
      (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
      IsData T C₀ m κ ν fIn W E γ →
      ∀ᵐ q ∂(oneLaw fIn W),
        Tendsto (fun s => E s (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1))) :
    ∀ p : ℝ, 0 < p → p < 3 / 2 → ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 → ∀ fIn W E γ,
        IsData T C₀ m κ ν fIn W E γ →
        ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
          ENNReal.ofReal (c * (N : ℝ) ^ (-(1 / 3 : ℝ))) ≤
            lpNorm (sampleLaw N fIn W) p (trackSup 1 T Z γ) := by
  intro p hp0 hp1
  by_cases hC₀ : 0 < C₀
  · obtain ⟨R, hR1, hcube_all⟩ := trkL_exists_cube_mass hC₀ hm hκ
    let δ0 : ℝ := trkM7_delta0 C₀ κ
    have hδ0pos : 0 < δ0 := trkM7_delta0_pos hC₀ hκ
    have hparam := (trkM7_parameters_good hC₀ hκ).2
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    set c : ℝ := δ0 / (8000 * R ^ 3) * (δ0 ^ 3 / (4000 * R ^ 3)) ^ (1 / p) with hcdef
    have hc_pos : 0 < c := by
      rw [hcdef]
      positivity
    refine ⟨c, hc_pos, ?_⟩
    intro N ν hN hν0 hν1 fIn W E γ hdata Z hsol
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 2 := ⟨N - 2, by omega⟩
    -- data positivity and cube mass
    have hC₀' : 0 < C₀ := hC₀
    have hcube : ENNReal.ofReal (1 / 2) ≤
        (trkL_spatialMeasure fIn) (trkL_cube R) := by
      have h := hcube_all (T := T) (ν := ν) hT rfl rfl rfl hdata
      simpa using h
    have hcont := hcont_all ν fIn W E γ hdata
    -- numerical parameters
    obtain ⟨hrpos, hrle1, htpos, hpmax1, hnum, hgap, hsmall⟩ :=
      hparam n δ0 hδ0pos le_rfl
    set r : ℝ := trkM7_r n δ0 with hrdef
    set t : ℝ := trkM7_t n δ0 with htdef
    set A₁ : ℝ := trkM7_A1 C₀ κ n δ0 with hA1def
    set A₂ : ℝ := trkM7_A2 C₀ κ n δ0 with hA2def
    set pmax : ℝ := trkM7_pmax C₀ κ n δ0 with hpmaxdef
    have hnum' : (3 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) * t + 2 * C₀ ≤ r ^ (-2 : ℝ) := by
      simpa [trkM7_x, r, t] using hnum
    have hgap' : 0 < ((n + 2 : ℕ) : ℝ) * t / 2 / 3 -
        (n : ℝ) * (pmax * C₀ + A₁) := by
      simpa [trkM7_x, t, pmax, A₁] using hgap
    have hsmall' : (n : ℝ) * pmax +
        3 * (((n : ℝ) * (2 * A₂ + 2 * C₀ ^ 2)) /
          (((n + 2 : ℕ) : ℝ) * t / 2 / 3 -
            (n : ℝ) * (pmax * C₀ + A₁)) ^ 2) ≤ 1 / 2 := by
      simpa [trkM7_x, t, pmax, A₁, A₂] using hsmall
    have hA₁def' : A₁ = trkL_spatialConst C₀ κ * (8 * Real.pi * r) := by
      simp [A₁, trkM7_A1, r]
    have hA₂def' : A₂ = trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r) := by
      simp [A₂, trkM7_A2, r]
    have hpmax_def' : pmax = trkL_spatialConst C₀ κ * (4 * Real.pi / 3) * r ^ 3 := by
      simp [pmax, trkM7_pmax, r]
    have hraw := trkM7_lpNorm_lower_of_fraction (T := T) (C₀ := C₀) (m := m) (κ := κ)
      (ν := ν) hT hC₀ hm hκ hdata hR1 hrpos hrle1 hcube hA₁def' hA₂def' hpmax_def'
      hpmax1 htpos hnum' hgap' hsmall' Z hsol hcont hp0
    -- lower bound the coefficient
    set D : ℝ := ((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3) with hDdef
    have hD_eq : D = ((n + 1 : ℕ) : ℝ) / 4 * ((1 / (500 * R ^ 3)) * r ^ 3) := rfl
    have hℓpos : 0 < trkM7_ell n := trkM7_ell_pos n
    have hDmin : δ0 ^ 3 / (4000 * R ^ 3) ≤ D := by
      have hxpos : 0 < trkM7_x n := trkM7_x_pos n
      have hxval : trkM7_x n = ((n + 2 : ℕ) : ℝ) := rfl
      have hr3' : (δ0 * trkM7_ell n) ^ 3 = δ0 ^ 3 * (trkM7_x n)⁻¹ := by
        rw [mul_pow, trkM7_ell_cube n]
      have hratio : (1 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / trkM7_x n := by
        rw [hxval]
        have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have h1 : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hpos2]
          have h2n : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
            push_cast
            exact_mod_cast (by omega : 2 ≤ n + 2)
          nlinarith
        have hgoal : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) =
            1 - 1 / ((n + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        rw [hgoal]
        linarith
      have hrewrite : D = (((n + 1 : ℕ) : ℝ) / trkM7_x n) *
          (δ0 ^ 3 / (2000 * R ^ 3)) := by
        rw [hDdef, hrdef, trkM7_r, hr3']
        have hRne : R ≠ 0 := (lt_of_lt_of_le zero_lt_one hR1).ne'
        have hxne : trkM7_x n ≠ 0 := (trkM7_x_pos n).ne'
        field_simp [hRne, hxne]
        ring
      rw [hrewrite]
      calc δ0 ^ 3 / (4000 * R ^ 3)
          = (1 / 2 : ℝ) * (δ0 ^ 3 / (2000 * R ^ 3)) := by field_simp; ring
        _ ≤ (((n + 1 : ℕ) : ℝ) / trkM7_x n) * (δ0 ^ 3 / (2000 * R ^ 3)) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
    have hDminpos : 0 < δ0 ^ 3 / (4000 * R ^ 3) := by positivity
    have hDpos : 0 < D := lt_of_lt_of_le hDminpos hDmin
    have hNell : ((n + 2 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) = trkM7_ell n := by
      simp [trkM7_ell, trkM7_x]
    have hraw_lower : c * ((n + 2 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (D * t) * D ^ (1 / p) := by
      have hpowmono : (δ0 ^ 3 / (4000 * R ^ 3)) ^ (1 / p) ≤ D ^ (1 / p) :=
        Real.rpow_le_rpow hDminpos.le hDmin (by positivity)
      have htval : t = trkM7_ell n / (2 * δ0 ^ 2) := rfl
      have hstep : δ0 ^ 3 / (4000 * R ^ 3) * t ≤ D * t :=
        mul_le_mul_of_nonneg_right hDmin htpos.le
      calc c * ((n + 2 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
          = ((δ0 ^ 3 / (4000 * R ^ 3)) * (trkM7_ell n / (2 * δ0 ^ 2))) *
              (δ0 ^ 3 / (4000 * R ^ 3)) ^ (1 / p) := by
            rw [hcdef, hNell]
            field_simp
            ring
        _ = (δ0 ^ 3 / (4000 * R ^ 3) * t) *
              (δ0 ^ 3 / (4000 * R ^ 3)) ^ (1 / p) := by rw [htval]
        _ ≤ (D * t) * D ^ (1 / p) :=
            mul_le_mul hstep hpowmono (by positivity) (by positivity)
    have hraw' : ENNReal.ofReal ((D * t) * D ^ (1 / p)) ≤
        lpNorm (sampleLaw (n + 2) fIn W) p (trackSup 1 T Z γ) := by
      simpa [D, t, r] using hraw
    calc ENNReal.ofReal (c * ((n + 2 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)))
        ≤ ENNReal.ofReal ((D * t) * D ^ (1 / p)) := ENNReal.ofReal_le_ofReal hraw_lower
      _ ≤ lpNorm (sampleLaw (n + 2) fIn W) p (trackSup 1 T Z γ) := hraw'
  · refine ⟨1, one_pos, ?_⟩
    intro N ν hN hν0 hν1 fIn W E γ hdata Z hsol
    exfalso
    exact hC₀ (trkM7_isData_C₀_pos hT hdata)

end VPFPChaos.Tracking.M7
