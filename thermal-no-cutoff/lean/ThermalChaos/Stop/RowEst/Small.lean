module
public import ThermalChaos.Partition.Split
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Setting.Equilibrium
public import ThermalChaos.Stop.RowEst.Moment

/-! Gate E2b, block A, row estimate part (2) for small `a` (RW5).  Proof file for `row2_small_a`
(plan, `harness/blueprint/lean/StopProofs.lean`). -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set Finset
open scoped ENNReal

/-- The map `(y, X) ↦ update X i y` sends `μ ⊗ μ^{⊗N}` to `μ^{⊗N}`. -/
theorem update_measurePreserving {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (i : Fin N) :
    MeasurePreserving (fun p : α × (Fin N → α) => Function.update p.2 i p.1)
      (μ.prod (Measure.pi fun _ : Fin N => μ)) (Measure.pi fun _ : Fin N => μ) := by
  classical
  have hmeas : Measurable (fun p : α × (Fin N → α) => Function.update p.2 i p.1) := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : α × (Fin N → α) => Function.update p.2 i p.1) ⁻¹' (Set.univ.pi s)
      = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext ⟨y, X⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp
      · have := h j
        rw [Function.update_of_ne hj] at this
        rw [Function.update_of_ne hj]
        exact this
    · rintro ⟨hy, hX⟩ j
      by_cases hj : j = i
      · subst hj
        simpa using hy
      · have := hX j
        rw [Function.update_of_ne hj] at this
        rw [Function.update_of_ne hj]
        exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => μ (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ (Function.update s i Set.univ j))
      (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Fubini for a coordinate replacement: `∫ ψ dμ^N = ∫ dμ(y) ∫ ψ(update X i y) dμ^N(X)`. -/
theorem row2_lintegral_pi_update {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (i : Fin N) (ψ : (Fin N → α) → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ X, ψ X ∂(Measure.pi fun _ : Fin N => μ)
      = ∫⁻ y, ∫⁻ X, ψ (Function.update X i y) ∂(Measure.pi fun _ : Fin N => μ) ∂μ := by
  have hT := update_measurePreserving μ i
  have h1 : ∫⁻ X, ψ X ∂(Measure.pi fun _ : Fin N => μ)
      = ∫⁻ p : α × (Fin N → α), ψ (Function.update p.2 i p.1)
          ∂(μ.prod (Measure.pi fun _ : Fin N => μ)) := (hT.lintegral_comp hψ).symm
  rw [h1, lintegral_prod (fun p : α × (Fin N → α) => ψ (Function.update p.2 i p.1))
    (hψ.comp hT.measurable).aemeasurable]

/-- Measurability of the exponential of a partial row sum `q Σ_{j≠i} h(X i, X j)`. -/
theorem measurable_expRow {α : Type*} [MeasurableSpace α] (h : α → α → ℝ)
    (hh : Measurable (Function.uncurry h)) {N : ℕ} (i : Fin N) (c : ℝ) :
    Measurable (fun X : Fin N → α =>
      ENNReal.ofReal (Real.exp (c * (q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        h (X i) (X j))))) := by
  have hpair (j : Fin N) : Measurable (fun X : Fin N → α => h (X i) (X j)) := by
    have hp : Measurable (fun X : Fin N → α => ((X i, X j) : α × α)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hh.comp hp
  have hsum : Measurable (fun X : Fin N → α =>
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), h (X i) (X j)) :=
    Finset.measurable_sum _ fun j _ => hpair j
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul hsum)))

/-- RW5.  Part (2) for small `a`: Markov at level `N^{50}` and the union bound over `i`;
`C N · N^{-50} · N = C N^{-48} ≤ C N^{-30}`. -/
theorem row2_small_a (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ ∀ a : ℝ, 0 < a → a ≤ a₂ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        (Measure.pi fun _ : Fin N => mu g ρ) {X | 50 < Rval g a X} ≤
          ENNReal.ofReal (C * (N:ℝ)^(-30 : ℝ)) := by
  obtain ⟨a₂, h2, h2l, hpm⟩ := row2_power_moment g hg Cρ hCρ
  obtain ⟨C0, hC0, hdat⟩ := hKernel_data g hg Cρ hCρ
  refine ⟨a₂, h2, fun a ha haA => ?_⟩
  obtain ⟨C, hC, N₁, hN₁⟩ := hpm a ha haA
  obtain ⟨N₂, hN₂⟩ := hdat a ha (lt_of_le_of_lt haA h2l)
  refine ⟨C, hC, N₁ + N₂, fun ρ hρ N hN hN2 => ?_⟩
  have hKD := hN₂ N (by omega) hN2 ρ hρ
  have hmeas := hKD.measurable
  have := mu_probability g Cρ ρ hρ
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hN1
  have hcoord : ∀ i : Fin N,
      (Measure.pi fun _ : Fin N => mu g ρ) {X | 50 < rowSum g a X i}
        ≤ ENNReal.ofReal (C * (N:ℝ)^(-49 : ℝ)) := by
    intro i
    have hF : Measurable (fun X : Fin N → Position g =>
        ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * rowSum g a X i))) :=
      measurable_expRow (fun x y : Position g => hKernel g a N (x.val - y.val)) hmeas i
        (Real.log (N:ℝ))
    have hint : ∫⁻ X, ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * rowSum g a X i))
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * N) := by
      rw [row2_lintegral_pi_update (mu g ρ) i _ hF]
      calc ∫⁻ y, ∫⁻ X, ENNReal.ofReal (Real.exp (Real.log (N:ℝ) *
              rowSum g a (Function.update X i y) i)) ∂(Measure.pi fun _ : Fin N => mu g ρ)
              ∂(mu g ρ)
          ≤ ∫⁻ _y, ENNReal.ofReal (C * N) ∂(mu g ρ) :=
            lintegral_mono fun y => hN₁ ρ hρ N (by omega) hN2 (fun _ => y) i
        _ = ENNReal.ofReal (C * N) := by simp
    have hmk := mul_meas_ge_le_lintegral₀ (μ := Measure.pi fun _ : Fin N => mu g ρ)
      hF.aemeasurable
      (ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * 50)))
    have hsub : {X : Fin N → Position g | 50 < rowSum g a X i} ⊆
        {X | ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * 50))
          ≤ ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * rowSum g a X i))} := by
      intro X hX
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      exact mul_le_mul_of_nonneg_left (le_of_lt hX) hlog
    have h1 : ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * 50))
        * (Measure.pi fun _ : Fin N => mu g ρ) {X : Fin N → Position g | 50 < rowSum g a X i}
        ≤ ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * 50))
        * (Measure.pi fun _ : Fin N => mu g ρ) {X : Fin N → Position g |
            ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * 50))
              ≤ ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * rowSum g a X i))} :=
      mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)
    have h2 := h1.trans (hmk.trans hint)
    have hε : ENNReal.ofReal (Real.exp (Real.log (N:ℝ) * 50))
        = ENNReal.ofReal ((N:ℝ)^(50:ℝ)) := by
      rw [Real.rpow_def_of_pos hNpos]
    have key : ENNReal.ofReal ((N:ℝ)^(50:ℝ)) * ENNReal.ofReal (C * (N:ℝ)^(-49:ℝ))
        = ENNReal.ofReal (C * N) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : (N:ℝ)^(50:ℝ) * (N:ℝ)^(-49:ℝ) = N := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (N:ℝ)^(50:ℝ) * (C * (N:ℝ)^(-49:ℝ)) = C * ((N:ℝ)^(50:ℝ) * (N:ℝ)^(-49:ℝ)) := by ring
        _ = C * N := by rw [hpow]
    rw [hε, ← key] at h2
    have hne : ENNReal.ofReal ((N:ℝ)^(50:ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    exact (ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).mp h2
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hunion : {X : Fin N → Position g | 50 < Rval g a X} ⊆
      ⋃ i : Fin N, {X | 50 < rowSum g a X i} := by
    intro X hX
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin N => rowSum g a X i)
    have hi' : rowSum g a X i = Rval g a X := hi
    exact mem_iUnion.2 ⟨i, show 50 < rowSum g a X i by rw [hi']; exact hX⟩
  calc (Measure.pi fun _ : Fin N => mu g ρ) {X | 50 < Rval g a X}
      ≤ (Measure.pi fun _ : Fin N => mu g ρ) (⋃ i : Fin N, {X | 50 < rowSum g a X i}) :=
        measure_mono hunion
    _ ≤ ∑ i : Fin N, (Measure.pi fun _ : Fin N => mu g ρ) {X | 50 < rowSum g a X i} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (C * (N:ℝ)^(-49 : ℝ)) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = ENNReal.ofReal ((N:ℝ) * (C * (N:ℝ)^(-49 : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hNpos.le]
    _ ≤ ENNReal.ofReal (C * (N:ℝ)^(-30 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        have e : (N:ℝ) * (C * (N:ℝ)^(-49 : ℝ)) = C * (N:ℝ)^(-48 : ℝ) := by
          rw [show (-48:ℝ) = 1 + (-49) by norm_num, Real.rpow_add hNpos, Real.rpow_one]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) hC.le

end ThermalChaos.StopProofs
