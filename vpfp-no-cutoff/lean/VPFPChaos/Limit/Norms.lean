module

public import VPFPChaos.Limit.Kernel
public import VPFPChaos.Setting.Limit
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Group N1: norms of phase-space densities (blueprint `LIMIT.md`)

The Japanese bracket `jb v = ⟨v⟩`, the norm `normB G h = ‖h‖_1 + ‖⟨v⟩⁴ h‖_256` on the phase-space
domain, the spatial density `rhoOf h y = ∫ h(y,v) dv`, and the bound
`‖ρ_h‖_{L¹ ∩ L^{256}} ≤ C ‖h‖_B` (`rho_bounds`). The proof uses Hölder in `v` with the weight
`⟨v⟩^{-4}` (exponents `256/255`, `256`) and Tonelli on the product `cell × ℝ³`.

Main declarations: `jb`, `normB`, `rhoOf`, `perExt`, `rho_bounds`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

/-- The Japanese bracket `⟨v⟩ = (1 + |v|²)^{1/2}`. -/
noncomputable def jb (v : Pos) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- `‖h‖_B = ‖h‖_1 + ‖⟨v⟩⁴ h‖_p`, `p = 256`, over the phase-space domain `Ω` (paper L225-228).
Valued in `[0,∞]`, so that no integrability hypothesis is needed to state bounds. -/
noncomputable def normB {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Geometry)
    (h : Phase → F) : ℝ≥0∞ :=
  eLpNorm h 1 (volume.restrict G.domain) +
    eLpNorm (fun z => jb z.2 ^ 4 • h z) 256 (volume.restrict G.domain)

/-- Spatial density of `h : Phase → ℝ`: `ρ_h(y) = ∫ h(y, v) dv`. -/
noncomputable def rhoOf (h : Phase → ℝ) (y : Pos) : ℝ := ∫ v, h (y, v)

/-- Periodic extension of a function carried by `Ω`: `perExt G f (x, v) = f (wrap x, v)`. -/
noncomputable def perExt (G : Geometry) (f : Phase → ℝ) (z : Phase) : ℝ := f (G.wrap z.1, z.2)

/-- The defining identity `jb v ^ 2 = 1 + |v|²`. -/
theorem jb_sq (v : Pos) : jb v ^ 2 = 1 + ‖v‖ ^ 2 := by
  unfold jb
  exact Real.sq_sqrt (by positivity)

/-- The Japanese bracket is positive. -/
theorem jb_pos (v : Pos) : 0 < jb v := by
  unfold jb
  exact Real.sqrt_pos.mpr (by positivity)

/-- The Japanese bracket is measurable. -/
theorem measurable_jb : Measurable jb := by
  unfold jb
  exact Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_norm.pow_const 2))

/-- The weight `⟨v⟩^{-4}` raised to the Hölder exponent `256/255` has finite integral. -/
theorem jb_weight_lintegral_lt_top :
    ∫⁻ v : Pos, ENNReal.ofReal ((jb v ^ 4)⁻¹) ^ ((256 : ℝ) / 255) < ⊤ := by
  have hfin : ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 * ((256 : ℝ) / 255)) / 2)) < ⊤ := by
    have hr : (Module.finrank ℝ Pos : ℝ) < 4 * ((256 : ℝ) / 255) := by
      have : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
      rw [this]
      norm_num
    exact (integrable_rpow_neg_one_add_norm_sq (μ := volume) hr).lintegral_lt_top
  refine lt_of_eq_of_lt (lintegral_congr fun v => ?_) hfin
  have hx : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have hjp : jb v ^ 4 = (1 + ‖v‖ ^ 2) ^ 2 := by
    rw [show jb v ^ 4 = (jb v ^ 2) ^ 2 by ring, jb_sq]
  have e1 : ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ = (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hx.le, Real.rpow_two]
  have e2 : (-2 : ℝ) * ((256 : ℝ) / 255) = -(4 * ((256 : ℝ) / 255)) / 2 := by ring
  rw [hjp, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), e1,
    ← Real.rpow_mul hx.le, e2]

/-- `ENNReal.ofReal ‖x‖ = ‖x‖ₑ` for real numbers. -/
theorem ofReal_norm_real (x : ℝ) : ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]

/-- Pointwise triangle inequality for the spatial density. -/
theorem enorm_integral_le_lintegral (φ : Pos → ℝ) :
    ‖∫ v, φ v‖ₑ ≤ ∫⁻ v, ‖φ v‖ₑ := by
  calc ‖∫ v, φ v‖ₑ = ENNReal.ofReal ‖∫ v, φ v‖ := (ofReal_norm_real _).symm
    _ ≤ ENNReal.ofReal (ENNReal.toReal (∫⁻ v, ENNReal.ofReal ‖φ v‖)) :=
        ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm φ)
    _ ≤ ∫⁻ v, ENNReal.ofReal ‖φ v‖ := ENNReal.ofReal_toReal_le
    _ = ∫⁻ v, ‖φ v‖ₑ := lintegral_congr fun v => ofReal_norm_real _

/-- Hölder in `v` with weight `⟨v⟩^{-4}`: the `256`-th power of the `L¹` norm of a fibre is at most
a constant times the `256`-th power `L^{256}` norm of `⟨v⟩⁴ φ`. -/
theorem holder_fiber {φ : Pos → ℝ} (hφ : Measurable φ) :
    (∫⁻ v, ‖φ v‖ₑ) ^ (256 : ℝ) ≤
      (∫⁻ v, ENNReal.ofReal ((jb v ^ 4)⁻¹) ^ ((256 : ℝ) / 255)) ^ (255 : ℝ) *
        ∫⁻ v, (ENNReal.ofReal (jb v ^ 4 * ‖φ v‖)) ^ (256 : ℝ) := by
  have hconj : Real.HolderConjugate ((256 : ℝ) / 255) 256 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfm : Measurable fun v : Pos => ENNReal.ofReal ((jb v ^ 4)⁻¹) :=
    ENNReal.measurable_ofReal.comp ((measurable_jb.pow_const 4).inv)
  have hgm : Measurable fun v : Pos => ENNReal.ofReal (jb v ^ 4 * ‖φ v‖) :=
    ENNReal.measurable_ofReal.comp ((measurable_jb.pow_const 4).mul hφ.norm)
  have hpt : ∀ v : Pos, ‖φ v‖ₑ =
      (fun v : Pos => ENNReal.ofReal ((jb v ^ 4)⁻¹)) v *
        (fun v : Pos => ENNReal.ofReal (jb v ^ 4 * ‖φ v‖)) v := by
    intro v
    have hpos : jb v ^ 4 ≠ 0 := pow_ne_zero _ (jb_pos v).ne'
    simp only
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (jb_pos v).le 4)), ← ofReal_norm_real]
    congr 1
    exact (inv_mul_cancel_left₀ hpos _).symm
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Pos) hconj hfm.aemeasurable
    hgm.aemeasurable
  calc (∫⁻ v, ‖φ v‖ₑ) ^ (256 : ℝ)
      = (∫⁻ v, ((fun v : Pos => ENNReal.ofReal ((jb v ^ 4)⁻¹)) v *
          (fun v : Pos => ENNReal.ofReal (jb v ^ 4 * ‖φ v‖)) v)) ^ (256 : ℝ) := by
        congr 1
        exact lintegral_congr hpt
    _ ≤ ((∫⁻ v, ENNReal.ofReal ((jb v ^ 4)⁻¹) ^ ((256 : ℝ) / 255)) ^ (1 / ((256 : ℝ) / 255)) *
          (∫⁻ v, (ENNReal.ofReal (jb v ^ 4 * ‖φ v‖)) ^ (256 : ℝ)) ^ (1 / (256 : ℝ))) ^ (256 : ℝ) :=
        ENNReal.rpow_le_rpow hH (by norm_num)
    _ = (∫⁻ v, ENNReal.ofReal ((jb v ^ 4)⁻¹) ^ ((256 : ℝ) / 255)) ^ (255 : ℝ) *
          ∫⁻ v, (ENNReal.ofReal (jb v ^ 4 * ‖φ v‖)) ^ (256 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- Restriction of the integral over `s ×ˢ univ` to an iterated integral. -/
theorem lintegral_prod_cell (s : Set Pos) (g : Phase → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z in s ×ˢ (univ : Set Pos), g z = ∫⁻ x in s, ∫⁻ v, g (x, v) := by
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod (volume : Measure Pos) from rfl,
    ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hg.aemeasurable]

/-- **Group N1 (`rho_bounds`).** For `h` measurable and periodic in position, the spatial density
`ρ_h` satisfies `‖ρ_h‖_{L¹(cell)} + ‖ρ_h‖_{L^{256}(cell)} ≤ C ‖h‖_B`. -/
theorem rho_bounds (G : Geometry) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : Phase → ℝ}, Measurable h →
    (∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) →
    eLpNorm (rhoOf h) 1 (volume.restrict G.cell) + eLpNorm (rhoOf h) 256 (volume.restrict G.cell)
      ≤ ENNReal.ofReal C * normB G h := by
  set Acoef : ℝ≥0∞ := (∫⁻ v : Pos, ENNReal.ofReal ((jb v ^ 4)⁻¹) ^ ((256 : ℝ) / 255)) ^ (255 : ℝ)
    with hAcoef
  have hAfin : Acoef < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    jb_weight_lintegral_lt_top.ne
  set C0 : ℝ := Acoef.toReal ^ ((1 : ℝ) / 256) with hC0
  refine ⟨max 1 C0, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro h hh _hper
  unfold normB
  have hrhoAE : AEStronglyMeasurable (rhoOf h) (volume.restrict G.cell) :=
    (StronglyMeasurable.integral_prod_right' hh.stronglyMeasurable).aestronglyMeasurable
  -- L^1 part
  have hL1 : eLpNorm (rhoOf h) 1 (volume.restrict G.cell) ≤
      eLpNorm h 1 (volume.restrict G.domain) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hrhoAE, eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
    have hcm : Measurable fun z : Phase => ‖h z‖ₑ := hh.eNorm
    calc ∫⁻ y in G.cell, ‖rhoOf h y‖ₑ ≤ ∫⁻ y in G.cell, ∫⁻ v, ‖h (y, v)‖ₑ :=
          lintegral_mono fun y => enorm_integral_le_lintegral (fun v => h (y, v))
      _ = ∫⁻ z in G.domain, ‖h z‖ₑ := (lintegral_prod_cell G.cell (fun z => ‖h z‖ₑ) hcm).symm
  -- L^256 part
  have hT : ∫⁻ z in G.domain, ‖jb z.2 ^ 4 • h z‖ₑ ^ (256 : ℝ) =
      ∫⁻ z in G.domain, (ENNReal.ofReal (jb z.2 ^ 4 * ‖h z‖)) ^ (256 : ℝ) := by
    refine lintegral_congr fun z => ?_
    congr 1
    rw [← ofReal_norm_real, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos (jb_pos _) 4)]
  have hgm : Measurable fun z : Phase => (ENNReal.ofReal (jb z.2 ^ 4 * ‖h z‖)) ^ (256 : ℝ) :=
    (ENNReal.measurable_ofReal.comp
      (((measurable_jb.comp measurable_snd).pow_const 4).mul hh.norm)).pow_const _
  have hS : ∫⁻ y in G.cell, ‖rhoOf h y‖ₑ ^ (256 : ℝ) ≤
      Acoef * ∫⁻ z in G.domain, (ENNReal.ofReal (jb z.2 ^ 4 * ‖h z‖)) ^ (256 : ℝ) := by
    have hpt : ∀ y : Pos, ‖rhoOf h y‖ₑ ^ (256 : ℝ) ≤
        Acoef * ∫⁻ v, (ENNReal.ofReal (jb v ^ 4 * ‖h (y, v)‖)) ^ (256 : ℝ) := by
      intro y
      have hφ : Measurable fun v : Pos => h (y, v) :=
        hh.comp (measurable_const.prodMk measurable_id)
      calc ‖rhoOf h y‖ₑ ^ (256 : ℝ) ≤ (∫⁻ v, ‖h (y, v)‖ₑ) ^ (256 : ℝ) :=
            ENNReal.rpow_le_rpow (enorm_integral_le_lintegral (fun v => h (y, v))) (by norm_num)
        _ ≤ _ := holder_fiber hφ
    calc ∫⁻ y in G.cell, ‖rhoOf h y‖ₑ ^ (256 : ℝ)
        ≤ ∫⁻ y in G.cell, Acoef * ∫⁻ v, (ENNReal.ofReal (jb v ^ 4 * ‖h (y, v)‖)) ^ (256 : ℝ) :=
          lintegral_mono fun y => hpt y
      _ = Acoef * ∫⁻ y in G.cell, ∫⁻ v, (ENNReal.ofReal (jb v ^ 4 * ‖h (y, v)‖)) ^ (256 : ℝ) :=
          lintegral_const_mul' _ _ hAfin.ne
      _ = Acoef * ∫⁻ z in G.cell ×ˢ (univ : Set Pos),
            (ENNReal.ofReal (jb z.2 ^ 4 * ‖h z‖)) ^ (256 : ℝ) := by
          rw [lintegral_prod_cell G.cell _ hgm]
      _ = _ := rfl
  have hAC : Acoef ^ ((1 : ℝ) / 256) = ENNReal.ofReal C0 := by
    rw [hC0]
    conv_lhs => rw [← ENNReal.ofReal_toReal hAfin.ne]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
  have hexp : (256 : ℝ≥0∞).toReal = 256 := by norm_num
  have hL256 : eLpNorm (rhoOf h) 256 (volume.restrict G.cell) ≤
      ENNReal.ofReal C0 * eLpNorm (fun z => jb z.2 ^ 4 • h z) 256 (volume.restrict G.domain) := by
    have hMAE : AEStronglyMeasurable (fun z => jb z.2 ^ 4 • h z) (volume.restrict G.domain) :=
      (((measurable_jb.comp measurable_snd).pow_const 4).smul hh).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hrhoAE,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hMAE, hexp]
    have hT' : (∫⁻ z in G.domain, ‖jb z.2 ^ 4 • h z‖ₑ ^ (256 : ℝ)) ^ ((1 : ℝ) / 256) =
        (∫⁻ z in G.domain, (ENNReal.ofReal (jb z.2 ^ 4 * ‖h z‖)) ^ (256 : ℝ)) ^ ((1 : ℝ) / 256) := by
      rw [hT]
    rw [one_div] at hT' ⊢
    calc (∫⁻ y in G.cell, ‖rhoOf h y‖ₑ ^ (256 : ℝ)) ^ (256 : ℝ)⁻¹
        ≤ (Acoef * ∫⁻ z in G.domain, (ENNReal.ofReal (jb z.2 ^ 4 * ‖h z‖)) ^ (256 : ℝ)) ^
            (256 : ℝ)⁻¹ := ENNReal.rpow_le_rpow hS (by norm_num)
      _ = Acoef ^ ((256 : ℝ)⁻¹) * (∫⁻ z in G.domain, (ENNReal.ofReal (jb z.2 ^ 4 * ‖h z‖)) ^
            (256 : ℝ)) ^ ((256 : ℝ)⁻¹) := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal C0 * (∫⁻ z in G.domain, ‖jb z.2 ^ 4 • h z‖ₑ ^ (256 : ℝ)) ^
            (256 : ℝ)⁻¹ := by
          rw [hT, ← hAC, ← one_div]
  -- combine
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 C0) := ENNReal.one_le_ofReal.mpr (le_max_left _ _)
  calc eLpNorm (rhoOf h) 1 (volume.restrict G.cell) + eLpNorm (rhoOf h) 256 (volume.restrict G.cell)
      ≤ eLpNorm h 1 (volume.restrict G.domain) +
          ENNReal.ofReal C0 * eLpNorm (fun z => jb z.2 ^ 4 • h z) 256 (volume.restrict G.domain) :=
        add_le_add hL1 hL256
    _ ≤ ENNReal.ofReal (max 1 C0) * eLpNorm h 1 (volume.restrict G.domain) +
          ENNReal.ofReal (max 1 C0) * eLpNorm (fun z => jb z.2 ^ 4 • h z) 256
            (volume.restrict G.domain) :=
        add_le_add (le_mul_of_one_le_left zero_le h1)
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)
    _ = ENNReal.ofReal (max 1 C0) * (eLpNorm h 1 (volume.restrict G.domain) +
          eLpNorm (fun z => jb z.2 ^ 4 • h z) 256 (volume.restrict G.domain)) := (mul_add _ _ _).symm

/-! ## The initial datum lies in `B` with a bound depending only on the data parameters (N4) -/

/-- `(1+t)^{512} ≤ C e^{αt}` for `t ≥ 0`, with `C = 2^{512}(1 + 512!/α^{512})`. -/
theorem poly_le_exp {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ (512 : ℕ) ≤ C * Real.exp (α * t) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ((512 : ℕ).factorial : ℝ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ 512 := ⟨_, rfl⟩
  have hfac : 0 < F := by
    rw [hF]
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hPnn : 0 ≤ P := by
    rw [hP]
    positivity
  have hα' : 0 < α ^ 512 := pow_pos hα 512
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = F / α ^ 512 := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by
    rw [hK']
    exact div_nonneg hfac.le hα'.le
  refine ⟨P * (1 + K'), mul_nonneg hPnn (by linarith), fun t ht => ?_⟩
  have hE1 : 1 ≤ Real.exp (α * t) := Real.one_le_exp (mul_nonneg hα.le ht)
  have hser := Real.pow_div_factorial_le_exp (α * t) (mul_nonneg hα.le ht) 512
  rw [← hF, div_le_iff₀ hfac] at hser
  have hpowt : α ^ 512 * t ^ 512 ≤ Real.exp (α * t) * F := by
    rw [← mul_pow]
    exact hser
  have ht512 : t ^ 512 ≤ K' * Real.exp (α * t) := by
    rw [hK', div_mul_eq_mul_div, le_div_iff₀ hα']
    linarith [mul_comm (t ^ 512) (α ^ 512), mul_comm (Real.exp (α * t)) F]
  have hsq : (1 + t) ^ (512 : ℕ) ≤ P * (1 + t ^ 512) := by
    have h3 : (0 : ℝ) ≤ t ^ 512 := pow_nonneg ht _
    rw [hP]
    rcases le_total t 1 with h | h
    · have h1 : (1 + t) ^ (512 : ℕ) ≤ (2 : ℝ) ^ 512 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 512
      exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    · have h1 : (1 + t) ^ (512 : ℕ) ≤ (2 * t) ^ 512 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 512
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hEP : P ≤ P * Real.exp (α * t) := le_mul_of_one_le_right hPnn hE1
  calc (1 + t) ^ (512 : ℕ) ≤ P * (1 + t ^ 512) := hsq
    _ ≤ P * (1 + K' * Real.exp (α * t)) := mul_le_mul_of_nonneg_left (by linarith) hPnn
    _ = P + P * K' * Real.exp (α * t) := by ring
    _ ≤ P * Real.exp (α * t) + P * K' * Real.exp (α * t) := add_le_add hEP le_rfl
    _ = P * (1 + K') * Real.exp (α * t) := by ring

/-- The support of the domain: `measurableSet_cell`. -/
theorem measurableSet_cell (G : Geometry) : MeasurableSet G.cell := by
  cases G with
  | whole => exact MeasurableSet.univ
  | torus =>
    have e : Geometry.cell Geometry.torus = ⋂ i : Fin 3, (fun x : Pos => x i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
      ext x
      simp [Geometry.cell, Set.mem_Ico]
    rw [e]
    exact MeasurableSet.iInter fun i =>
      (by fun_prop : Measurable fun x : Pos => x i) measurableSet_Ico

/-- `wrap` is the identity on the cell. -/
theorem wrap_eq_self_of_mem_cell (G : Geometry) {x : Pos} (hx : x ∈ G.cell) : G.wrap x = x := by
  cases G with
  | whole => rfl
  | torus =>
    ext i
    have hi : x i ∈ Set.Ico (0 : ℝ) 1 := hx i
    simp [Geometry.wrap, Int.fract_eq_self.mpr hi]

/-- The pointwise weighted `L^{256}` bound: `(⟨v⟩⁴ f)^{256} ≤ C Λ^{255} e^{α|v|²} f` for `0 ≤ f ≤ Λ`. -/
theorem pointwise_weight {α Cp Λ : ℝ} (hCp0 : 0 ≤ Cp)
    (hCp : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ (512 : ℕ) ≤ Cp * Real.exp (α * t))
    (hΛ0 : 0 ≤ Λ) (z : Phase) (f : ℝ) (hf : 0 ≤ f) (hfz : f ≤ Λ) :
    ‖jb z.2 ^ 4 • f‖ₑ ^ (256 : ℝ) ≤
      ENNReal.ofReal (Cp * Λ ^ (255 : ℕ)) * ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * f) := by
  have hj4 : jb z.2 ^ 4 = (1 + ‖z.2‖ ^ 2) ^ 2 := by
    rw [show jb z.2 ^ 4 = (jb z.2 ^ 2) ^ 2 by ring, jb_sq]
  have ha0 : 0 ≤ jb z.2 ^ 4 * f := mul_nonneg (pow_nonneg (jb_pos _).le 4) hf
  have hnorm : ‖jb z.2 ^ 4 • f‖ₑ = ENNReal.ofReal (jb z.2 ^ 4 * f) := by
    rw [← ofReal_norm_real, norm_smul, Real.norm_of_nonneg (pow_nonneg (jb_pos _).le 4),
      Real.norm_of_nonneg hf]
  rw [hnorm, ENNReal.ofReal_rpow_of_nonneg ha0 (by norm_num), ← ENNReal.ofReal_mul
    (mul_nonneg hCp0 (pow_nonneg hΛ0 _))]
  apply ENNReal.ofReal_le_ofReal
  rw [show (256 : ℝ) = ((256 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpoly := hCp (‖z.2‖ ^ 2) (by positivity)
  have hfpow : f ^ (256 : ℕ) ≤ Λ ^ (255 : ℕ) * f := by
    calc f ^ (256 : ℕ) = f * f ^ (255 : ℕ) := by ring
      _ ≤ f * Λ ^ (255 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hfz 255) hf
      _ = Λ ^ (255 : ℕ) * f := by ring
  have hj256 : (jb z.2 ^ 4) ^ (256 : ℕ) = (1 + ‖z.2‖ ^ 2) ^ (512 : ℕ) := by
    rw [hj4]
    ring
  calc (jb z.2 ^ 4 * f) ^ (256 : ℕ) = (jb z.2 ^ 4) ^ (256 : ℕ) * f ^ (256 : ℕ) := by ring
    _ ≤ (Cp * Real.exp (α * ‖z.2‖ ^ 2)) * (Λ ^ (255 : ℕ) * f) :=
        mul_le_mul (hj256.trans_le hpoly) hfpow (pow_nonneg hf _)
          (mul_nonneg hCp0 (Real.exp_pos _).le)
    _ = Cp * Λ ^ (255 : ℕ) * (Real.exp (α * ‖z.2‖ ^ 2) * f) :=
        mul_mul_mul_comm Cp (Real.exp (α * ‖z.2‖ ^ 2)) (Λ ^ (255 : ℕ)) f

/-- **Group N4 (`data_normB_le`).** The initial datum has `‖f_in‖_B` bounded by a constant
depending only on `α, Mα, Λ`. Proof: `perExt` equals `f_in` on the domain; the `L¹` part is at most `1`
by normalisation; for the `L^{256}` part `(⟨v⟩⁴ f)^{256} = ⟨v⟩^{1024} f^{256} ≤ C_α Λ^{255} e^{α|v|²} f`
(`poly_le_exp`), so its integral is at most `C_α Λ^{255} Mα`. -/
theorem data_normB_le (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) : ∃ B0 : ℝ, 0 ≤ B0 ∧
    ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      normB I.geom (perExt I.geom fIn) ≤ ENNReal.ofReal B0 := by
  obtain ⟨Cp, hCp0, hCp⟩ := poly_le_exp hα
  refine ⟨1 + (max 0 (Cp * (max 0 Λ) ^ (255 : ℕ) * max 0 Mα)) ^ ((1 : ℝ) / 256),
    add_nonneg zero_le_one (Real.rpow_nonneg (le_max_left _ _) _), ?_⟩
  intro fIn hfIn
  obtain ⟨hm, hf0, hfΛ, _, hint1, hMα⟩ := hfIn
  have hΛ0 : 0 ≤ Λ := (hf0 0).trans (hfΛ 0)
  have hMα1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Mα := by
    have h1le : (1 : ℝ≥0∞) ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * fIn z) := by
      rw [← hint1]
      refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
      exact le_mul_of_one_le_left (hf0 z) (Real.one_le_exp (mul_nonneg hα.le (by positivity)))
    exact h1le.trans hMα
  have hMα0 : 0 ≤ Mα := by
    have := ENNReal.one_le_ofReal.mp hMα1
    linarith
  have hKeq : max 0 (Cp * (max 0 Λ) ^ (255 : ℕ) * max 0 Mα) = Cp * Λ ^ (255 : ℕ) * Mα := by
    rw [max_eq_right hΛ0, max_eq_right hMα0]
    exact max_eq_right (mul_nonneg (mul_nonneg hCp0 (pow_nonneg hΛ0 _)) hMα0)
  rw [hKeq]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Cp * Λ ^ (255 : ℕ) * Mα := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg hCp0 (pow_nonneg hΛ0 _)) hMα0
  rw [← hK]
  have hdomm : MeasurableSet I.geom.domain :=
    (measurableSet_cell I.geom).prod MeasurableSet.univ
  -- `perExt` agrees with `fIn` on the domain
  have hae : perExt I.geom fIn =ᵐ[volume.restrict I.geom.domain] fIn := by
    refine (ae_restrict_iff' hdomm).mpr (ae_of_all _ fun z hz => ?_)
    unfold perExt
    rw [wrap_eq_self_of_mem_cell I.geom hz.1]
  have hae' : (fun z => jb z.2 ^ 4 • perExt I.geom fIn z) =ᵐ[volume.restrict I.geom.domain]
      (fun z => jb z.2 ^ 4 • fIn z) :=
    hae.mono fun z hz => by simp only [hz]
  unfold normB
  rw [eLpNorm_congr_ae hae, eLpNorm_congr_ae hae']
  -- L^1 part
  have hL1 : eLpNorm fIn 1 (volume.restrict I.geom.domain) ≤ 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    have hnorm : ∀ z, ‖fIn z‖ₑ = ENNReal.ofReal (fIn z) := fun z => by
      rw [← ofReal_norm_real, Real.norm_of_nonneg (hf0 z)]
    calc ∫⁻ z, ‖fIn z‖ₑ ∂(volume.restrict I.geom.domain)
        ≤ ∫⁻ z, ‖fIn z‖ₑ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ z, ENNReal.ofReal (fIn z) := lintegral_congr hnorm
      _ = 1 := hint1
  -- L^{256} part
  have hexp : (256 : ℝ≥0∞).toReal = 256 := by norm_num
  have hpt : ∀ z : Phase, ‖jb z.2 ^ 4 • fIn z‖ₑ ^ (256 : ℝ) ≤
      ENNReal.ofReal (Cp * Λ ^ (255 : ℕ)) * ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * fIn z) :=
    fun z => pointwise_weight hCp0 hCp hΛ0 z (fIn z) (hf0 z) (hfΛ z)
  have hL256 : eLpNorm (fun z => jb z.2 ^ 4 • fIn z) 256 (volume.restrict I.geom.domain) ≤
      ENNReal.ofReal (K ^ ((1 : ℝ) / 256)) := by
    have hmeas : AEStronglyMeasurable (fun z => jb z.2 ^ 4 • fIn z)
        (volume.restrict I.geom.domain) :=
      (((measurable_jb.comp measurable_snd).pow_const 4).smul hm).aestronglyMeasurable
    have hint : ∫⁻ z, ‖jb z.2 ^ 4 • fIn z‖ₑ ^ (256 : ℝ) ∂(volume.restrict I.geom.domain) ≤
        ENNReal.ofReal K := by
      calc ∫⁻ z, ‖jb z.2 ^ 4 • fIn z‖ₑ ^ (256 : ℝ) ∂(volume.restrict I.geom.domain)
          ≤ ∫⁻ z, ‖jb z.2 ^ 4 • fIn z‖ₑ ^ (256 : ℝ) := lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ∫⁻ z, ENNReal.ofReal (Cp * Λ ^ (255 : ℕ)) *
              ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * fIn z) := lintegral_mono hpt
        _ = ENNReal.ofReal (Cp * Λ ^ (255 : ℕ)) *
              ∫⁻ z, ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * fIn z) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Cp * Λ ^ (255 : ℕ)) * ENNReal.ofReal Mα :=
              mul_le_mul_of_nonneg_left hMα zero_le
        _ = ENNReal.ofReal K := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hCp0 (pow_nonneg hΛ0 _)), hK]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas, hexp]
    refine (ENNReal.rpow_le_rpow hint (by norm_num : (0 : ℝ) ≤ 1 / 256)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hK0 (by norm_num : (0 : ℝ) ≤ 1 / 256)]
  -- combine
  calc eLpNorm fIn 1 (volume.restrict I.geom.domain) +
        eLpNorm (fun z => jb z.2 ^ 4 • fIn z) 256 (volume.restrict I.geom.domain)
      ≤ 1 + ENNReal.ofReal (K ^ ((1 : ℝ) / 256)) := add_le_add hL1 hL256
    _ = ENNReal.ofReal (1 + K ^ ((1 : ℝ) / 256)) := by
        rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hK0 ((1 : ℝ) / 256)),
          ENNReal.ofReal_one]

end VPFPChaos
