module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Short.S2Log.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S1Intro.EntropyAux

/-!
# Remark 2(ii) of rev3: entropy bound when `W = f_in`

Realises Remark 2(ii) of rev3 (L230-237; node B.1.3): "When `W = f_in` we also obtain
`sup_{t ≤ T} Ent(F_N(t) | f_t^{⊗N}) ≲ N^{α_β + ν}`, where `Ent(P | Q) := ∫ log(dP/dQ) dP` when
`P ≪ Q` and `+∞` otherwise." Mathlib's `InformationTheory.klDiv` is this quantity for probability
measures (`+∞` unless `P ≪ Q`), so `Ent(F_N(t) | f_t^{⊗N}) = klDiv (law of Z(t)) (f_t dz)^{⊗N}`.
The following sentence ("in general the entropy estimate holds with `f_t` replaced by a positive
density `g_t` at `L¹` distance `O(1/N)`") is the entropy clause of the deduction relative to `g`
(B.2.12, `long_deduction`) and is not repeated here.

Reading: "`W = f_in`" is `IsLongDatum fin n fin` (so `f_in` is a positive `C²` density, the reference
density is the datum itself, and `g_t = f_t`, L566); `C` depends on `ω, T, β, c, C₀, ν, n` and the
datum, chosen before `f`, `N`, `K_ε`, `Φ`; hypotheses of Theorem 1 as in `LongMainStatement`
(`β ≤ 67/120 ∨ DispersionHyp`, D17), `N ≥ 2` (D6).

Main declarations: `remark2ii_entropy`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Remark 2(ii)** (rev3 L230-233; B.1.3): `sup_{t ≤ T} Ent(F_N(t) | f_t^{⊗N}) ≤ C N^{α_β + ν}`
when `W = f_in`. -/
theorem remark2ii_entropy :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ ν : ℝ, 0 < ν → ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum fin n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
            (Measure.pi (fun _ : Fin N => vlasovMeasure f t)) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (alphaBeta β + ν)) := by
  intro ω hωmem T hT β hβ c hc C₀ ν hν n fin hdata
  have hω : ω = 1 ∨ ω = -1 := by simpa using hωmem
  obtain ⟨Cm, hCm⟩ :=
    long_main_holds ω hωmem T hT β hβ c hc C₀ 4 ν (by norm_num) hν fin n fin hdata
  obtain ⟨Cw, αw, hvb⟩ := vp_bounds_long ω hωmem T hT fin n fin hdata
  obtain ⟨Kg, hKg⟩ := hdata.W_grad
  have hpos : ∀ z, 0 < fin z := hdata.W_pos
  have hfd : Differentiable ℝ fin := hdata.W_contDiff.differentiable (by norm_num)
  have hfinm : Measurable fin := (continuous_fin_of_isLongDatum hdata).measurable
  have hfnn : ∀ z, 0 ≤ fin z := fun z => (hpos z).le
  obtain ⟨Gc, hGc⟩ : ∃ G : ℝ, G = |Kg| * (|Cw| * ((1 + |C₀| + |Cw|) * Real.exp T)) :=
    ⟨_, rfl⟩
  refine ⟨|Cm| + |Cm| * Gc, ?_⟩
  intro f hf hf0 hdisp N hN Kε hKε Φ hΦ t ht
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hC₀ : 0 ≤ C₀ := by
    have h := hKε.lipConst_nonneg
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 h
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (N : ℝ) ^ (2 * β) := ⟨_, rfl⟩
  have he : (cutoffScale β N)⁻¹ ^ 2 = X := by
    rw [hX]
    unfold cutoffScale
    rw [← Real.rpow_neg hN0.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    ring_nf
  have hX1 : 1 ≤ X := by
    rw [hX]; exact Real.one_le_rpow hNr (by linarith [hβ.1])
  have hX3 : X ≤ (N : ℝ) ^ (3 : ℕ) := by
    rw [hX, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by norm_num; linarith [hβ.2])
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have hvbf := hvb f hf hf0 φ hφ
  have hI0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (((hvbf.flow_bounds 0 hI0 0 hI0).2 0).1)
  have hCwabs : |Cw| = Cw := abs_of_nonneg hCw0
  have hGc0 : 0 ≤ Gc := by rw [hGc]; positivity
  have hfm : Measurable (f t) :=
    (hf.contDiff.continuous.comp (Continuous.prodMk_right t)).measurable
  have hfpos : ∀ z, 0 < f t z := fun z => by
    rw [← vpSolution_comp_characteristic hω hf hφ 0 t z, hf0]
    exact hpos _
  have hmass : ∫ z, f t z = 1 := vp_mass_eq_one_of_isLongDatum hω hdata hf hf0 t
  have hprob := isProbabilityMeasure_initialLaw_of_isLongDatum hdata N
  have hΦc := continuous_particleFlow_of_isCutoffKernel hKε hΦ
  obtain ⟨-, hbad, -⟩ := hCm f hf hf0 hdisp φ hφ N hN Kε hKε Φ hΦ
  -- deterministic bound on `λ(t)`, uniform in the configuration
  have hKN : ∀ Z₀ : Config N, |logRatio Φ f fin t Z₀| ≤ (N : ℝ) * (Gc * X) := by
    intro Z₀
    have h1 := logRatio_abs_le hω hε hC₀ hKε hΦ hf hf0 hφ hfd hpos hKg hvbf ht Z₀
    rw [he] at h1
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    rw [hGc, hCwabs]
    have hexp : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 ht.2
    have hXle : (1 + |C₀|) * X + Cw ≤ (1 + |C₀| + Cw) * X := by
      nlinarith [mul_nonneg hCw0 (sub_nonneg.2 hX1)]
    calc |Kg| * (Cw * (((1 + |C₀|) * X + Cw) * Real.exp t))
        ≤ |Kg| * (Cw * (((1 + |C₀| + Cw) * X) * Real.exp T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul hXle hexp (Real.exp_nonneg t)
              (mul_nonneg (by linarith [abs_nonneg C₀]) (by linarith))) hCw0) (abs_nonneg _)
      _ = |Kg| * (Cw * ((1 + |C₀| + Cw) * Real.exp T)) * X := by ring
  have hint : Integrable (logRatio Φ f fin t) (initialLaw fin N) := by
    refine Integrable.mono' (integrable_const ((N : ℝ) * (Gc * X)))
      (logRatio_measurable hΦc hfinm hfm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs]
    exact hKN Z
  rw [klDiv_map_eq_ofReal_integral_logRatio hε hC₀ hKε hΦ hfinm hfnn hfm hfpos hmass hint]
  refine ENNReal.ofReal_le_ofReal ?_
  have hα : 0 ≤ alphaBeta β + ν := by
    have h1 : 0 ≤ alphaBeta β := by
      unfold alphaBeta
      exact le_max_of_le_left (by linarith [hβ.1])
    linarith
  have hNa : (1 : ℝ) ≤ (N : ℝ) ^ (alphaBeta β + ν) := Real.one_le_rpow hNr hα
  have hNa0 : (0 : ℝ) ≤ (N : ℝ) ^ (alphaBeta β + ν) := by linarith
  have hSm : MeasurableSet
      {Z₀ : Config N | |Cm| * (N : ℝ) ^ (alphaBeta β + ν) < logRatio Φ f fin t Z₀} :=
    measurableSet_lt measurable_const (logRatio_measurable hΦc hfinm hfm)
  set S : Set (Config N) :=
    {Z₀ : Config N | |Cm| * (N : ℝ) ^ (alphaBeta β + ν) < logRatio Φ f fin t Z₀} with hS
  have hSbad : initialLaw fin N S ≤ ENNReal.ofReal (Cm * (N : ℝ) ^ (-(4 : ℝ))) := by
    refine le_trans (measure_mono ?_) hbad
    intro Z₀ hZ
    simp only [Set.mem_ofPred_eq]
    intro hgood
    have h1 := (hgood.2 t ht).2.2
    simp only [hS, Set.mem_ofPred_eq] at hZ
    have h2 : Cm * (N : ℝ) ^ (alphaBeta β + ν) ≤ |Cm| * (N : ℝ) ^ (alphaBeta β + ν) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hNa0
    linarith [le_abs_self (logRatio Φ f fin t Z₀)]
  have hμS : (initialLaw fin N S).toReal ≤ |Cm| * (N : ℝ) ^ (-(4 : ℝ)) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hSbad.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hpt : ∀ Z₀ : Config N, logRatio Φ f fin t Z₀ ≤
      |Cm| * (N : ℝ) ^ (alphaBeta β + ν) + S.indicator (fun _ => (N : ℝ) * (Gc * X)) Z₀ := by
    intro Z₀
    by_cases hZ : Z₀ ∈ S
    · rw [Set.indicator_of_mem hZ]
      have h1 := hKN Z₀
      have h2 : 0 ≤ |Cm| * (N : ℝ) ^ (alphaBeta β + ν) := mul_nonneg (abs_nonneg _) hNa0
      linarith [le_abs_self (logRatio Φ f fin t Z₀)]
    · rw [Set.indicator_of_notMem hZ]
      simp only [hS, Set.mem_ofPred_eq, not_lt] at hZ
      linarith
  have hint_ind : Integrable (S.indicator (fun _ => (N : ℝ) * (Gc * X))) (initialLaw fin N) :=
    (integrable_const _).indicator hSm
  have hNX : (N : ℝ) * X * (N : ℝ) ^ (-(4 : ℝ)) ≤ 1 := by
    have h4 : (N : ℝ) ^ (-(4 : ℝ)) = ((N : ℝ) ^ 4)⁻¹ := by
      rw [Real.rpow_neg hN0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4]
    calc (N : ℝ) * X * ((N : ℝ) ^ 4)⁻¹ ≤ (N : ℝ) * (N : ℝ) ^ 3 * ((N : ℝ) ^ 4)⁻¹ := by
          gcongr
      _ = 1 := by field_simp
  have hA : (N : ℝ) * (Gc * X) * (|Cm| * (N : ℝ) ^ (-(4 : ℝ))) ≤ |Cm| * Gc := by
    have e : (N : ℝ) * (Gc * X) * (|Cm| * (N : ℝ) ^ (-(4 : ℝ))) =
        (|Cm| * Gc) * ((N : ℝ) * X * (N : ℝ) ^ (-(4 : ℝ))) := by ring
    rw [e]
    calc (|Cm| * Gc) * ((N : ℝ) * X * (N : ℝ) ^ (-(4 : ℝ))) ≤ (|Cm| * Gc) * 1 :=
          mul_le_mul_of_nonneg_left hNX (mul_nonneg (abs_nonneg _) hGc0)
      _ = |Cm| * Gc := mul_one _
  have hB : |Cm| * Gc ≤ |Cm| * Gc * (N : ℝ) ^ (alphaBeta β + ν) :=
    le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hGc0) hNa
  have hK0 : 0 ≤ (N : ℝ) * (Gc * X) := mul_nonneg hN0.le (mul_nonneg hGc0 (by linarith))
  have hKμ := mul_le_mul_of_nonneg_left hμS hK0
  have hCfin : (|Cm| + |Cm| * Gc) * (N : ℝ) ^ (alphaBeta β + ν) =
      |Cm| * (N : ℝ) ^ (alphaBeta β + ν) + |Cm| * Gc * (N : ℝ) ^ (alphaBeta β + ν) := by ring
  calc ∫ Z₀, logRatio Φ f fin t Z₀ ∂initialLaw fin N
      ≤ ∫ Z₀, (|Cm| * (N : ℝ) ^ (alphaBeta β + ν) +
          S.indicator (fun _ => (N : ℝ) * (Gc * X)) Z₀) ∂initialLaw fin N :=
        integral_mono hint ((integrable_const _).add hint_ind) hpt
    _ = |Cm| * (N : ℝ) ^ (alphaBeta β + ν) +
          (N : ℝ) * (Gc * X) * (initialLaw fin N S).toReal := by
        rw [integral_add (integrable_const _) hint_ind, integral_const,
          integral_indicator_const _ hSm]
        simp [measureReal_def, smul_eq_mul]
        ring
    _ ≤ (|Cm| + |Cm| * Gc) * (N : ℝ) ^ (alphaBeta β + ν) := by
        rw [hCfin]
        linarith

end CoulombCutoff
