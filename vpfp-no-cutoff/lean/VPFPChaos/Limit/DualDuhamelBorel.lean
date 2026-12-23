module

public import VPFPChaos.Limit.DualDuhamelMain
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan

/-!
# Dual Duhamel formula: Borel test functions (group M1, end)

A bounded periodic Borel function is, almost everywhere for a given finite measure and for the
Lebesgue measure, the limit of continuous periodic functions with the same bound
(`dd_borel_approx`): on the torus one factors it through `x ↦ (e^{2πi x_j})_j`. With
`dd_dual_cont` and `dd_dual_limit_ae` this gives `dual_duhamel`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- A bounded Borel function is the limit a.e. of continuous functions with the same bound. -/
theorem dd_lusin {Y : Type*} [TopologicalSpace Y] [T4Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : Measure Y) [IsFiniteMeasure m] [m.WeaklyRegular] {H : Y → ℝ} (hH : Measurable H) {C : ℝ}
    (hC : ∀ y, |H y| ≤ C) :
    ∃ g : ℕ → Y → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n y, |g n y| ≤ C) ∧
      ∀ᵐ y ∂m, Tendsto (fun n => g n y) atTop (𝓝 (H y)) := by
  by_cases hY : Nonempty Y
  swap
  · have := not_nonempty_iff.1 hY
    exact ⟨fun _ _ => 0, fun _ => continuous_const, fun _ y => isEmptyElim y, ae_of_all _ fun y => isEmptyElim y⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC hY.some)
  have hL : MemLp H 1 m := MemLp.of_bound hH.aestronglyMeasurable C (ae_of_all _ hC)
  have hex : ∀ n : ℕ, ∃ g : Y → ℝ, Continuous g ∧ eLpNorm (H - g) 1 m ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    obtain ⟨g, hg, -⟩ := hL.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
      (ε := ((n : ℝ≥0∞) + 1)⁻¹) (by simp)
    exact ⟨g, g.continuous, hg⟩
  choose g hgc hg using hex
  have ht : Tendsto (fun n => eLpNorm (g n - H) 1 m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (?_ : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0)) (fun _ => zero_le) fun n => ?_
    · have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    · rw [eLpNorm_sub_comm]; exact hg n
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht).exists_seq_tendsto_ae
  refine ⟨fun n y => max (-C) (min C (g (ns n) y)), fun n => by fun_prop, fun n y => ?_, ?_⟩
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hns] with y hy
    have h1 := abs_le.1 (hC y)
    have : max (-C) (min C (H y)) = H y := by rw [min_eq_right h1.2, max_eq_right h1.1]
    rw [← this]
    exact tendsto_const_nhds.max (tendsto_const_nhds.min hy)

/-- The angle of `e^{2πi x}`, divided by `2π`, differs from `x` by an integer. -/
theorem dd_arg_int (x : ℝ) : ∃ n : ℤ,
    (Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)).arg / (2 * Real.pi) = x + n := by
  have hpi := Real.pi_pos
  rw [Complex.arg_exp_mul_I]
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) (2 * Real.pi * x), ?_⟩
  rw [toIocMod, zsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The torus variable of a phase point. -/
noncomputable def dd_emb (z : Phase) : (Fin 3 → ℂ) × Pos :=
  (fun i => Complex.exp ((2 * Real.pi * z.1 i : ℝ) * Complex.I), z.2)

/-- A Borel right inverse of `dd_emb`, up to periods. -/
noncomputable def dd_sec (w : (Fin 3 → ℂ) × Pos) : Phase :=
  (WithLp.toLp 2 fun i => (w.1 i).arg / (2 * Real.pi), w.2)

/-- `dd_emb` is continuous. -/
theorem dd_emb_cont : Continuous dd_emb := by
  unfold dd_emb
  fun_prop

/-- `dd_sec` is Borel. -/
theorem dd_sec_meas : Measurable dd_sec := by
  unfold dd_sec
  refine Measurable.prodMk ?_ measurable_snd
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  exact (Complex.measurable_arg.comp ((measurable_pi_apply i).comp measurable_fst)).div_const _

/-- `dd_sec` inverts `dd_emb` up to a lattice translation. -/
theorem dd_sec_emb (z : Phase) : ∃ y ∈ Geometry.lattice, dd_sec (dd_emb z) = (z.1 + y, z.2) := by
  choose n hn using fun i : Fin 3 => dd_arg_int (z.1 i)
  refine ⟨WithLp.toLp 2 fun i => (n i : ℝ), fun i => ⟨n i, rfl⟩, ?_⟩
  refine Prod.ext ?_ rfl
  ext i
  exact hn i

/-- `dd_emb` is invariant under lattice translations. -/
theorem dd_emb_per (z : Phase) {y : Pos} (hy : y ∈ Geometry.lattice) : dd_emb (z.1 + y, z.2) = dd_emb z := by
  refine Prod.ext ?_ rfl
  funext i
  obtain ⟨n, hn⟩ := hy i
  show Complex.exp ((2 * Real.pi * (z.1 i + y i) : ℝ) * Complex.I) = Complex.exp ((2 * Real.pi * z.1 i : ℝ) * Complex.I)
  rw [hn, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- A bounded periodic Borel function is a limit of continuous periodic functions with the same
bound, almost everywhere for a given finite measure. -/
theorem dd_borel_approx_fin (Ge : Geometry) (m : Measure Phase) [IsFiniteMeasure m] {G : Phase → ℝ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ z, |G z| ≤ C) (hper : IsPeriodicPhase Ge G) :
    ∃ g : ℕ → Phase → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n z, |g n z| ≤ C) ∧ (∀ n, IsPeriodicPhase Ge (g n)) ∧
      ∀ᵐ z ∂m, Tendsto (fun n => g n z) atTop (𝓝 (G z)) := by
  cases Ge with
  | whole =>
    obtain ⟨g, h1, h2, h3⟩ := dd_lusin m hG hC
    refine ⟨g, h1, h2, fun n z y hy => ?_, h3⟩
    have : y = 0 := hy
    simp [this]
  | torus =>
    obtain ⟨g, h1, h2, h3⟩ := dd_lusin (m.map dd_emb) (hG.comp dd_sec_meas) (fun y => hC _)
    refine ⟨fun n z => g n (dd_emb z), fun n => (h1 n).comp dd_emb_cont, fun n z => h2 n _,
      fun n z y hy => ?_, ?_⟩
    · show g n (dd_emb (z.1 + y, z.2)) = g n (dd_emb z)
      rw [dd_emb_per z hy]
    · filter_upwards [ae_of_ae_map dd_emb_cont.measurable.aemeasurable h3] with z hz
      obtain ⟨y, hy, he⟩ := dd_sec_emb z
      have : (G ∘ dd_sec) (dd_emb z) = G z := by
        rw [Function.comp_apply, he]; exact hper z y hy
      rwa [this] at hz

/-- **Dual Duhamel formula with integrability, Borel test functions.** -/
theorem dual_duhamel_ok (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) (hT : (T : ℝ) ≤ 1) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) T) {G : Phase → ℝ} (hG : Measurable G) {C : ℝ}
    (hGb : ∀ z, |G z| ≤ C) (hper : IsPeriodicPhase I.geom G) :
    dd_DualOK I fIn f E G t := by
  have : IsProbabilityMeasure (f t) := hf.prob t ⟨ht.1.le, ht.2⟩
  obtain ⟨g, h1, h2, h3, h4⟩ := dd_borel_approx_fin I.geom (f t + (volume : Measure Phase).toFinite) hG hGb hper
  rw [ae_add_measure_iff] at h4
  have hv : ∀ᵐ z ∂(volume : Measure Phase), Tendsto (fun n => g n z) atTop (𝓝 (G z)) := by
    have := h4.2
    rwa [ae_toFinite] at this
  exact dd_dual_limit_ae I hf hT ht (fun n => (h1 n).measurable) h2 hG hGb hv h4.1
    (fun n => dd_dual_cont I hf hT ht (h1 n) (h2 n) (h3 n))

/-- **Dual Duhamel formula** (blueprint M1). Statement fixed by `harness/blueprint/lean/Limit.lean`. -/
theorem dual_duhamel (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ}
    {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos} (hf : IsLinSol I (T.toNNReal) fIn f E)
    {G : Phase → ℝ} (hG : Measurable G) {C0 : ℝ} (hC0 : ∀ z : Phase, |G z| ≤ C0)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, G (z.1 + y, z.2) = G z) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
    ∫ z, G z ∂(f t) = ∫ z, Pfree I.σ t G z ∂(initialMeasure fIn)
      + ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s) := by
  have hT1 : ((T.toNNReal : ℝ≥0) : ℝ) ≤ 1 := by rw [Real.coe_toNNReal _ hT.1.le]; exact hT.2
  have ht' : t ∈ Ioc (0 : ℝ) (T.toNNReal : ℝ≥0) := by rwa [Real.coe_toNNReal _ hT.1.le]
  exact (dual_duhamel_ok I hf hT1 ht' hG hC0 (fun z y hy => hper y hy z)).2

end VPFPChaos
