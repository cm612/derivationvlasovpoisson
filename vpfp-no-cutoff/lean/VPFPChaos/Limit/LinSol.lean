module

public import VPFPChaos.Setting.Limit
public import VPFPChaos.Setting.Sanity
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Linear solutions with a periodised field (blueprint `Limit.lean`, group M0)

`IsLinSol` is the weak form of the linear equation with a bounded Borel field `E`, without the
Coulomb identification. `IsProbSolution.toLin` shows that a probability solution is a linear
solution for the periodised field `E_t(wrap x)`.

The periodicity of `fieldOf` (`fieldOf_periodic`, blueprint statement) is proved in
`VPFPChaos.Limit.Field`.

Main declarations: `IsLinSol`, `IsProbSolution.toLin`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The weak-form fields of `IsProbSolution`, without `fieldIdentified`: a narrowly continuous
probability solution of the *linear* equation with the bounded Borel field `E`. -/
structure IsLinSol (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (f : ℝ → Measure Phase)
    (E : ℝ → Pos → Pos) : Prop where
  prob : ∀ t ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (f t)
  carried : ∀ t ∈ Icc (0 : ℝ) T, f t I.geom.domainᶜ = 0
  initial : f 0 = initialMeasure fIn
  narrow : ∀ φ : Phase → ℝ, IsPhaseBCF I.geom φ →
    ContinuousOn (fun t => ∫ z, φ z ∂(f t)) (Icc (0 : ℝ) T)
  bdd : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ M
  periodic : ∀ t, ∀ y ∈ I.geom.periods, ∀ x : Pos, E t (x + y) = E t x
  borel : Measurable (fun p : ℝ × Pos => E p.1 p.2)
  weak : ∀ φ : Phase → ℝ, IsPhaseTest I.geom φ → ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable (fun s => ∫ z, pdeOp I (E s) φ z ∂(f s)) volume 0 t ∧
      ∫ z, φ z ∂(f t) = ∫ z, φ z ∂(initialMeasure fIn)
        + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) φ z ∂(f s)

/-- The wrapping is invariant under translation by a period. -/
theorem wrap_add_period (G : Geometry) {y : Pos} (hy : y ∈ G.periods) (x : Pos) :
    G.wrap (x + y) = G.wrap x := by
  cases G with
  | whole =>
    have hy0 : y = 0 := hy
    subst hy0
    simp [Geometry.wrap]
  | torus =>
    ext i
    obtain ⟨n, hn⟩ := hy i
    simp only [Geometry.wrap, PiLp.toLp_apply, PiLp.add_apply, hn]
    exact Int.fract_add_intCast (x i) n

/-- On the cell the wrapping is the identity. -/
theorem wrap_eq_of_mem_cell_geom (G : Geometry) {x : Pos} (hx : x ∈ G.cell) :
    G.wrap x = x := by
  cases G with
  | whole => rfl
  | torus => exact wrap_eq_self_of_mem_cell_torus hx

/-- The position wrapping is measurable. -/
theorem measurable_wrap_geom (G : Geometry) : Measurable G.wrap := by
  cases G with
  | whole => exact measurable_id
  | torus =>
    have h1 : Measurable (fun x : Pos => fun i : Fin 3 => Int.fract (x i)) :=
      Measurable.of_eval fun i => Measurable.fract (EuclideanSpace.proj i).continuous.measurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp h1

/-- A probability solution is a linear solution for the periodised field `E_t(wrap x)`: the weak
form only integrates `E_s(x)` against `f_s`, which is carried by `Ω` where `wrap x = x`. -/
theorem IsProbSolution.toLin {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (h : IsProbSolution I T fIn f E) :
    IsLinSol I T fIn f (fun t x => E t (I.geom.wrap x)) := by
  refine
    { prob := fun t ht => h.isProbabilityMeasure t ht
      carried := fun t ht => h.carried t ht
      initial := h.initial
      narrow := h.narrowContinuous
      bdd := ?_
      periodic := ?_
      borel := ?_
      weak := ?_ }
  · obtain ⟨M, hM⟩ := h.fieldBounded
    exact ⟨M, fun t ht x => hM t ht _⟩
  · intro t y hy x
    rw [wrap_add_period I.geom hy x]
  · exact h.fieldBorel.comp (measurable_fst.prodMk ((measurable_wrap_geom I.geom).comp measurable_snd))
  · intro φ hφ t ht
    have hkey : ∀ s ∈ Icc (0 : ℝ) T, ∫ z, pdeOp I (fun x => E s (I.geom.wrap x)) φ z ∂(f s) =
        ∫ z, pdeOp I (E s) φ z ∂(f s) := by
      intro s hs
      refine integral_congr_ae ?_
      have hdom : ∀ᵐ z ∂(f s), z ∈ I.geom.domain := by
        rw [ae_iff]
        exact h.carried s hs
      filter_upwards [hdom] with z hz
      have hw : I.geom.wrap z.1 = z.1 := wrap_eq_of_mem_cell_geom I.geom hz.1
      dsimp only [pdeOp]
      rw [hw]
    obtain ⟨hint, heq⟩ := h.weakForm φ hφ t ht
    have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, T.2⟩
    have hEq' : EqOn (fun s => ∫ z, pdeOp I (fun x => E s (I.geom.wrap x)) φ z ∂(f s))
        (fun s => ∫ z, pdeOp I (E s) φ z ∂(f s)) (uIcc (0 : ℝ) t) :=
      fun s hs => hkey s (uIcc_subset_Icc hT0 ht hs)
    refine ⟨?_, ?_⟩
    · exact hint.congr (hEq'.symm.mono uIoc_subset_uIcc)
    · rw [intervalIntegral.integral_congr hEq']
      exact heq


/-! ### Measurability of the kernel: closed periodic sets -/

section NarrowKernel

open Metric

/-- A set `P ⊆ Phase` is periodic: invariant under lattice translations of the positions. -/
def IsPerSet (G : Geometry) (P : Set Phase) : Prop :=
  ∀ y ∈ G.periods, ∀ z : Phase, (z.1 + y, z.2) ∈ P ↔ z ∈ P

/-- Translation of the positions by `y` is an isometry of the phase space. -/
theorem phase_translate_isometry (y : Pos) : Isometry (fun z : Phase => (z.1 + y, z.2)) :=
  Isometry.of_dist_eq fun a b => by simp [Prod.dist_eq, dist_add_right]

/-- The distance to a translation-invariant set is translation invariant. -/
theorem infDist_translate {P : Set Phase} {y : Pos}
    (hper : ∀ z : Phase, (z.1 + y, z.2) ∈ P ↔ z ∈ P) (z : Phase) :
    infDist (z.1 + y, z.2) P = infDist z P := by
  have himg : (fun z : Phase => (z.1 + y, z.2)) '' P = P := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hper p).2 hp
    · intro hw
      refine ⟨(w.1 - y, w.2), (hper (w.1 - y, w.2)).1 ?_, ?_⟩
      · simpa using hw
      · simp
  have h := infDist_image (x := z) (t := P) (phase_translate_isometry y)
  rw [himg] at h
  exact h

/-- The approximants `max 0 (1 - m · dist(z, P))` of the indicator of a closed set. -/
noncomputable def apx (P : Set Phase) (m : ℕ) (z : Phase) : ℝ :=
  max 0 (1 - (m : ℝ) * infDist z P)

theorem apx_continuous (P : Set Phase) (m : ℕ) : Continuous (apx P m) :=
  continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_infDist_pt P)))

theorem apx_abs_le (P : Set Phase) (m : ℕ) (z : Phase) : |apx P m z| ≤ 1 := by
  unfold apx
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le zero_le_one ?_
  have h1 : (0 : ℝ) ≤ (m : ℝ) * infDist z P := mul_nonneg (Nat.cast_nonneg m) infDist_nonneg
  linarith

theorem apx_periodic (G : Geometry) {P : Set Phase} (hP : IsPerSet G P) (m : ℕ) :
    ∀ z : Phase, ∀ y ∈ G.periods, apx P m (z.1 + y, z.2) = apx P m z := by
  intro z y hy
  unfold apx
  rw [infDist_translate (hP y hy) z]

theorem apx_tendsto {P : Set Phase} (hP : IsClosed P) (hne : P.Nonempty) (z : Phase) :
    Tendsto (fun m : ℕ => apx P m z) atTop (𝓝 (P.indicator 1 z)) := by
  by_cases hz : z ∈ P
  · have h0 : infDist z P = 0 := infDist_zero_of_mem hz
    have hconst : ∀ m : ℕ, apx P m z = 1 := fun m => by simp [apx, h0]
    simp only [hconst, Set.indicator_of_mem hz, Pi.one_apply]
    exact tendsto_const_nhds
  · have hd : 0 < infDist z P := (hP.notMem_iff_infDist_pos hne).1 hz
    obtain ⟨m0, hm0⟩ := exists_nat_ge (1 / infDist z P)
    have hev : ∀ᶠ m : ℕ in atTop, apx P m z = 0 := by
      filter_upwards [eventually_ge_atTop m0] with m hm
      unfold apx
      apply max_eq_left
      have h1 : 1 / infDist z P ≤ (m : ℝ) := hm0.trans (by exact_mod_cast hm)
      rw [div_le_iff₀ hd] at h1
      linarith
    rw [Set.indicator_of_notMem hz]
    exact tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)

/-- Integrals of the approximants against a probability measure converge to the mass of `P`. -/
theorem apx_integral_tendsto {P : Set Phase} (hP : IsClosed P) (hne : P.Nonempty)
    (μ : Measure Phase) [IsProbabilityMeasure μ] :
    Tendsto (fun m : ℕ => ∫ z, apx P m z ∂μ) atTop (𝓝 (μ.real P)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun m => (apx_continuous P m).aestronglyMeasurable)
    (integrable_const 1)
    (fun m => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact apx_abs_le P m z)
    (ae_of_all _ fun z => apx_tendsto hP hne z)
  rw [integral_indicator_one hP.measurableSet] at h
  exact h

end NarrowKernel

/-! ### Closed periodic sets generate the σ-algebra on which `wrap` is measurable -/

section NarrowKernel2

/-- Closed lattice-periodic sets. -/
def perClosed (G : Geometry) : Set (Set Phase) :=
  {P | IsClosed P ∧ IsPerSet G P}

theorem perClosed_isPiSystem (G : Geometry) : IsPiSystem (perClosed G) :=
  fun P hP Q hQ _ => ⟨hP.1.inter hQ.1, fun y hy z => by
    simp only [Set.mem_inter_iff]
    rw [hP.2 y hy z, hQ.2 y hy z]⟩

theorem isPerSet_whole (S : Set Phase) : IsPerSet Geometry.whole S := by
  intro y hy z
  have hy0 : y = 0 := hy
  subst hy0
  simp

theorem isPerSet_fract (i : Fin 3) (c : ℝ) :
    IsPerSet Geometry.torus {z : Phase | Int.fract (z.1 i) ≤ c} := by
  intro y hy z
  have hy' : ∀ j, ∃ n : ℤ, y j = n := hy
  obtain ⟨n, hn⟩ := hy' i
  show Int.fract ((z.1 + y) i) ≤ c ↔ Int.fract (z.1 i) ≤ c
  rw [PiLp.add_apply, hn, Int.fract_add_intCast]

theorem isClosed_fract_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsClosed {x : ℝ | Int.fract x ≤ c} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hx2 : ¬ (Int.fract x ≤ c) := hx
  have hx' : c < x - (⌊x⌋ : ℝ) := by
    have h := not_le.1 hx2
    unfold Int.fract at h
    exact h
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  refine ⟨Set.Ioo ((⌊x⌋ : ℝ) + c) ((⌊x⌋ : ℝ) + 1), fun y hy => ?_, isOpen_Ioo, ⟨by linarith, hlt⟩⟩
  have hfl : ⌊y⌋ = ⌊x⌋ := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith [hy.1, hy.2]
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
  unfold Int.fract
  rw [hfl]
  linarith [hy.1]

theorem measurableSet_wrap_coord (G : Geometry) (i : Fin 3) (c : ℝ) :
    MeasurableSet[MeasurableSpace.generateFrom (perClosed G)] {z : Phase | G.wrap z.1 i ≤ c} := by
  have hgen : ∀ S : Set Phase, IsClosed S → IsPerSet G S →
      MeasurableSet[MeasurableSpace.generateFrom (perClosed G)] S :=
    fun S h1 h2 => MeasurableSpace.measurableSet_generateFrom ⟨h1, h2⟩
  cases G with
  | whole =>
    have hcl : IsClosed {z : Phase | z.1 i ≤ c} :=
      isClosed_le ((EuclideanSpace.proj i).continuous.comp continuous_fst) continuous_const
    exact hgen _ hcl (isPerSet_whole _)
  | torus =>
    have hw : ∀ z : Phase, Geometry.wrap Geometry.torus z.1 i = Int.fract (z.1 i) :=
      fun z => rfl
    simp only [hw]
    rcases lt_or_ge c 0 with hc0 | hc0
    · have hempty : {z : Phase | Int.fract (z.1 i) ≤ c} = ∅ := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hc0 (Int.fract_nonneg _)
      rw [hempty]
      exact hgen _ isClosed_empty (fun y _ z => by simp)
    · rcases lt_or_ge c 1 with hc1 | hc1
      · have hcl : IsClosed {z : Phase | Int.fract (z.1 i) ≤ c} :=
          (isClosed_fract_le hc0 hc1).preimage
            ((EuclideanSpace.proj i).continuous.comp continuous_fst)
        exact hgen _ hcl (isPerSet_fract i c)
      · have huniv : {z : Phase | Int.fract (z.1 i) ≤ c} = Set.univ := by
          ext z
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          exact le_of_lt (lt_of_lt_of_le (Int.fract_lt_one _) hc1)
        rw [huniv]
        exact hgen _ isClosed_univ (fun y _ z => by simp)

theorem measurable_pos_of_coord {α : Type*} {mα : MeasurableSpace α} {g : α → Pos}
    (h : ∀ i : Fin 3, Measurable fun a => g a i) : Measurable g := by
  have h1 : Measurable (fun a => fun i : Fin 3 => g a i) := Measurable.of_eval h
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp h1

theorem measurable_wrap_fst_per (G : Geometry) :
    Measurable[MeasurableSpace.generateFrom (perClosed G)] (fun z : Phase => G.wrap z.1) :=
  measurable_pos_of_coord fun i =>
    measurable_of_Iic (mδ := MeasurableSpace.generateFrom (perClosed G)) fun c =>
      measurableSet_wrap_coord G i c

theorem measurable_wrapPhase (G : Geometry) :
    Measurable[MeasurableSpace.generateFrom (perClosed G)]
      (fun z : Phase => (G.wrap z.1, z.2)) := by
  refine Measurable.prodMk (measurable_wrap_fst_per G) ?_
  refine measurable_pos_of_coord fun i =>
    measurable_of_Iic (mδ := MeasurableSpace.generateFrom (perClosed G)) fun c => ?_
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨isClosed_le ((EuclideanSpace.proj i).continuous.comp continuous_snd) continuous_const,
      fun y _ z => by simp⟩

theorem apx_isBCF (G : Geometry) {P : Set Phase} (hP : IsPerSet G P) (m : ℕ) :
    IsPhaseBCF G (apx P m) :=
  ⟨apx_continuous P m, ⟨1, fun z => apx_abs_le P m z⟩, apx_periodic G hP m⟩

/-- Closed periodic sets: `s ↦ κ s P` is measurable for a phase-kernel `κ` that is narrowly
continuous. -/
theorem meas_closed_per (G : Geometry) (κ : ℝ → Measure Phase)
    (hprob : ∀ s, IsProbabilityMeasure (κ s))
    (hcont : ∀ φ : Phase → ℝ, IsPhaseBCF G φ → Continuous (fun s => ∫ z, φ z ∂(κ s)))
    {P : Set Phase} (hP : IsClosed P) (hper : IsPerSet G P) :
    Measurable (fun s => κ s P) := by
  by_cases hne : P.Nonempty
  · have hlim : ∀ s, Tendsto (fun m : ℕ => ENNReal.ofReal (∫ z, apx P m z ∂(κ s)))
        atTop (𝓝 (κ s P)) := by
      intro s
      haveI := hprob s
      have h := (ENNReal.continuous_ofReal.tendsto _).comp (apx_integral_tendsto hP hne (κ s))
      have hEq : ENNReal.ofReal ((κ s).real P) = κ s P := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hEq] at h
      exact h
    refine measurable_of_tendsto_metrizable (fun m => ?_) (tendsto_pi_nhds.2 hlim)
    exact (hcont _ (apx_isBCF G hper m)).measurable.ennreal_ofReal
  · have hP' : P = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    subst hP'
    simp only [measure_empty]
    exact measurable_const

/-- Measurability of `s ↦ κ s P` for every set measurable for the σ-algebra generated by the
closed periodic sets. -/
theorem meas_per_all (G : Geometry) (κ : ℝ → Measure Phase)
    (hprob : ∀ s, IsProbabilityMeasure (κ s))
    (hcont : ∀ φ : Phase → ℝ, IsPhaseBCF G φ → Continuous (fun s => ∫ z, φ z ∂(κ s)))
    {P : Set Phase} (hP : MeasurableSet[MeasurableSpace.generateFrom (perClosed G)] P) :
    Measurable (fun s => κ s P) := by
  have hle : MeasurableSpace.generateFrom (perClosed G) ≤ (inferInstance : MeasurableSpace Phase) :=
    MeasurableSpace.generateFrom_le fun _ hP' => hP'.1.measurableSet
  refine MeasurableSpace.induction_on_inter (m := MeasurableSpace.generateFrom (perClosed G))
    (C := fun t _ => Measurable fun s => κ s t) rfl (perClosed_isPiSystem G) ?_ ?_ ?_ ?_ P hP
  · simp only [measure_empty]
    exact measurable_const
  · intro t ht
    exact meas_closed_per G κ hprob hcont ht.1 ht.2
  · intro t htm ih
    have ih' : Measurable fun s => κ s t := ih
    show Measurable fun s => κ s tᶜ
    have hc : ∀ s, κ s tᶜ = 1 - κ s t := fun s => by
      haveI := hprob s
      exact prob_compl_eq_one_sub (hle _ htm)
    simp only [hc]
    exact measurable_const.sub ih'
  · intro g hdisj hgm ih
    have hu : ∀ s, κ s (⋃ i, g i) = ∑' i, κ s (g i) := fun s =>
      measure_iUnion hdisj (fun i => hle _ (hgm i))
    show Measurable fun s => κ s (⋃ i, g i)
    simp only [hu]
    exact Measurable.tsum ih

/-- Borel sets: `s ↦ κ s B` is measurable when `κ s` is carried by the domain for every `s`. -/
theorem meas_borel_of_per (G : Geometry) (κ : ℝ → Measure Phase)
    (hprob : ∀ s, IsProbabilityMeasure (κ s))
    (hcont : ∀ φ : Phase → ℝ, IsPhaseBCF G φ → Continuous (fun s => ∫ z, φ z ∂(κ s)))
    (hcarr : ∀ s, κ s G.domainᶜ = 0) {B : Set Phase} (hB : MeasurableSet B) :
    Measurable (fun s => κ s B) := by
  have hpre := measurable_wrapPhase G hB
  have heq : (fun s => κ s B) = fun s => κ s ((fun z : Phase => (G.wrap z.1, z.2)) ⁻¹' B) := by
    funext s
    have hD : ∀ᵐ z ∂(κ s), z ∈ G.domain := ae_iff.2 (hcarr s)
    have hset : ((fun z : Phase => (G.wrap z.1, z.2)) ⁻¹' B) =ᵐ[κ s] B := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [hD] with z hz
      have hc : G.wrap z.1 = z.1 := wrap_eq_of_mem_cell_geom G hz.1
      simp [hc]
    exact (measure_congr hset).symm
  rw [heq]
  exact meas_per_all G κ hprob hcont hpre

end NarrowKernel2

/-- The narrow-continuity kernel: `s ↦ ∫ H(s, z) f_s(dz)` is measurable on `[0, T]`. -/
theorem narrow_kernel (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) {H : ℝ × Phase → ℝ} (hH : Measurable H)
    {C0 : ℝ} (hC0 : ∀ p, |H p| ≤ C0) :
    AEStronglyMeasurable (fun s => ∫ z, H (s, z) ∂(f s)) (volume.restrict (Icc (0 : ℝ) T)) := by
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := NNReal.coe_nonneg T
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → Measure Phase,
      ∀ s, κ s = f (Set.projIcc (0 : ℝ) (T : ℝ) hT0 s) :=
    ⟨fun s => f (Set.projIcc (0 : ℝ) (T : ℝ) hT0 s), fun s => rfl⟩
  have hprob : ∀ s, IsProbabilityMeasure (κ s) := fun s => by
    rw [hκ]
    exact hf.prob _ (Set.projIcc (0 : ℝ) (T : ℝ) hT0 s).2
  have hcarr : ∀ s, κ s I.geom.domainᶜ = 0 := fun s => by
    rw [hκ]
    exact hf.carried _ (Set.projIcc (0 : ℝ) (T : ℝ) hT0 s).2
  have hcont : ∀ φ : Phase → ℝ, IsPhaseBCF I.geom φ →
      Continuous (fun s => ∫ z, φ z ∂(κ s)) := by
    intro φ hφ
    have h1 : Continuous ((fun t => ∫ z, φ z ∂(f t)) ∘
        (fun s => ((Set.projIcc (0 : ℝ) (T : ℝ) hT0 s : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ))) :=
      ContinuousOn.comp_continuous (hf.narrow φ hφ)
        (continuous_subtype_val.comp continuous_projIcc)
        (fun s => (Set.projIcc (0 : ℝ) (T : ℝ) hT0 s).2)
    have hfun : (fun s => ∫ z, φ z ∂(κ s)) = (fun t => ∫ z, φ z ∂(f t)) ∘
        (fun s => ((Set.projIcc (0 : ℝ) (T : ℝ) hT0 s : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ)) := by
      funext s
      rw [hκ]
      rfl
    rw [hfun]
    exact h1
  let K : ProbabilityTheory.Kernel ℝ Phase :=
    ⟨κ, Measure.measurable_of_measurable_coe κ
      (fun B hB => meas_borel_of_per I.geom κ hprob hcont hcarr hB)⟩
  haveI : ProbabilityTheory.IsMarkovKernel K := ⟨hprob⟩
  have hHs : StronglyMeasurable H := hH.stronglyMeasurable
  have hg : StronglyMeasurable (fun s => ∫ z, H (s, z) ∂(K s)) :=
    MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := K) hHs
  refine hg.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc
    (fun s hs => ?_))
  have hk : κ s = f s := by
    rw [hκ, Set.projIcc_of_mem _ hs]
  show (∫ z, H (s, z) ∂(κ s)) = ∫ z, H (s, z) ∂(f s)
  rw [hk]


end VPFPChaos
