module

public import RieszChaos.Main.TheoremProcess
public import RieszChaos.Infra.Gaussian
public import RieszChaos.Infra.Schatten
public import RieszChaos.Infra.TV
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Centred covariance and Gaussian laws for `theo:main`

This module defines the centred operator and Gaussian-law layer of
`Coulomb-subcritical-rev1.tex`, TeX 130–194.  `Sigma_t` is `U_t U_t^*` and is
restricted to `L²₀(f_0)` using the average-preservation fields of
`LinearisedData`.  `centredCovariance` is `I + (k/N)(Sigma_t - I)`.
`CountableCentredBasis` records an orthonormal basis of the actual closed
zero-average subspace, and `gaussianLaw` chooses the corresponding coordinate
law through the proved Kolmogorov-extension theorem.  `mainTVError` is the
absolute difference in `eq:TV` between the particle-marginal distance and the
Gaussian covariance-shift distance.

Open nodes: `sigma_sub_one_hilbertSchmidt` (the Hilbert–Schmidt assertion
of `theo:main`), and `strict_loss_of_independence` (non-triviality at positive
time). The countable centred basis and scaled-covariance positivity are proved. These are paper assertions,
not hidden hypotheses of the distance functional or the Gaussian-law
construction.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal

set_option linter.style.haveILetI false

namespace RieszChaos

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Restrict a bounded operator to the closed zero-average subspace, using a
proof that it preserves the average (TeX 132–138, 168–180). -/
noncomputable def centredRestriction {μ : Measure X} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA : ∀ x, integralCLM₂ μ (A x) = integralCLM₂ μ x) :
    centredL2 μ →L[ℝ] centredL2 μ :=
  A.restrict (p := centredL2 μ) (q := centredL2 μ) (fun x hx => by
    rw [mem_centredL2_iff] at hx ⊢
    rw [← integralCLM₂_apply, hA x, integralCLM₂_apply, hx])

/-- `Sigma_t = U_t U_t^*` preserves the average, by the two propagator
average-preservation fields (TeX 168–194). -/
lemma average_sigma {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    integralCLM₂ (vlasovMeasure f 0) (Sigma_t D.Ufam t x) = integralCLM₂ (vlasovMeasure f 0) x := by
  unfold Sigma_t U_t
  simp only [ContinuousLinearMap.comp_apply]
  exact (D.preserves_average t ht (((D.Ufam t 0)†) x)).trans
    (D.adjoint_preserves_average t ht x)

/-- `Sigma_t` restricted to the zero-average Hilbert space `L²₀(f_0)`
(TeX 140–146, 168–194). -/
noncomputable def centredSigmaOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact centredRestriction (Sigma_t D.Ufam t) (average_sigma D ht)

/-- The covariance `I + (k/N)(Sigma_t - I)` on the centred Hilbert space
(TeX 146–151).  The hypothesis `hk : k ≤ N` gives `0 ≤ k/N ≤ 1`. -/
noncomputable def centredCovariance {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (_hk : k ≤ N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact (1 : centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)) +
    ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht - 1)

/-- A countable orthonormal basis of the actual zero-average Hilbert space
`L²₀(μ)` (TeX 132–138).  The closure condition makes this a Hilbert basis,
not merely an orthonormal list. -/
structure CountableCentredBasis {X : Type u} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] where
  /-- Basis vectors in `L²₀(μ)` (TeX 132–138). -/
  b : ℕ → centredL2 μ
  /-- The basis is orthonormal (TeX 132–138). -/
  orthonormal : Orthonormal ℝ b
  /-- The span of the basis vectors is dense (TeX 132–138). -/
  dense : ⊤ ≤ Submodule.topologicalClosure (Submodule.span ℝ (Set.range b))

lemma countable_of_orthonormal_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {s : Set E} (hs : Orthonormal ℝ ((↑) : s → E)) : s.Countable := by
  classical
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense E
  have hclose : ∀ x : s, ∃ y ∈ D, dist (y : E) (x : E) < 1 / 2 := by
    intro x
    have hx : (x : E) ∈ closure D := by
      rw [hDdense.closure_eq]
      exact Set.mem_univ _
    rw [Metric.mem_closure_iff] at hx
    obtain ⟨y, hyD, hxy⟩ := hx (1 / 2) (by norm_num)
    exact ⟨y, hyD, by simpa [dist_comm] using hxy⟩
  choose f hfD hfdist using hclose
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hinner : ⟪(x : E), (y : E)⟫_ℝ = 0 := by
      simpa using hs.2 hne
    have hnx : ‖(x : E)‖ = 1 := by simpa using hs.1 x
    have hny : ‖(y : E)‖ = 1 := by simpa using hs.1 y
    have hsq : ‖(x : E) - (y : E)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hinner, hnx, hny]
      norm_num
    have hgt : (1 : ℝ) < dist (x : E) (y : E) := by
      rw [dist_eq_norm]
      have hnonneg : 0 ≤ ‖(x : E) - (y : E)‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖(x : E) - (y : E)‖ - 1)]
    have htri : dist (x : E) (y : E) ≤
        dist (x : E) (f x) + dist (f x) (y : E) := dist_triangle _ _ _
    have htri2 : dist (x : E) (y : E) ≤
        dist (x : E) (f x) + dist (f y) (y : E) := by
      calc dist (x : E) (y : E) ≤ dist (x : E) (f x) + dist (f x) (y : E) := htri
        _ = dist (x : E) (f x) + dist (f y) (y : E) := by rw [hxy]
    have hx1 : dist (f x) (x : E) < 1 / 2 := hfdist x
    have hy1 : dist (f y) (y : E) < 1 / 2 := hfdist y
    have hfx : dist (x : E) (f x) < 1 / 2 := by rwa [dist_comm]
    linarith
  let g : s → D := fun x => ⟨f x, hfD x⟩
  have hginj : Function.Injective g := fun x y h => hinj (congrArg Subtype.val h)
  haveI : Countable D := hDcount.to_subtype
  exact hginj.countable

lemma exists_countable_hilbertBasis_of_orthonormal_infinite
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (e : ℕ → E) (he : Orthonormal ℝ e) :
    ∃ b : ℕ → E, Orthonormal ℝ b ∧
      ⊤ ≤ Submodule.topologicalClosure (Submodule.span ℝ (Set.range b)) := by
  classical
  obtain ⟨w, b, hsub, hb⟩ := he.toSubtypeRange.exists_hilbertBasis_extension
  have hw_ortho : Orthonormal ℝ ((↑) : w → E) := by
    simpa [hb] using b.orthonormal
  have hw_count : w.Countable := countable_of_orthonormal_subtype hw_ortho
  have hrange_inf : (Set.range e).Infinite :=
    Set.infinite_range_of_injective he.linearIndependent.injective
  have hw_inf : w.Infinite := hrange_inf.mono hsub
  haveI : Countable w := hw_count.to_subtype
  haveI : Infinite w := Set.infinite_coe_iff.mpr hw_inf
  letI : Denumerable w := Classical.choice (nonempty_denumerable w)
  let eqv : w ≃ ℕ := Denumerable.eqv w
  refine ⟨b.reindex eqv, ?_, ?_⟩
  · simpa using (b.reindex eqv).orthonormal
  · rw [(b.reindex eqv).dense_span]

noncomputable def phaseLineCenter (k : ℕ) : Phase :=
  ((4 * (k : ℝ)) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)), (0 : Pos))

noncomputable def phaseLineBall (k : ℕ) : Set Phase :=
  Metric.ball (phaseLineCenter k) 1

lemma phaseLineCenter_dist (k l : ℕ) :
    dist (phaseLineCenter k) (phaseLineCenter l) = 4 * |(k : ℝ) - (l : ℝ)| := by
  rw [dist_eq_norm]
  have h : phaseLineCenter k - phaseLineCenter l =
      ((4 * (k : ℝ) - 4 * (l : ℝ)) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : Pos)) : Phase) := by
    simp [phaseLineCenter, sub_smul]
  rw [h, norm_smul]
  have hv : ‖((EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : Pos)) : Phase)‖ = 1 := by simp
  rw [hv, mul_one, Real.norm_eq_abs]
  have h4 : (4 * (k : ℝ) - 4 * (l : ℝ)) = 4 * ((k : ℝ) - (l : ℝ)) := by ring
  rw [h4, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]

lemma phaseLineBall_disjoint {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (phaseLineBall k) (phaseLineBall l) := by
  rw [Set.disjoint_left]
  intro z hzk hzl
  have hzk' : dist z (phaseLineCenter k) < 1 := by simpa [phaseLineBall, Metric.mem_ball] using hzk
  have hzl' : dist z (phaseLineCenter l) < 1 := by simpa [phaseLineBall, Metric.mem_ball] using hzl
  have htri : dist (phaseLineCenter k) (phaseLineCenter l) ≤
      dist (phaseLineCenter k) z + dist z (phaseLineCenter l) := dist_triangle _ _ _
  have hdist : 4 ≤ dist (phaseLineCenter k) (phaseLineCenter l) := by
    rw [phaseLineCenter_dist]
    have hklR : (k : ℝ) ≠ (l : ℝ) := by exact_mod_cast hkl
    have hklreal : (1 : ℝ) ≤ |(k : ℝ) - (l : ℝ)| := by
      rcases lt_or_gt_of_ne hklR with h | h
      · have hnat : k < l := by exact_mod_cast h
        have h' : (k : ℝ) + 1 ≤ (l : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hnat
        rw [abs_of_neg (by linarith)]
        linarith
      · have hnat : l < k := by exact_mod_cast h
        have h' : (l : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hnat
        rw [abs_of_pos (by linarith)]
        linarith
    nlinarith
  have hzk'' : dist (phaseLineCenter k) z < 1 := by rwa [dist_comm]
  linarith

lemma integralCLM₂_indicatorConstLp {μ : Measure Phase} [IsFiniteMeasure μ]
    {s : Set Phase} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : ℝ) :
    integralCLM₂ μ (indicatorConstLp 2 hs hμs c) = c * μ.real s := by
  rw [integralCLM₂_apply]
  rw [integral_congr_ae (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hμs) (c := c))]
  rw [integral_indicator_const c hs, smul_eq_mul, mul_comm]

lemma BaseProfile.vlasovMeasure_ball_pos {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f)
    (z : Phase) (r : ℝ) (hr : 0 < r) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
      infer_instance
    0 < vlasovMeasure f 0 (Metric.ball z r) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
    infer_instance
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hpos : ∀ z : Phase, 0 < f 0 z := fun z => hbase.positive 0 h0mem z
  have hcont : Continuous (f 0) := (hbase.schwartz.contDiff 0 h0mem).continuous
  have hmeas : Measurable (f 0) := hcont.measurable
  have hmeasENN : Measurable (fun z : Phase => ENNReal.ofReal (f 0 z)) :=
    ENNReal.measurable_ofReal.comp hmeas
  have hsupp : Function.support (fun z : Phase => ENNReal.ofReal (f 0 z)) = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hpos z))
  rw [vlasovMeasure, withDensity_apply _ (Metric.isOpen_ball.measurableSet)]
  rw [MeasureTheory.setLIntegral_pos_iff hmeasENN]
  rw [hsupp, Set.univ_inter]
  exact Metric.measure_ball_pos volume z hr

theorem exists_orthonormal_seq_centredL2 {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
      infer_instance
    ∃ e : ℕ → centredL2 (vlasovMeasure f 0), Orthonormal ℝ e := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
    infer_instance
  let μ := vlasovMeasure f 0
  let B : ℕ → Set Phase := fun n => phaseLineBall (2 * n)
  let C : ℕ → Set Phase := fun n => phaseLineBall (2 * n + 1)
  have hBmeas : ∀ n, MeasurableSet (B n) := fun _ => Metric.isOpen_ball.measurableSet
  have hCmeas : ∀ n, MeasurableSet (C n) := fun _ => Metric.isOpen_ball.measurableSet
  have hBfin : ∀ n, μ (B n) ≠ ∞ := fun n => measure_ne_top μ (B n)
  have hCfin : ∀ n, μ (C n) ≠ ∞ := fun n => measure_ne_top μ (C n)
  have hBpos : ∀ n, 0 < μ (B n) := fun n => BaseProfile.vlasovMeasure_ball_pos hbase _ _ (by norm_num)
  have hCpos : ∀ n, 0 < μ (C n) := fun n => BaseProfile.vlasovMeasure_ball_pos hbase _ _ (by norm_num)
  have hBrealpos : ∀ n, 0 < μ.real (B n) := by
    intro n
    rw [Measure.real]
    exact ENNReal.toReal_pos (ne_of_gt (hBpos n)) (hBfin n)
  have hCrealpos : ∀ n, 0 < μ.real (C n) := by
    intro n
    rw [Measure.real]
    exact ENNReal.toReal_pos (ne_of_gt (hCpos n)) (hCfin n)
  let a : ℕ → ℝ := fun n => μ.real (B n) / μ.real (C n)
  let bLp : ℕ → Lp ℝ 2 μ := fun n => indicatorConstLp 2 (hBmeas n) (hBfin n) (1 : ℝ)
  let cLp : ℕ → Lp ℝ 2 μ := fun n => indicatorConstLp 2 (hCmeas n) (hCfin n) (1 : ℝ)
  let gLp : ℕ → Lp ℝ 2 μ := fun n => bLp n - a n • cLp n
  have hmem : ∀ n, gLp n ∈ centredL2 μ := by
    intro n
    rw [mem_centredL2_iff]
    rw [← integralCLM₂_apply μ (gLp n)]
    simp only [gLp, map_sub, map_smul, integralCLM₂_indicatorConstLp, smul_eq_mul, bLp, cLp]
    simp only [a]
    field_simp [ne_of_gt (hCrealpos n)]
    ring
  let g : ℕ → centredL2 μ := fun n => ⟨gLp n, hmem n⟩
  have hBdisjC : ∀ n, Disjoint (B n) (C n) := by
    intro n
    exact phaseLineBall_disjoint (by omega : 2 * n ≠ 2 * n + 1)
  have hsuppU : ∀ n, ∀ᵐ z ∂μ, z ∉ B n ∪ C n → (gLp n : Phase → ℝ) z = 0 := by
    intro n
    have hb := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hBmeas n) (hμs := hBfin n) (c := (1:ℝ))
    have hc := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hCmeas n) (hμs := hCfin n) (c := (1:ℝ))
    filter_upwards [Lp.coeFn_sub (bLp n) (a n • cLp n), Lp.coeFn_smul (a n) (cLp n), hb, hc] with z hsub hsmul hbz hcz hzU
    simp only [gLp, Pi.sub_apply, hsub, Pi.smul_apply, hsmul, smul_eq_mul, bLp, cLp, hbz, hcz]
    rw [Set.mem_union, not_or] at hzU
    rw [Set.indicator_of_notMem hzU.1, Set.indicator_of_notMem hzU.2]
    simp
  have honeB : ∀ n, ∀ᵐ z ∂μ, z ∈ B n → (gLp n : Phase → ℝ) z = 1 := by
    intro n
    have hb := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hBmeas n) (hμs := hBfin n) (c := (1:ℝ))
    have hc := indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hCmeas n) (hμs := hCfin n) (c := (1:ℝ))
    filter_upwards [Lp.coeFn_sub (bLp n) (a n • cLp n), Lp.coeFn_smul (a n) (cLp n), hb, hc] with z hsub hsmul hbz hcz hzB
    simp only [gLp, Pi.sub_apply, hsub, Pi.smul_apply, hsmul, smul_eq_mul, bLp, cLp, hbz, hcz]
    rw [Set.indicator_of_mem hzB]
    have hzC : z ∉ C n := fun hzC => Set.disjoint_left.mp (hBdisjC n) hzB hzC
    rw [Set.indicator_of_notMem hzC]
    simp
  have hgne : ∀ n, g n ≠ 0 := by
    intro n hzero
    have hglp : gLp n = 0 := congrArg Subtype.val hzero
    have hae0 : (gLp n : Phase → ℝ) =ᵐ[μ] 0 := by
      have h := Lp.ext_iff.mp hglp
      exact h.trans (Lp.coeFn_zero ℝ 2 μ)
    have hae1 := honeB n
    have hcontra : ∀ᵐ z ∂μ, z ∈ B n → (1 : ℝ) = 0 := by
      filter_upwards [hae0, hae1] with z hz0 hz1 hzB
      rw [← hz1 hzB]
      simpa using hz0
    have hnot : ∀ᵐ z ∂μ, z ∉ B n := by
      filter_upwards [hcontra] with z hz
      intro hzB
      exact one_ne_zero (hz hzB)
    have hzeroB : μ (B n) = 0 := by
      have := ae_iff.mp hnot
      simpa using this
    exact (ne_of_gt (hBpos n)) hzeroB
  have horthU : ∀ n m, n ≠ m → Disjoint (B n ∪ C n) (B m ∪ C m) := by
    intro n m hnm
    rw [Set.disjoint_left]
    intro z hzn hzm
    rw [Set.mem_union] at hzn hzm
    rcases hzn with h | h <;> rcases hzm with h' | h'
    · exact Set.disjoint_left.mp (phaseLineBall_disjoint (by omega : 2 * n ≠ 2 * m)) h h'
    · exact Set.disjoint_left.mp (phaseLineBall_disjoint (by omega : 2 * n ≠ 2 * m + 1)) h h'
    · exact Set.disjoint_left.mp (phaseLineBall_disjoint (by omega : 2 * n + 1 ≠ 2 * m)) h h'
    · exact Set.disjoint_left.mp (phaseLineBall_disjoint (by omega : 2 * n + 1 ≠ 2 * m + 1)) h h'
  have horth : ∀ {n m : ℕ}, n ≠ m → ⟪g n, g m⟫_ℝ = 0 := by
    intro n m hnm
    change ⟪gLp n, gLp m⟫_ℝ = 0
    rw [L2.inner_def]
    have hzero : (fun z : Phase => ⟪(gLp n : Phase → ℝ) z, (gLp m : Phase → ℝ) z⟫_ℝ) =ᵐ[μ] 0 := by
      filter_upwards [hsuppU n, hsuppU m] with z hzn hzm
      by_cases hz : z ∈ B n ∪ C n
      · have hz' : z ∉ B m ∪ C m := fun h => Set.disjoint_left.mp (horthU n m hnm) hz h
        rw [hzm hz']
        simp
      · rw [hzn hz]
        simp
    rw [integral_congr_ae hzero]
    simp
  refine ⟨fun n => (‖g n‖⁻¹ : ℝ) • g n, ?_⟩
  constructor
  · intro n
    have hnorm : ‖g n‖ ≠ 0 := norm_ne_zero_iff.mpr (hgne n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hgne n)))]
    field_simp [hnorm]
  · intro n m hnm
    change ⟪(‖g n‖⁻¹ : ℝ) • g n, (‖g m‖⁻¹ : ℝ) • g m⟫_ℝ = 0
    rw [inner_smul_left, inner_smul_right, horth hnm, mul_zero, mul_zero]



/-- Existence of a countable orthonormal basis of `L²₀(f_0)` under
`eq:base` (TeX 106–114, 132–138).  The positive continuous density gives a
separable infinite-dimensional centred Hilbert space. The proof constructs
an infinite orthonormal sequence from disjoint balls, extends it to a Hilbert
basis and reindexes it by `ℕ`; this is not an implicit basis hypothesis of
the Gaussian law. -/
theorem exists_countableCentredBasis {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
      infer_instance
    Nonempty (CountableCentredBasis (vlasovMeasure f 0)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
    infer_instance
  obtain ⟨e, he⟩ := exists_orthonormal_seq_centredL2 hbase
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  haveI : TopologicalSpace.SeparableSpace (centredL2 (vlasovMeasure f 0)) := by
    infer_instance
  obtain ⟨b, hb_ortho, hb_dense⟩ :=
    exists_countable_hilbertBasis_of_orthonormal_infinite (E := centredL2 (vlasovMeasure f 0)) e he
  exact ⟨⟨b, hb_ortho, hb_dense⟩⟩

/-- Positivity of `I + (k/N)(Sigma_t - I)` for `k ≤ N` (TeX 146–151 and
184–194).  Its quadratic form is the convex combination
`(1-k/N) ‖x‖² + (k/N) ‖U_t^*x‖²`; this also covers `N = 0`. -/
theorem isCovarianceOperator_scaledSigma {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    IsCovarianceOperator (centredCovariance D k hk t ht) := by
  letI := D.finiteMeasure
  let c : ℝ := (k : ℝ) / (N : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    by_cases hN : N = 0
    · simp [c, hN]
    · have hNpos : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      exact (div_le_one hNpos).2 (by exact_mod_cast hk)
  have hUS : IsSelfAdjoint (Sigma_t D.Ufam t) := by
    rw [isSelfAdjoint_iff_adjoint_eq]
    simp [Sigma_t, U_t]
  have hCS : IsSelfAdjoint (centredSigmaOperator D t ht) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hUS ⊢
    intro x y
    exact hUS (x : Lp ℝ 2 (vlasovMeasure f 0)) (y : Lp ℝ 2 (vlasovMeasure f 0))
  have hsigma (x : centredL2 (vlasovMeasure f 0)) :
      ⟪centredSigmaOperator D t ht x, x⟫_ℝ =
        ‖((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := by
    change ⟪(D.Ufam t 0) (((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))),
      (x : Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  constructor
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hCS ⊢
    intro x y
    have h := hCS x y
    change ⟪centredSigmaOperator D t ht x, y⟫_ℝ =
      ⟪x, centredSigmaOperator D t ht y⟫_ℝ at h
    change ⟪x + ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht x - x), y⟫_ℝ =
      ⟪x, y + ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht y - y)⟫_ℝ
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [h]
  · intro x
    have hcov : ⟪centredCovariance D k hk t ht x, x⟫_ℝ =
        (1 - c) * ‖x‖ ^ 2 +
          c * ‖((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := by
      change ⟪x + ((k : ℝ) / (N : ℝ)) • (centredSigmaOperator D t ht x - x), x⟫_ℝ = _
      rw [inner_add_left, inner_smul_left, inner_sub_left, hsigma,
        real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]
      change _ = (1 - (k : ℝ) / (N : ℝ)) * ‖x‖ ^ 2 +
        (k : ℝ) / (N : ℝ) * ‖((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2
      ring
    rw [hcov]
    have hx : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hUx : 0 ≤ ‖((D.Ufam t 0)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := sq_nonneg _
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc1) hx) (mul_nonneg hc0 hUx)

/-- `Sigma_t - I` is Hilbert–Schmidt on the centred space under the
assumptions of `theo:main` (TeX 140–146). -/
theorem sigma_sub_one_hilbertSchmidt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  sorry

/-- Strict loss of independence at every positive time in `(0,T]`
(TeX 152–154, 734–825): `Sigma_t ≠ I` under the assumptions of
`theo:main`. -/
theorem strict_loss_of_independence {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    centredSigmaOperator D t (mem_profileTimeInterval_of_mem_processTimeInterval ⟨ht.1.le, ht.2⟩) ≠ 1 := by
  sorry

/-- The Gaussian law `N_C` on the countable product of real lines, with mean
zero and covariance `C` in the coordinates of the chosen centred basis
(TeX 132–138).  The covariance proof `hC` is explicit so the law can be
chosen through `exists_gaussianCoordinateLaw`. -/
noncomputable def gaussianLaw {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (hC : IsCovarianceOperator C) :
    Measure (ℕ → ℝ) :=
  Classical.choose (exists_gaussianCoordinateLaw B.b B.orthonormal C hC)

/-- The chosen Gaussian coordinate law satisfies `GaussianCoordinateLaw`
(TeX 132–138). -/
theorem gaussianLaw_spec {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (hC : IsCovarianceOperator C) :
    GaussianCoordinateLaw B.b C (gaussianLaw B C hC) :=
  Classical.choose_spec (exists_gaussianCoordinateLaw B.b B.orthonormal C hC)

/-- The standard normal coordinate law `N_I` on `ℕ → ℝ` (TeX 132–138). -/
noncomputable def gaussianIdentityLaw {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ) :
    Measure (ℕ → ℝ) :=
  gaussianLaw B (ContinuousLinearMap.id ℝ (centredL2 μ)) isCovarianceOperator_id

/-- The Gaussian total-variation distance `‖N_C - N_I‖_TV` in the paper's
normalisation (TeX 146–151). -/
noncomputable def covarianceDistance {X : Type u} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (B : CountableCentredBasis μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (hC : IsCovarianceOperator C) : ℝ :=
  tvDistPaper (gaussianLaw B C hC) (gaussianIdentityLaw B)

/-- The absolute difference in `eq:TV` between the particle-marginal TV
distance and the Gaussian covariance-shift distance (TeX 146–151). -/
noncomputable def mainTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact |tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) -
    covarianceDistance B (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht)|

end RieszChaos
