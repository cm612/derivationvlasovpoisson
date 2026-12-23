module

public import CoulombCutoff.Long.S6Visits.SharpnessCluster
public import CoulombCutoff.Long.S2Law.DeductionAux

/-!
# Glue for `trajectory_cluster_events` (auxiliary to rev3 §6.2, L2144-2180; B.6.7)

Assembles `trajectory_cluster_events` from `SharpClusterLower`, `SharpClusterPair`,
`SharpDeterministic` and `SharpRemMean` (`SharpnessDefs.lean`). For a `k`-set `S` the event is the
cluster of `S` intersected with `{ℰ_N > x η}`; the lower bound is Markov's inequality conditionally
on the marks of `S` (the cluster depends only on them), the overlaps are those of the clusters.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology Finset

/-- The map `(Z, Z') ↦ S.piecewise Z Z'` is measurable (auxiliary to B.6.7). -/
theorem sharp_piecewise_measurable {N : ℕ} (S : Finset (Fin N)) :
    Measurable (fun p : (Fin N → Phase) × (Fin N → Phase) => S.piecewise p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i ∈ S
  · have : (fun p : (Fin N → Phase) × (Fin N → Phase) => S.piecewise p.1 p.2 i) =
        fun p => p.1 i := by
      funext p; simp [Finset.piecewise, hi]
    rw [this]
    exact (measurable_pi_apply i).comp measurable_fst
  · have : (fun p : (Fin N → Phase) × (Fin N → Phase) => S.piecewise p.1 p.2 i) =
        fun p => p.2 i := by
      funext p; simp [Finset.piecewise, hi]
    rw [this]
    exact (measurable_pi_apply i).comp measurable_snd

/-- The push-forward of the product of two copies of `initialLaw` under `(Z, Z') ↦ S.piecewise Z Z'`
is `initialLaw` (auxiliary to B.6.7). -/
theorem sharp_piecewise_map (fin : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fin)]
    {N : ℕ} (S : Finset (Fin N)) :
    ((initialLaw fin N).prod (initialLaw fin N)).map
        (fun p : (Fin N → Phase) × (Fin N → Phase) => S.piecewise p.1 p.2) =
      initialLaw fin N := by
  unfold initialLaw
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (sharp_piecewise_measurable S) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin N → Phase) × (Fin N → Phase) => S.piecewise p.1 p.2) ⁻¹'
      (Set.univ.pi s) =
      (Set.univ.pi (fun i => if i ∈ S then s i else Set.univ)) ×ˢ
        (Set.univ.pi (fun i => if i ∈ S then Set.univ else s i)) := by
    ext ⟨Z, Z'⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i ∈ S
      · simpa [Finset.piecewise, hi] using h i
      · simp [hi]
      · simp [hi]
      · simpa [Finset.piecewise, hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ S
      · simpa [Finset.piecewise, hi] using h1 i
      · simpa [Finset.piecewise, hi] using h2 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

/-- The cluster event depends only on the marks in `S`, when the root `p` lies in `S`
(auxiliary to B.6.7). -/
theorem sharp_cluster_piecewise {N : ℕ} (z₀ : Phase) (r δ ε η : ℝ) (e : Pos) (S : Finset (Fin N))
    (p q : Fin N) (hp : p ∈ S) (Z Z' : Config N) :
    S.piecewise Z Z' ∈ sharpCluster z₀ r δ ε η e S p q ↔ Z ∈ sharpCluster z₀ r δ ε η e S p q := by
  have key : ∀ i ∈ S, S.piecewise Z Z' i = Z i := fun i hi => by simp [Finset.piecewise, hi]
  unfold sharpCluster
  simp only [Set.mem_setOf_eq, key p hp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi hip => by simpa [key i hi] using h2 i hi hip⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi hip => by simpa [key i hi] using h2 i hi hip⟩

/-- A cluster event is measurable (auxiliary to B.6.7). -/
theorem sharp_cluster_measurable (z₀ : Phase) (r δ ε η : ℝ) (e : Pos) {N : ℕ}
    (S : Finset (Fin N)) (p q : Fin N) :
    MeasurableSet (sharpCluster z₀ r δ ε η e S p q) := by
  have hset : sharpCluster z₀ r δ ε η e S p q =
      {Z | Z p ∈ Metric.closedBall z₀ r} ∩ ⋂ i, ⋂ (_ : i ∈ S), ⋂ (_ : i ≠ p),
        ({Z | ‖(Z i).1 - (Z p).1 - (if i = q then (2 * ε) • e else 0)‖ ≤ δ * ε} ∩
          {Z | ‖(Z i).2 - (Z p).2‖ ≤ δ * η}) := by
    ext Z
    simp only [sharpCluster, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]

  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact (Metric.isClosed_closedBall.preimage (continuous_apply p)).measurableSet
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.inter ?_ ?_
    · exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
    · exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

/-- Measurability of `{Z | ∃ t ∈ [0,T], c < F (t, Z)}` for continuous `F` (auxiliary to B.6.7).
The supremum over the compact interval is continuous in `Z`. -/
theorem sharp_exists_time_measurable {N : ℕ} (F : ℝ × (Fin N → Phase) → ℝ) (hF : Continuous F)
    {T : ℝ} (hT : 0 < T) (c : ℝ) :
    MeasurableSet {Z : Fin N → Phase | ∃ t ∈ Set.Icc (0 : ℝ) T, c < F (t, Z)} := by
  have hcont : Continuous fun Z : Fin N → Phase =>
      sSup ((fun t : ℝ => F (t, Z)) '' Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.continuous_sSup (f := fun (Z : Fin N → Phase) (t : ℝ) => F (t, Z))
      (hF.comp (continuous_snd.prodMk continuous_fst))
  have hbdd : ∀ Z : Fin N → Phase, BddAbove ((fun t : ℝ => F (t, Z)) '' Set.Icc (0 : ℝ) T) :=
    fun Z => (isCompact_Icc.image (hF.comp (continuous_id.prodMk continuous_const))).bddAbove
  have hset : {Z : Fin N → Phase | ∃ t ∈ Set.Icc (0 : ℝ) T, c < F (t, Z)} =
      {Z | c < sSup ((fun t : ℝ => F (t, Z)) '' Set.Icc (0 : ℝ) T)} := by
    ext Z
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨t, ht, hlt⟩
      exact lt_of_lt_of_le hlt (le_csSup (hbdd Z) ⟨t, ht, rfl⟩)
    · intro hlt
      have hne : ((fun t : ℝ => F (t, Z)) '' Set.Icc (0 : ℝ) T).Nonempty :=
        ⟨F (0, Z), 0, ⟨le_refl _, hT.le⟩, rfl⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, hb⟩ := exists_lt_of_lt_csSup hne hlt
      exact ⟨t, ht, hb⟩
  rw [hset]
  exact (isOpen_lt continuous_const hcont).measurableSet

/-- Markov's inequality conditionally on the marks of `S` (auxiliary to B.6.7, L2163-2174):
the event `A` inside the cluster `cl`, where the remaining force error `g` is at least `a`,
has measure at most `M / a` times the cluster measure, if `∫ g(S.piecewise Z ·) ≤ M` for all `Z`. -/
theorem sharp_cluster_markov (fin : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fin)]
    {N : ℕ} (S : Finset (Fin N)) (cl A : Set (Config N)) (hcl : MeasurableSet cl)
    (hA : MeasurableSet A) (hAcl : A ⊆ cl)
    (hinv : ∀ Z Z' : Config N, S.piecewise Z Z' ∈ cl ↔ Z ∈ cl)
    (g : Config N → ENNReal) (hg : Measurable g) (M a : ENNReal)
    (hM : ∀ Z : Config N, ∫⁻ Z', g (S.piecewise Z Z') ∂(initialLaw fin N) ≤ M)
    (hdet : ∀ Z ∈ A, a ≤ g Z) :
    a * initialLaw fin N A ≤ M * initialLaw fin N cl := by
  have hP : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw
    infer_instance
  have h1 : a * initialLaw fin N A = ∫⁻ Z, A.indicator (fun _ => a) Z ∂(initialLaw fin N) :=
    (lintegral_indicator_const hA a).symm
  have h2 : ∫⁻ Z, A.indicator (fun _ => a) Z ∂(initialLaw fin N) ≤
      ∫⁻ Z, cl.indicator g Z ∂(initialLaw fin N) := by
    refine lintegral_mono fun Z => ?_
    by_cases hZ : Z ∈ A
    · rw [Set.indicator_of_mem hZ, Set.indicator_of_mem (hAcl hZ)]
      exact hdet Z hZ
    · rw [Set.indicator_of_notMem hZ]
      exact zero_le
  have hmeas : Measurable (fun p : (Fin N → Phase) × (Fin N → Phase) =>
      cl.indicator g (S.piecewise p.1 p.2)) :=
    (hg.indicator hcl).comp (sharp_piecewise_measurable S)
  have h3 := lintegral_map (hg.indicator hcl) (sharp_piecewise_measurable S)
    (μ := (initialLaw fin N).prod (initialLaw fin N))
  rw [sharp_piecewise_map fin S] at h3
  have h4 := lintegral_prod (μ := initialLaw fin N) (ν := initialLaw fin N)
    (fun p : (Fin N → Phase) × (Fin N → Phase) => cl.indicator g (S.piecewise p.1 p.2))
    hmeas.aemeasurable
  have hinner : ∀ Z : Config N, ∫⁻ Z', cl.indicator g (S.piecewise Z Z') ∂(initialLaw fin N) =
      cl.indicator (fun Z => ∫⁻ Z', g (S.piecewise Z Z') ∂(initialLaw fin N)) Z := by
    intro Z
    by_cases hZ : Z ∈ cl
    · rw [Set.indicator_of_mem hZ]
      congr 1
      funext Z'
      rw [Set.indicator_of_mem ((hinv Z Z').2 hZ)]
    · rw [Set.indicator_of_notMem hZ]
      have : ∀ Z', cl.indicator g (S.piecewise Z Z') = 0 := fun Z' =>
        Set.indicator_of_notMem (fun h => hZ ((hinv Z Z').1 h)) _
      simp [this]
  have h5 : ∫⁻ Z, cl.indicator (fun Z => ∫⁻ Z', g (S.piecewise Z Z') ∂(initialLaw fin N)) Z
      ∂(initialLaw fin N) ≤ ∫⁻ Z, cl.indicator (fun _ => M) Z ∂(initialLaw fin N) := by
    refine lintegral_mono fun Z => ?_
    by_cases hZ : Z ∈ cl
    · rw [Set.indicator_of_mem hZ, Set.indicator_of_mem hZ]
      exact hM Z
    · rw [Set.indicator_of_notMem hZ]
      exact zero_le
  rw [lintegral_indicator_const hcl M] at h5
  calc a * initialLaw fin N A
      = ∫⁻ Z, A.indicator (fun _ => a) Z ∂(initialLaw fin N) := h1
    _ ≤ ∫⁻ Z, cl.indicator g Z ∂(initialLaw fin N) := h2
    _ = ∫⁻ p, cl.indicator g (S.piecewise p.1 p.2) ∂((initialLaw fin N).prod (initialLaw fin N)) :=
        h3
    _ = ∫⁻ Z, ∫⁻ Z', cl.indicator g (S.piecewise Z Z') ∂(initialLaw fin N)
          ∂(initialLaw fin N) := h4
    _ = ∫⁻ Z, cl.indicator (fun Z => ∫⁻ Z', g (S.piecewise Z Z') ∂(initialLaw fin N)) Z
          ∂(initialLaw fin N) := by
        congr 1
        funext Z
        exact hinner Z
    _ ≤ M * initialLaw fin N cl := h5

/-- Scale relations (auxiliary to B.6.7): `ε = N^{-β}`, `η = (N ε)^{-1/2}`, and
`ε ≤ η²` for `β ≥ 1/2`. -/
theorem sharp_scale_rel {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    0 < cutoffScale β N ∧ 0 < etaScale β N ∧ cutoffScale β N ≤ etaScale β N ^ 2 := by
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hε0 : 0 < cutoffScale β N := Real.rpow_pos_of_pos hx0 _
  have hxε : 0 < (N : ℝ) * cutoffScale β N := mul_pos hx0 hε0
  have hη0 : 0 < etaScale β N := Real.rpow_pos_of_pos hxε _
  refine ⟨hε0, hη0, ?_⟩
  have hsq : etaScale β N ^ 2 = ((N : ℝ) * cutoffScale β N)⁻¹ := by
    unfold etaScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxε.le]
    norm_num
    rw [Real.rpow_neg_one]
    ring
  have key : cutoffScale β N * ((N : ℝ) * cutoffScale β N) ≤ 1 := by
    have e1 : (N : ℝ) ^ (1 + (-β + -β)) = (N : ℝ) * (N : ℝ) ^ (-β) * (N : ℝ) ^ (-β) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
      ring
    have e2 : cutoffScale β N * ((N : ℝ) * cutoffScale β N) = (N : ℝ) ^ (1 + (-β + -β)) := by
      rw [e1]
      unfold cutoffScale
      ring
    rw [e2]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  rw [hsq]
  calc cutoffScale β N
      = (cutoffScale β N * ((N : ℝ) * cutoffScale β N)) / ((N : ℝ) * cutoffScale β N) := by
        field_simp
    _ ≤ 1 / ((N : ℝ) * cutoffScale β N) := by gcongr
    _ = ((N : ℝ) * cutoffScale β N)⁻¹ := one_div _

/-- The relaxation parameter `η` tends to `0` (auxiliary to B.6.7). -/
theorem sharp_eta_tendsto {β : ℝ} (hβ : β < 1) :
    Tendsto (fun N : ℕ => etaScale β N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
  refine Tendsto.congr' ?_ h2
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hx0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have e : (N : ℝ) ^ (1 - β) = (N : ℝ) * cutoffScale β N := by
    unfold cutoffScale
    rw [Real.rpow_sub hx0, Real.rpow_one, Real.rpow_neg hx0.le, div_eq_mul_inv]
  simp only [Function.comp, etaScale, e]

/-- Real inequality for the Markov step (auxiliary to B.6.7): with `ε ≤ η²`, `√ε ≤ η`,
the conditional bound `C τ (η + √ε + K)`, `τ = ε/(η s)`, is at most half of `(m/(25 s)) η`. -/
theorem sharp_ratio (Cm η ε s K m : ℝ) (hCm : 0 ≤ Cm) (hη : 0 < η) (hs : 0 < s) (hK : 0 ≤ K)
    (hεη : ε ≤ η ^ 2) (hsq : Real.sqrt ε ≤ η) (hm : Cm * (2 * η + K) ≤ m / 50) :
    Cm * (ε / (η * s)) * (η + Real.sqrt ε + K) ≤ m / (25 * s) * η / 2 := by
  have h1 : ε / (η * s) ≤ η / s := by
    rw [div_le_div_iff₀ (mul_pos hη hs) hs]
    nlinarith [mul_le_mul_of_nonneg_right hεη hs.le]
  have h2 : η + Real.sqrt ε + K ≤ 2 * η + K := by linarith
  have hsn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have h3 : Cm * (ε / (η * s)) * (η + Real.sqrt ε + K) ≤ Cm * (η / s) * (2 * η + K) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm) h2 (by linarith)
    exact mul_nonneg hCm (div_nonneg hη.le hs.le)
  have h4 : Cm * (η / s) * (2 * η + K) = (η / s) * (Cm * (2 * η + K)) := by ring
  have h5 : (η / s) * (Cm * (2 * η + K)) ≤ (η / s) * (m / 50) :=
    mul_le_mul_of_nonneg_left hm (div_nonneg hη.le hs.le)
  have h6 : (η / s) * (m / 50) = m / (25 * s) * η / 2 := by
    field_simp
    ring
  linarith

/-- Splitting a set of measure `μ A` by the event `G`, the part `A \ G` has measure at most `h μ A`
with `h + h = 1`, so the part `A ∩ G` has measure at least `h μ A` (auxiliary to B.6.7). -/
theorem sharp_half_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A G : Set X) (_hA : MeasurableSet A) (hG : MeasurableSet G) (h : ENNReal) (hh : h + h = 1)
    (hdiff : μ (A \ G) ≤ h * μ A) : h * μ A ≤ μ (A ∩ G) := by
  have hsplit : μ (A ∩ G) + μ (A \ G) = μ A := measure_inter_add_diff A hG
  have hh1 : h ≤ 1 := by rw [← hh]; exact le_self_add
  have hfin : h * μ A ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hh1) (measure_ne_top μ A)
  refine ENNReal.le_of_add_le_add_right hfin ?_
  calc h * μ A + h * μ A = (h + h) * μ A := by ring
    _ = μ A := by rw [hh, one_mul]
    _ = μ (A ∩ G) + μ (A \ G) := hsplit.symm
    _ ≤ μ (A ∩ G) + h * μ A := add_le_add le_rfl hdiff

/-- **Glue** (rev3 §6.2, L2144-2180; B.6.7): `trajectory_cluster_events` from the four pieces
`SharpClusterLower`, `SharpClusterPair`, `SharpDeterministic`, `SharpRemMean`. The event of a
`k`-set `S` is its cluster (root `min S`, displaced `max S`) intersected with `{ℰ_N > x η}`. -/
theorem sharp_glue (hL : SharpClusterLower) (hP : SharpClusterPair) (hD : SharpDeterministic)
    (hM : SharpRemMean) :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ C₀ : ℝ,
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ k : ℕ, 2 ≤ k →
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∃ E : Finset (Fin N) → Set (Config N),
        (∀ S : Finset (Fin N), S.card = k → MeasurableSet (E S) ∧
          E S ⊆ {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
            ((k : ℝ) - 1) / (10 * Real.sqrt k) * etaScale β N <
              phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))}) ∧
        (∀ S : Finset (Fin N), S.card = k →
          ENNReal.ofReal (c₁ * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ (k - 1)) ≤
            initialLaw fin N (E S)) ∧
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          ∑ S' ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin N))).erase S,
            (initialLaw fin N (E S ∩ E S')).toReal ≤
          C₂ * ((N : ℝ) ^ (2 * k) * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ (2 * k - 2) +
            ∑ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) *
              (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ (2 * k - j - 1)) := by
  intro ω hω T hT β hβ C₀ W n fin hDat k hk
  have hβ1 : 1 / 2 ≤ β := hβ.1
  have hβ2 : β ≤ 14 / 25 := hβ.2
  obtain ⟨CK, hCK0, N₀d, hD'⟩ := hD ω hω T hT β hβ C₀ W n fin hDat k hk
  obtain ⟨Cm, hCm0, hMean⟩ := hM ω hω T hT β hβ C₀ W n fin hDat CK hCK0
  obtain ⟨Cp, hCp0, hPair⟩ := hP W n fin hDat k hk
  obtain ⟨z₀, r, c, h₀, hr, hc, hh₀, hLow⟩ :=
    hL W n fin hDat k hk (1 / 200) (by norm_num) (by norm_num)
  obtain ⟨e, he⟩ : ∃ e : Pos, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hMpos : 0 < 25 * Cm + 1 := by linarith
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = min (min h₀ 1) (min T (((k : ℝ) - 1) / (8 * (25 * Cm + 1)))) :=
    ⟨_, rfl⟩
  have hδ₁pos : 0 < δ₁ := by
    rw [hδ₁]
    exact lt_min (lt_min hh₀ one_pos) (lt_min hT (div_pos (by linarith) (by linarith)))
  have hδ₁le : δ₁ ≤ h₀ := by rw [hδ₁]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁1 : δ₁ ≤ 1 := by rw [hδ₁]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁T : δ₁ ≤ T := by rw [hδ₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁M : δ₁ ≤ ((k : ℝ) - 1) / (8 * (25 * Cm + 1)) := by
    rw [hδ₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hev1 : ∀ᶠ N : ℕ in atTop, etaScale β N < δ₁ :=
    (sharp_eta_tendsto (by linarith)).eventually (gt_mem_nhds hδ₁pos)
  have hev2 : ∀ᶠ N : ℕ in atTop, (25 * Cm + 1) * (k : ℝ) / (N : ℝ) < ((k : ℝ) - 1) / 4 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually
      (gt_mem_nhds (div_pos (by linarith) (by norm_num)))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (hev1.and (hev2.and (eventually_ge_atTop (max N₀d 2))))
  refine ⟨c / 2, 2 ^ k * Cp, half_pos hc, max N₁ (max N₀d 2), ?_⟩
  intro f hf hf0 φ hφ N hN Kε hK Φ hΦ
  obtain ⟨hηδ, hKN, hNbig⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  have hN0d : N₀d ≤ N := le_trans (le_max_left _ _) hNbig
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNbig
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hε0, hη0, hεη2⟩ := sharp_scale_rel hβ1 hN1
  haveI : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw
    haveI := sharp_isProb hDat
    infer_instance
  set ε := cutoffScale β N with hε
  set η := etaScale β N with hη
  set s := Real.sqrt (k : ℝ) with hs
  have hη1 : η ≤ 1 := by linarith [hηδ, hδ₁1]
  have hηh₀ : η ≤ h₀ := by linarith [hηδ, hδ₁le]
  have hηT : η ≤ T := by linarith [hηδ, hδ₁T]
  have hX : η < ((k : ℝ) - 1) / (8 * (25 * Cm + 1)) := lt_of_lt_of_le hηδ hδ₁M
  have hMη : 2 * (25 * Cm + 1) * η ≤ ((k : ℝ) - 1) / 4 := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < 8 * (25 * Cm + 1))).1 hX
    nlinarith
  have hKnn : 0 ≤ (k : ℝ) / N := div_nonneg (by positivity) (by positivity)
  have hMK : (25 * Cm + 1) * ((k : ℝ) / N) ≤ ((k : ℝ) - 1) / 4 := by
    rw [← mul_div_assoc]; exact hKN.le
  have hεη' : ε ≤ η := by nlinarith [mul_le_mul_of_nonneg_left hη1 hη0.le]
  have hεh₀ : ε ≤ h₀ := hεη'.trans hηh₀
  have hsq : Real.sqrt ε ≤ η := (Real.sqrt_le_sqrt hεη2).trans_eq (Real.sqrt_sq hη0.le)
  have hs1 : 1 ≤ s := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k by linarith)
    rwa [Real.sqrt_one] at this
  have hs0 : 0 < s := by linarith
  have hu0 : 0 ≤ ε ^ 3 * η ^ 3 := mul_nonneg (pow_nonneg hε0.le 3) (pow_nonneg hη0.le 3)
  set τ := ε / (η * s) with hτ
  have hτ0 : 0 ≤ τ := div_nonneg hε0.le (mul_nonneg hη0.le hs0.le)
  have hτη : τ ≤ η := by
    rw [hτ, div_le_iff₀ (mul_pos hη0 hs0)]
    nlinarith [mul_le_mul_of_nonneg_right hεη2 hs0.le, sq_nonneg η]
  have hτI : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ0, hτη.trans hηT⟩
  have hratio : Cm * τ * (η + Real.sqrt ε + (k : ℝ) / N) ≤ ((k : ℝ) - 1) / (25 * s) * η / 2 := by
    rw [hτ]
    apply sharp_ratio Cm η ε s ((k : ℝ) / N) ((k : ℝ) - 1) hCm0 hη0 hs0 hKnn hεη2 hsq
    nlinarith [hMη, hMK, hη0.le, hKnn]
  have ha0 : 0 < ((k : ℝ) - 1) / (25 * s) * η :=
    mul_pos (div_pos (by linarith) (by linarith)) hη0
  have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  -- the event `G` and the clusters
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hφc := IsVlasovCharacteristic.continuous hω' hf hφ
  have hΦc := continuous_particleFlow_of_isCutoffKernel hK hΦ
  obtain ⟨G, hG⟩ : ∃ G : Set (Config N), G = {Z₀ : Config N | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
      ((k : ℝ) - 1) / (10 * s) * η < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} := ⟨_, rfl⟩
  have hGm : MeasurableSet G := by
    rw [hG]
    have hGi : ∀ i : Fin N, MeasurableSet {Z₀ : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T,
        ((k : ℝ) - 1) / (10 * s) * η < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} := by
      intro i
      have h1 : Continuous fun q : ℝ × Config N => Φ q.1 q.2 i :=
        (continuous_apply i).comp hΦc
      have h2 : Continuous fun q : ℝ × Config N => φ q.1 0 (q.2 i) :=
        hφc.comp (continuous_fst.prodMk (continuous_const.prodMk
          ((continuous_apply i).comp continuous_snd)))
      have hF : Continuous fun q : ℝ × Config N => phaseDist (Φ q.1 q.2 i) (φ q.1 0 (q.2 i)) := by
        unfold phaseDist
        exact (continuous_norm.comp ((continuous_fst.comp h1).sub (continuous_fst.comp h2))).add
          (continuous_norm.comp ((continuous_snd.comp h1).sub (continuous_snd.comp h2)))
      exact sharp_exists_time_measurable _ hF hT _
    have hset : {Z₀ : Config N | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
        ((k : ℝ) - 1) / (10 * s) * η < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} =
        ⋃ i : Fin N, {Z₀ : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T,
          ((k : ℝ) - 1) / (10 * s) * η < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} := by
      ext Z₀
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    rw [hset]
    exact MeasurableSet.iUnion hGi
  obtain ⟨cl, hcl⟩ : ∃ cl : Finset (Fin N) → Set (Config N), ∀ S : Finset (Fin N),
      cl S = if h : 2 ≤ S.card then sharpCluster z₀ r (1 / 200) ε η e S
        (S.min' (Finset.card_pos.mp (by omega))) (S.max' (Finset.card_pos.mp (by omega)))
        else ∅ :=
    ⟨fun S => if h : 2 ≤ S.card then sharpCluster z₀ r (1 / 200) ε η e S
        (S.min' (Finset.card_pos.mp (by omega))) (S.max' (Finset.card_pos.mp (by omega)))
        else ∅, fun S => rfl⟩
  have hcl_meas : ∀ S : Finset (Fin N), MeasurableSet (cl S) := by
    intro S
    rw [hcl S]
    by_cases h : 2 ≤ S.card
    · rw [dif_pos h]
      exact sharp_cluster_measurable _ _ _ _ _ _ _ _ _
    · rw [dif_neg h]
      exact MeasurableSet.empty
  have hcl_rep : ∀ S : Finset (Fin N), S.card = k → ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
      cl S = sharpCluster z₀ r (1 / 200) ε η e S p q := by
    intro S hS
    have h2 : 2 ≤ S.card := by omega
    have hne : (0 : ℕ) < S.card := by omega
    refine ⟨S.min' (Finset.card_pos.mp hne), Finset.min'_mem _ _,
      S.max' (Finset.card_pos.mp hne), Finset.max'_mem _ _,
      ne_of_lt (Finset.min'_lt_max'_of_card S (by omega)), ?_⟩
    rw [hcl S, dif_pos h2]
  haveI hPI : IsProbabilityMeasure (initialMeasure fin) := sharp_isProb hDat
  -- the lower bound for one cluster, by Markov's inequality given the marks of `S`
  have hlow : ∀ S : Finset (Fin N), S.card = k →
      ENNReal.ofReal (c / 2 * (ε ^ 3 * η ^ 3) ^ (k - 1)) ≤ initialLaw fin N (cl S ∩ G) := by
    intro S hS
    obtain ⟨p, hp, q, hq, hpq, hcS⟩ := hcl_rep S hS
    have hXlow := hLow N S hS p hp q hq hpq ε η hε0 hεh₀ hη0 hηh₀ e he
    rw [hcS]
    have hXm : MeasurableSet (sharpCluster z₀ r (1 / 200) ε η e S p q) :=
      sharp_cluster_measurable _ _ _ _ _ _ _ _ _
    obtain ⟨hgm, hbd⟩ := hMean f hf hf0 φ hφ N hN2 Kε hK S q hq τ hτI
    rw [hS] at hbd
    have hdetA : ∀ Z ∈ sharpCluster z₀ r (1 / 200) ε η e S p q \ G,
        ENNReal.ofReal (((k : ℝ) - 1) / (25 * s) * η) ≤ sharpRem ω f φ Kε CK ε τ S q Z := by
      rintro Z ⟨hZX, hZG⟩
      have hZ : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
          phaseDist (Φ t Z i) (φ t 0 (Z i)) ≤ ((k : ℝ) - 1) / (10 * s) * η := by
        intro i t ht
        by_contra hlt
        push_neg at hlt
        exact hZG (by rw [hG]; exact ⟨i, t, ht, hlt⟩)
      exact hD' f hf hf0 φ hφ N hN0d Kε hK Φ hΦ S hS p hp q hq hpq z₀ r e he Z hZX hZ
    have hMarkov := sharp_cluster_markov fin S (sharpCluster z₀ r (1 / 200) ε η e S p q)
      (sharpCluster z₀ r (1 / 200) ε η e S p q \ G) hXm (hXm.diff hGm) Set.diff_subset
      (fun Z Z' => sharp_cluster_piecewise z₀ r (1 / 200) ε η e S p q hp Z Z')
      (sharpRem ω f φ Kε CK ε τ S q) hgm
      (ENNReal.ofReal (Cm * τ * (η + Real.sqrt ε + (k : ℝ) / N)))
      (ENNReal.ofReal (((k : ℝ) - 1) / (25 * s) * η)) hbd hdetA
    have hMle : ENNReal.ofReal (Cm * τ * (η + Real.sqrt ε + (k : ℝ) / N)) ≤
        ENNReal.ofReal (((k : ℝ) - 1) / (25 * s) * η) * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul ha0.le]
      apply ENNReal.ofReal_le_ofReal
      linarith [hratio]
    have hdiff : initialLaw fin N (sharpCluster z₀ r (1 / 200) ε η e S p q \ G) ≤
        ENNReal.ofReal (1 / 2) * initialLaw fin N (sharpCluster z₀ r (1 / 200) ε η e S p q) := by
      have h2 := mul_le_mul_of_nonneg_right hMle
        (zero_le : (0 : ENNReal) ≤ initialLaw fin N (sharpCluster z₀ r (1 / 200) ε η e S p q))
      have h3 := hMarkov.trans h2
      rw [mul_assoc] at h3
      set a0 := ENNReal.ofReal (((k : ℝ) - 1) / (25 * s) * η) with ha0def
      have hA0 : a0 ≠ 0 := (ENNReal.ofReal_pos.2 ha0).ne'
      have hAtop : a0 ≠ ⊤ := ENNReal.ofReal_ne_top
      have hinv : a0⁻¹ * a0 = 1 := ENNReal.inv_mul_cancel hA0 hAtop
      have h4 := mul_le_mul_of_nonneg_left h3 (zero_le : (0 : ENNReal) ≤ a0⁻¹)
      calc initialLaw fin N (sharpCluster z₀ r (1 / 200) ε η e S p q \ G)
          = a0⁻¹ * (a0 * initialLaw fin N (sharpCluster z₀ r (1 / 200) ε η e S p q \ G)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ a0⁻¹ * (a0 * (ENNReal.ofReal (1 / 2) *
              initialLaw fin N (sharpCluster z₀ r (1 / 200) ε η e S p q))) := h4
        _ = ENNReal.ofReal (1 / 2) *
            initialLaw fin N (sharpCluster z₀ r (1 / 200) ε η e S p q) := by
            rw [← mul_assoc, hinv, one_mul]
    have hhalfX := sharp_half_le (initialLaw fin N) _ G hXm hGm (ENNReal.ofReal (1 / 2)) hhalf hdiff
    have hfin2 : ENNReal.ofReal (c / 2 * (ε ^ 3 * η ^ 3) ^ (k - 1)) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (c * (ε ^ 3 * η ^ 3) ^ (k - 1)) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [hfin2]
    exact (mul_le_mul_of_nonneg_left hXlow
      (zero_le : (0 : ENNReal) ≤ ENNReal.ofReal (1 / 2))).trans hhalfX
  refine ⟨fun S => cl S ∩ G, fun S _ => ⟨(hcl_meas S).inter hGm, fun Z hZ => ?_⟩,
    fun S hS => hlow S hS, ?_⟩
  · have h2 : Z ∈ G := hZ.2
    rw [hG] at h2
    exact h2
  · obtain ⟨gf, hgf⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = Cp * (if j = 0 then (ε ^ 3 * η ^ 3) ^ (2 * k - 2)
        else (ε ^ 3 * η ^ 3) ^ (2 * k - j - 1)) := ⟨_, fun j => rfl⟩
    have hg : ∀ j, 0 ≤ gf j := by
      intro j
      rw [hgf]
      apply mul_nonneg hCp0
      split_ifs
      · exact pow_nonneg hu0 _
      · exact pow_nonneg hu0 _
    have hh : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
        ∀ S' ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin N))).erase S,
        (initialLaw fin N ((cl S ∩ G) ∩ (cl S' ∩ G))).toReal ≤ gf (S ∩ S').card := by
      intro S hS S' hS'
      have hSc : S.card = k := (Finset.mem_powersetCard.1 hS).2
      obtain ⟨hne, hS'mem⟩ := Finset.mem_erase.1 hS'
      have hS'c : S'.card = k := (Finset.mem_powersetCard.1 hS'mem).2
      obtain ⟨p, hp, q, hq, hpq, hcS⟩ := hcl_rep S hSc
      obtain ⟨p', hp', q', hq', hpq', hcS'⟩ := hcl_rep S' hS'c
      have hP2 := hPair N S S' hSc hS'c (Ne.symm hne) p hp q hq p' hp' q' hq' z₀ r (1 / 200) ε η
        (by norm_num) (by norm_num) hε0 hη0 e he
      have hsub : (cl S ∩ G) ∩ (cl S' ∩ G) ⊆
          sharpCluster z₀ r (1 / 200) ε η e S p q ∩ sharpCluster z₀ r (1 / 200) ε η e S' p' q' := by
        rw [hcS, hcS']
        exact Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left
      have hle := ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (μ := initialLaw fin N) hsub)
      refine hle.trans (hP2.trans ?_)
      rw [hgf]
      by_cases hd : S ∩ S' = ∅
      · rw [if_pos hd, Finset.card_eq_zero.2 hd]
        simp
      · have hc : (S ∩ S').card ≠ 0 := by rwa [Ne, Finset.card_eq_zero]
        rw [if_neg hd, if_neg hc]
    have hsum2 : ∑ j ∈ Finset.Ico (0 + 1) k, (N : ℝ) ^ (2 * k - j) * gf j =
        Cp * ∑ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) * (ε ^ 3 * η ^ 3) ^ (2 * k - j - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.1 hj).1; omega
      rw [hgf, if_neg hj0]
      ring
    have hsumeq : ∑ j ∈ Finset.range k, (N : ℝ) ^ (2 * k - j) * gf j =
        Cp * ((N : ℝ) ^ (2 * k) * (ε ^ 3 * η ^ 3) ^ (2 * k - 2) +
          ∑ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) * (ε ^ 3 * η ^ 3) ^ (2 * k - j - 1)) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k), hsum2]
      have h0 : gf 0 = Cp * (ε ^ 3 * η ^ 3) ^ (2 * k - 2) := by
        rw [hgf]
        simp
      rw [h0]
      simp only [Nat.sub_zero]
      ring
    refine (sharp_overlap_sum_le gf hg (fun S S' => (initialLaw fin N
      ((cl S ∩ G) ∩ (cl S' ∩ G))).toReal) hh).trans (le_of_eq ?_)
    rw [hsumeq]
    ring

end CoulombCutoff
