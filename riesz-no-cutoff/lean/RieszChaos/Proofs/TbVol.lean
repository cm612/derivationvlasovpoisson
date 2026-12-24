module

public import RieszChaos.Proofs.TbEnc

/-!
# Volume bounds for the encounter sets (brief File 3, `TbVol`)

* `TbData D`: the fixed data `x₀ v v' e δ t₁ c₀ c₁ c₂` and the conclusion of
  `tb_encounter_stable` (with `c₁` replaced by `min c₁ 1`), `tb_data_exists`.
* `tbS P σ r`: pairs `(z,z')` of initial phases whose states at time `σ` lie in the
  `(δ/2) r`-ball; `tbGood P t σ r ζ ζ'`: the conclusions of the encounter estimate.
* The volume is taken for the product of the Vlasov measures `f_0 dz`, which is the
  measure that appears in the entries. Pushing forward by `Φ_{σ,0}` (`pushes_measure`)
  reduces it to the product of the measures `f_σ dz` at time `σ`, on which the density is
  bounded below by compactness and positivity (`tb_density_lower`). No Liouville theorem
  is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos

/-- The fixed encounter data of `tb_encounter_stable`. -/
structure TbData {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f) where
  x₀ : Pos
  v : Pos
  v' : Pos
  e : Pos
  δ : ℝ
  t₁ : ℝ
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  hδ : 0 < δ
  hδ1 : δ ≤ 1 / 100
  ht₁ : 0 < t₁
  ht₁T : t₁ ≤ T
  ht₁1 : t₁ ≤ 1
  hc₀ : 0 < c₀
  hc₁ : 0 < c₁
  hc₁1 : c₁ ≤ 1
  hc₂ : 0 < c₂
  he : ‖e‖ = 1
  hor : ⟪e, v - v'⟫_ℝ = 0
  hW : 1 ≤ ‖v - v'‖
  stable : ∀ t ∈ Ioc 0 t₁, ∀ σ ∈ Icc (t / 4) (3 * t / 4), ∀ r ∈ Ioc 0 (c₁ * t),
    ∀ z z' ζ ζ' : Phase, (D.Φ σ 0 z, D.Φ σ 0 z') ∈ tbStates x₀ v v' e (δ / 2) r →
      ‖ζ - z‖ ≤ c₂ * r → ‖ζ' - z'‖ ≤ c₂ * r →
      (D.Φ σ 0 ζ, D.Φ σ 0 ζ') ∈ tbStates x₀ v v' e δ r ∧
      c₀ / r ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f D.Φ) s ζ ζ' ∧
      (∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖(D.Φ s 0 ζ).1 - (D.Φ s 0 ζ').1‖) ∧
      ‖(D.Φ σ 0 ζ).1 - (D.Φ σ 0 ζ').1‖ ≤ 2 * r

/-- The data package exists (from `tb_encounter_stable`). -/
theorem tb_data_exists {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f)
    (h : PathLossProfile T f) : Nonempty (TbData D) := by
  obtain ⟨x₀, v, v', e, δ, hδ, hδ1, t₁, ht₁, ht₁T, ht₁1, c₀, hc₀, c₁, hc₁, c₂, hc₂, he, hor,
    hW, hst⟩ := tb_encounter_stable D h
  refine ⟨⟨x₀, v, v', e, δ, t₁, c₀, min c₁ 1, c₂, hδ, hδ1, ht₁, ht₁T, ht₁1, hc₀,
    lt_min hc₁ one_pos, min_le_right _ _, hc₂, he, hor, hW, ?_⟩⟩
  intro t ht σ hσ r hr z z' ζ ζ' hst' hζ hζ'
  exact hst t ht σ hσ r ⟨hr.1, hr.2.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1.le)⟩ z z' ζ ζ' hst' hζ hζ'

variable {T : ℝ} {f : ℝ → Phase → ℝ} {D : LinearisedPropagatorData 2 T f}

/-- The conclusions of the encounter estimate at time `σ` for scale `r`. -/
noncomputable def tbGood (P : TbData D) (t σ r : ℝ) (ζ ζ' : Phase) : Prop :=
  P.c₀ / r ≤ ∫ s in (0:ℝ)..t, bKernel (pulledBackKernel 2 f D.Φ) s ζ ζ' ∧
    (∀ s ∈ Icc 0 t, (r + |s - σ|) / 4 ≤ ‖(D.Φ s 0 ζ).1 - (D.Φ s 0 ζ').1‖) ∧
    ‖(D.Φ σ 0 ζ).1 - (D.Φ σ 0 ζ').1‖ ≤ 2 * r

/-- Pairs of initial phases whose states at time `σ` lie in the `(δ/2) r`-ball. -/
noncomputable def tbS (P : TbData D) (σ r : ℝ) : Set (Phase × Phase) :=
  Prod.map (D.Φ σ 0) (D.Φ σ 0) ⁻¹' tbStates P.x₀ P.v P.v' P.e (P.δ / 2) r

/-- Good pairs at time `σ` are good at the points of `tbS` themselves. -/
lemma tb_good_of_mem (P : TbData D) {t σ r : ℝ} (ht : t ∈ Ioc 0 P.t₁)
    (hσ : σ ∈ Icc (t / 4) (3 * t / 4)) (hr : r ∈ Ioc 0 (P.c₁ * t))
    {p : Phase × Phase} (hp : p ∈ tbS P σ r) : tbGood P t σ r p.1 p.2 := by
  have hz : ‖p.1 - p.1‖ ≤ P.c₂ * r := by
    rw [sub_self, norm_zero]; exact mul_nonneg P.hc₂.le hr.1.le
  have hz' : ‖p.2 - p.2‖ ≤ P.c₂ * r := by
    rw [sub_self, norm_zero]; exact mul_nonneg P.hc₂.le hr.1.le
  obtain ⟨_, h1, h2, h3⟩ := P.stable t ht σ hσ r hr p.1 p.2 p.1 p.2 hp hz hz'
  exact ⟨h1, h2, h3⟩

/-- Lower density bound on a compact set, uniform in `σ ∈ [0, t₁]`. -/
lemma tb_density_lower {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) {t₁ : ℝ}
    (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T) {R : ℝ} (hR : 0 ≤ R) :
    ∃ m : ℝ, 0 < m ∧ ∀ σ ∈ Icc (0 : ℝ) t₁, ∀ q ∈ closedBall (0 : Phase) R, m ≤ f σ q := by
  have hK : IsCompact (Icc (0 : ℝ) t₁ ×ˢ closedBall (0 : Phase) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hne : (Icc (0 : ℝ) t₁ ×ˢ closedBall (0 : Phase) R).Nonempty :=
    ⟨(0, 0), ⟨⟨le_rfl, ht₁.le⟩, mem_closedBall_self hR⟩⟩
  have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (Icc (0 : ℝ) t₁ ×ˢ closedBall (0 : Phase) R) := by
    apply h.classical.contDiffOn.continuousOn.mono
    intro p hp
    exact ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, mem_univ _⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hc
  have hpos : 0 < f p₀.1 p₀.2 :=
    h.positive p₀.1 ⟨hp₀.1.1, by linarith [hp₀.1.2]⟩ p₀.2
  refine ⟨f p₀.1 p₀.2, hpos, fun σ hσ q hq => ?_⟩
  have := hmin (show (σ, q) ∈ Icc (0 : ℝ) t₁ ×ˢ closedBall (0 : Phase) R from ⟨hσ, hq⟩)
  simpa using this

/-- Volume of a closed ball of `Pos`, with the constant `tbW`. -/
noncomputable def tbW : ℝ := (volume (closedBall (0 : Pos) 1)).toReal

lemma tbW_pos : 0 < tbW := by
  unfold tbW
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Pos) one_pos).ne'
    measure_closedBall_lt_top.ne

lemma tb_volume_closedBall (x : Pos) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (closedBall x ρ) = ENNReal.ofReal (ρ ^ 3 * tbW) := by
  rw [Measure.addHaar_closedBall' _ _ hρ, finrank_euclideanSpace_fin, ENNReal.ofReal_mul
    (pow_nonneg hρ 3), tbW, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

lemma tb_volume_prod_closedBall (x y : Pos) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    volume (closedBall x ρ ×ˢ closedBall y σ : Set Phase) =
      ENNReal.ofReal (ρ ^ 3 * tbW) * ENNReal.ofReal (σ ^ 3 * tbW) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, tb_volume_closedBall x hρ,
    tb_volume_closedBall y hσ]

/-- The sheared box of pairs: `z` in a fixed ball, `z'` in a box depending on `z`. -/
noncomputable def tbBox (P : TbData D) (r : ℝ) : Set (Phase × Phase) :=
  {p | p.1 ∈ closedBall (P.x₀, P.v) (P.δ / 4) ∧
    p.2.1 ∈ closedBall (p.1.1 - r • P.e) (P.δ * r / 4) ∧ p.2.2 ∈ closedBall P.v' (P.δ / 4)}

lemma tbBox_subset (P : TbData D) {r : ℝ} (hr : 0 ≤ r) :
    tbBox P r ⊆ tbStates P.x₀ P.v P.v' P.e (P.δ / 2) r := by
  rintro p ⟨h1, h2, h3⟩
  have hδ := P.hδ
  rw [mem_closedBall, dist_eq_norm] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · show ‖p.1 - (P.x₀, P.v)‖ ≤ P.δ / 2
    linarith
  · show ‖p.2.2 - P.v'‖ ≤ P.δ / 2
    linarith
  · show ‖p.1.1 - p.2.1 - r • P.e‖ ≤ P.δ / 2 * r
    have e1 : p.1.1 - p.2.1 - r • P.e = -(p.2.1 - (p.1.1 - r • P.e)) := by abel
    rw [e1, norm_neg]
    nlinarith

lemma tbBox_measurable (P : TbData D) (r : ℝ) : MeasurableSet (tbBox P r) := by
  have c1 : Measurable fun p : Phase × Phase => ‖p.1 - (P.x₀, P.v)‖ := by fun_prop
  have c2 : Measurable fun p : Phase × Phase => dist p.2.1 (p.1.1 - r • P.e) := by fun_prop
  have c3 : Measurable fun p : Phase × Phase => dist p.2.2 P.v' := by fun_prop
  have s1 : MeasurableSet {p : Phase × Phase | dist p.1 (P.x₀, P.v) ≤ P.δ / 4} :=
    measurableSet_le (by fun_prop) measurable_const
  have s2 : MeasurableSet {p : Phase × Phase | dist p.2.1 (p.1.1 - r • P.e) ≤ P.δ * r / 4} :=
    measurableSet_le c2 measurable_const
  have s3 : MeasurableSet {p : Phase × Phase | dist p.2.2 P.v' ≤ P.δ / 4} :=
    measurableSet_le c3 measurable_const
  exact s1.inter (s2.inter s3)

lemma tb_box_volume (P : TbData D) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal ((((P.δ / 4) ^ 3 * tbW) ^ 4) * r ^ 3) ≤ volume (tbBox P r) := by
  set q : ℝ := (P.δ / 4) ^ 3 * tbW with hq
  have hq0 : 0 ≤ q := by rw [hq]; exact mul_nonneg (pow_nonneg (by linarith [P.hδ]) 3) tbW_pos.le
  set B1 : Set Phase := closedBall (P.x₀, P.v) (P.δ / 4) with hB1
  have hB1eq : B1 = closedBall P.x₀ (P.δ / 4) ×ˢ closedBall P.v (P.δ / 4) := by
    rw [hB1, closedBall_prod_same]
  have hδ4 : (0 : ℝ) ≤ P.δ / 4 := by linarith [P.hδ]
  have hvB1 : volume B1 = ENNReal.ofReal (q * q) := by
    rw [hB1eq, tb_volume_prod_closedBall _ _ hδ4 hδ4, hq, ← ENNReal.ofReal_mul hq0]
  have hslice : ∀ a ∈ B1, ENNReal.ofReal (q * q * r ^ 3) ≤
      volume (Prod.mk a ⁻¹' tbBox P r) := by
    intro a ha
    have hsub : closedBall (a.1 - r • P.e) (P.δ * r / 4) ×ˢ closedBall P.v' (P.δ / 4) ⊆
        Prod.mk a ⁻¹' tbBox P r := by
      rintro b ⟨hb1, hb2⟩
      exact ⟨ha, hb1, hb2⟩
    refine le_trans ?_ (measure_mono hsub)
    rw [tb_volume_prod_closedBall _ _ (div_nonneg (mul_nonneg P.hδ.le hr) (by norm_num)) hδ4,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (div_nonneg (mul_nonneg P.hδ.le hr) (by norm_num)) 3) tbW_pos.le)]
    apply le_of_eq
    congr 1
    rw [hq]; ring
  rw [Measure.volume_eq_prod, Measure.prod_apply (tbBox_measurable P r)]
  calc ENNReal.ofReal ((q ^ 4) * r ^ 3)
      = ENNReal.ofReal (q * q * r ^ 3) * volume B1 := by
        rw [hvB1, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hq0 hq0) (pow_nonneg hr 3))]
        congr 1; ring
    _ = ∫⁻ a in B1, ENNReal.ofReal (q * q * r ^ 3) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ a in B1, volume (Prod.mk a ⁻¹' tbBox P r) :=
        setLIntegral_mono' (by rw [hB1]; exact isClosed_closedBall.measurableSet) hslice
    _ ≤ ∫⁻ a, volume (Prod.mk a ⁻¹' tbBox P r) := setLIntegral_le_lintegral _ _

lemma tbStates_measurable (x₀ v v' e : Pos) (δ r : ℝ) :
    MeasurableSet (tbStates x₀ v v' e δ r) := by
  have s1 : MeasurableSet {p : Phase × Phase | ‖p.1 - (x₀, v)‖ ≤ δ} :=
    measurableSet_le (by fun_prop) measurable_const
  have s2 : MeasurableSet {p : Phase × Phase | ‖p.2.2 - v'‖ ≤ δ} :=
    measurableSet_le (by fun_prop) measurable_const
  have s3 : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1 - r • e‖ ≤ δ * r} :=
    measurableSet_le (by fun_prop) measurable_const
  exact s1.inter (s2.inter s3)

/-- Lower bound for the product of two `f_σ dz`-measures: on `A`, where both factors
of the density are at least `m`, the product measure is at least `m²` times the volume. -/
lemma tb_pair_lower {g : Phase → ℝ} (hg : Measurable g) {m : ℝ} (hm : 0 ≤ m)
    {A : Set (Phase × Phase)} (hA : MeasurableSet A)
    (hgA : ∀ p ∈ A, m ≤ g p.1 ∧ m ≤ g p.2) :
    ENNReal.ofReal m * (ENNReal.ofReal m * volume A) ≤
      ((volume.withDensity (fun z => ENNReal.ofReal (g z))).prod
        (volume.withDensity (fun z => ENNReal.ofReal (g z)))) A := by
  have hG : Measurable (fun z => ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hg
  rw [prod_withDensity_left hG, withDensity_apply _ hA]
  have h1 : ∫⁻ z in A, ENNReal.ofReal m ∂((volume : Measure Phase).prod
      (volume.withDensity (fun z => ENNReal.ofReal (g z)))) ≤
      ∫⁻ z in A, ENNReal.ofReal (g z.1) ∂((volume : Measure Phase).prod
      (volume.withDensity (fun z => ENNReal.ofReal (g z)))) :=
    setLIntegral_mono' hA (fun p hp => ENNReal.ofReal_le_ofReal (hgA p hp).1)
  rw [setLIntegral_const] at h1
  refine le_trans ?_ h1
  rw [prod_withDensity_right hG, withDensity_apply _ hA]
  have h2 : ENNReal.ofReal m * volume A ≤
      ∫⁻ z in A, ENNReal.ofReal (g z.2) ∂((volume : Measure Phase).prod volume) := by
    have h3 : ∫⁻ z in A, ENNReal.ofReal m ∂((volume : Measure Phase).prod volume) ≤
        ∫⁻ z in A, ENNReal.ofReal (g z.2) ∂((volume : Measure Phase).prod volume) :=
      setLIntegral_mono' hA (fun p hp => ENNReal.ofReal_le_ofReal (hgA p hp).2)
    rwa [setLIntegral_const] at h3
  gcongr

/-- The sheared box lies in a fixed ball. -/
lemma tbBox_norm_le (P : TbData D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {p : Phase × Phase}
    (hp : p ∈ tbBox P r) :
    p.1 ∈ closedBall (0 : Phase) (‖P.x₀‖ + ‖P.v‖ + ‖P.v'‖ + 4) ∧
      p.2 ∈ closedBall (0 : Phase) (‖P.x₀‖ + ‖P.v‖ + ‖P.v'‖ + 4) := by
  obtain ⟨h1, h2, h3⟩ := hp
  rw [mem_closedBall, dist_eq_norm] at h1 h2 h3
  have hδ := P.hδ
  have hδ1 := P.hδ1
  have hδr : P.δ * r / 4 ≤ 1 := by nlinarith
  have A1 : ‖p.1.1 - P.x₀‖ ≤ P.δ / 4 :=
    le_trans (by simpa using norm_fst_le (p.1 - (P.x₀, P.v))) h1
  have A2 : ‖p.1.2 - P.v‖ ≤ P.δ / 4 :=
    le_trans (by simpa using norm_snd_le (p.1 - (P.x₀, P.v))) h1
  have hre : ‖r • P.e‖ = r := by
    rw [norm_smul, P.he, Real.norm_eq_abs, abs_of_nonneg hr0, mul_one]
  have B1 : ‖p.1.1‖ ≤ ‖P.x₀‖ + 1 := by
    have := norm_sub_norm_le p.1.1 P.x₀; linarith
  have B2 : ‖p.1.2‖ ≤ ‖P.v‖ + 1 := by
    have := norm_sub_norm_le p.1.2 P.v; linarith
  have B3 : ‖p.2.2‖ ≤ ‖P.v'‖ + 1 := by
    have := norm_sub_norm_le p.2.2 P.v'; linarith
  have B4 : ‖p.2.1‖ ≤ ‖P.x₀‖ + 3 := by
    have e1 := norm_add_le (p.2.1 - (p.1.1 - r • P.e)) (p.1.1 - r • P.e)
    rw [sub_add_cancel] at e1
    have e2 := norm_sub_le p.1.1 (r • P.e)
    linarith
  have n1 := norm_nonneg P.x₀
  have n2 := norm_nonneg P.v
  have n3 := norm_nonneg P.v'
  constructor <;> rw [mem_closedBall_zero_iff, Prod.norm_def] <;> apply max_le <;> linarith

/-- The first-factor and second-factor density lower bounds on `tbBox`. -/
theorem tb_vol_S {T : ℝ} {f : ℝ → Phase → ℝ} {D : LinearisedPropagatorData 2 T f}
    (h : PathLossProfile T f) (P : TbData D) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ Icc (0 : ℝ) P.t₁, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ 3) ≤
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (tbS P σ r) := by
  have hR0 : 0 ≤ ‖P.x₀‖ + ‖P.v‖ + ‖P.v'‖ + 4 := by positivity
  obtain ⟨m, hm, hmK⟩ := tb_density_lower h P.ht₁ P.ht₁T hR0
  have hq : 0 < (P.δ / 4) ^ 3 * tbW := mul_pos (pow_pos (div_pos P.hδ (by norm_num)) 3) tbW_pos
  refine ⟨m * m * ((P.δ / 4) ^ 3 * tbW) ^ 4, by positivity, fun σ hσ r hr0 hr1 => ?_⟩
  have hσT : σ ∈ profileTimeInterval T := ⟨hσ.1, by linarith [hσ.2, P.ht₁T]⟩
  have hpm := D.frame.pushes_measure σ hσT
  have hpp := hpm.prod hpm
  have hstS : NullMeasurableSet (tbStates P.x₀ P.v P.v' P.e (P.δ / 2) r)
      ((vlasovMeasure f σ).prod (vlasovMeasure f σ)) :=
    (tbStates_measurable _ _ _ _ _ _).nullMeasurableSet
  have hfm : Measurable (f σ) := (h.contDiff_two σ hσT).continuous.measurable
  have hpair := tb_pair_lower (g := f σ) hfm hm.le (tbBox_measurable P r) (fun p hp => by
    obtain ⟨n1, n2⟩ := tbBox_norm_le P hr0 hr1 hp
    exact ⟨hmK σ hσ p.1 n1, hmK σ hσ p.2 n2⟩)
  have hbox := tb_box_volume P hr0
  have hmono : (vlasovMeasure f σ).prod (vlasovMeasure f σ) (tbBox P r) ≤
      (vlasovMeasure f σ).prod (vlasovMeasure f σ) (tbStates P.x₀ P.v P.v' P.e (P.δ / 2) r) :=
    measure_mono (tbBox_subset P hr0)
  have hq0 : 0 ≤ ((P.δ / 4) ^ 3 * tbW) ^ 4 * r ^ 3 :=
    mul_nonneg (pow_nonneg hq.le 4) (pow_nonneg hr0 3)
  have e1 : ENNReal.ofReal (m * m * ((P.δ / 4) ^ 3 * tbW) ^ 4 * r ^ 3) =
      ENNReal.ofReal m * (ENNReal.ofReal m * ENNReal.ofReal
        (((P.δ / 4) ^ 3 * tbW) ^ 4 * r ^ 3)) := by
    rw [show m * m * ((P.δ / 4) ^ 3 * tbW) ^ 4 * r ^ 3 =
      m * (m * (((P.δ / 4) ^ 3 * tbW) ^ 4 * r ^ 3)) by ring,
      ENNReal.ofReal_mul hm.le, ENNReal.ofReal_mul hm.le]
  unfold tbS
  rw [hpp.measure_preimage hstS]
  calc ENNReal.ofReal (m * m * ((P.δ / 4) ^ 3 * tbW) ^ 4 * r ^ 3)
      = ENNReal.ofReal m * (ENNReal.ofReal m * ENNReal.ofReal
          (((P.δ / 4) ^ 3 * tbW) ^ 4 * r ^ 3)) := e1
    _ ≤ ENNReal.ofReal m * (ENNReal.ofReal m * volume (tbBox P r)) := by gcongr
    _ ≤ _ := hpair
    _ ≤ _ := hmono

end RieszChaos
