module

public import VPFPChaos.Limit.Dual
public import VPFPChaos.Limit.Duhamel
public import VPFPChaos.Limit.Field

/-!
# Weak continuity in time and continuity of the field (blueprint `LIMIT.md`, section 6)

Weak continuity in time of the solution of the linear Duhamel equation
(`duhamel_weak_continuous`) and joint continuity of the induced field `E_t(x) = K ∗ ρ_t(x)`
(`field_continuous`).

Main declarations: `duhamel_weak_continuous`, `field_continuous`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal


/-- The distance to the periods is the distance to the origin on `ℝ³`. -/
theorem dper_whole (I : Interaction) (hG : I.geom = .whole) (z : Pos) :
    dper I.geom z = ‖z‖ := by
  have hp : I.geom.periods = ({0} : Set Pos) := by rw [hG]; rfl
  unfold dper
  rw [hp, Metric.infDist_singleton, dist_zero_right]

/-- The cut-off kernel `Kc` is invariant under translations by the torus lattice. -/
theorem Kc_add_period (I : Interaction) (hG : I.geom = .torus) {s : ℝ} (hs : 0 < s) (z : Pos)
    {y : Pos} (hy : y ∈ I.geom.periods) : Kc I s (z + y) = Kc I s z := by
  have hd : dper I.geom (z + y) = dper I.geom z := perDist_add_period_eq hy z
  unfold Kc
  rw [hd]
  by_cases hds : dper I.geom z ≤ s
  · rw [cutoffS_eq_zero hs hds, zero_smul, zero_smul]
  · push_neg at hds
    have hz : z ∉ I.geom.periods := fun hzP => by
      have h0 : dper I.geom z = 0 := Metric.infDist_zero_of_mem hzP
      linarith
    rw [kernel_periodic I hG z hz y hy]

/-- Tail bound for the cut-off kernel on `ℝ³`: `‖Kc z‖ ≤ C R^{-2}` for `‖z‖ ≥ R ≥ 2s`. -/
theorem Kc_tail_whole (I : Interaction) (hG : I.geom = .whole) {s : ℝ} (hs : 0 < s) {C : ℝ}
    (hC0 : 0 ≤ C) (hK : ∀ x ∉ I.geom.periods, ‖I.K x‖ ≤ C * dper I.geom x ^ (-2 : ℝ))
    {R : ℝ} (hR2 : 2 * s ≤ R) (hR0 : 0 < R) (z : Pos) (hz : R ≤ ‖z‖) :
    ‖Kc I s z‖ ≤ C * R ^ (-2 : ℝ) := by
  have hzP : z ∉ I.geom.periods := fun h0 => by
    have h1 : dper I.geom z = 0 := Metric.infDist_zero_of_mem h0
    rw [dper_whole I hG z] at h1
    linarith
  have hd : 2 * s ≤ dper I.geom z := by rw [dper_whole I hG z]; linarith
  unfold Kc
  rw [cutoffS_eq_one hs hd, one_smul]
  exact (hK z hzP).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR0 (by rw [dper_whole I hG z]; exact hz) (by norm_num)) hC0)

/-- Uniform continuity of `Kc` on `ℝ³`: continuity together with decay at infinity. -/
theorem Kc_uc_whole (I : Interaction) (hG : I.geom = .whole) {s : ℝ} (hs : 0 < s) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ a b : Pos, dist a b < δ → dist (Kc I s a) (Kc I s b) < ε := by
  obtain ⟨C, hC0, hK0⟩ := kernel_bounds I
  have hK : ∀ x ∉ I.geom.periods, ‖I.K x‖ ≤ C * dper I.geom x ^ (-2 : ℝ) :=
    fun x hx => (hK0 x hx).1
  have hT : Tendsto (fun R : ℝ => C * R ^ (-2 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul C
    simpa using h
  obtain ⟨R, hRtail, hR2⟩ := ((hT.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).and
    (eventually_ge_atTop (2 * s))).exists
  have hR0 : 0 < R := by linarith
  obtain ⟨δ1, hδ1, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Pos) (R + 2)).uniformContinuousOn_of_continuous
      (Kc_continuous I hs).continuousOn) ε hε
  refine ⟨min δ1 1, lt_min hδ1 one_pos, fun a b hab => ?_⟩
  have hab1 : dist a b < δ1 := lt_of_lt_of_le hab (min_le_left _ _)
  have hab2 : dist a b < 1 := lt_of_lt_of_le hab (min_le_right _ _)
  have hnb : ‖b‖ ≤ ‖a‖ + 1 := by
    have h := dist_triangle b a 0
    rw [dist_zero_right, dist_zero_right, dist_comm b a] at h
    linarith
  have hna : ‖a‖ ≤ ‖b‖ + 1 := by
    have h := dist_triangle a b 0
    rw [dist_zero_right, dist_zero_right] at h
    linarith
  rcases le_total ‖a‖ (R + 1) with ha | ha
  · exact hu a (mem_closedBall_zero_iff.mpr (by linarith)) b
      (mem_closedBall_zero_iff.mpr (by linarith)) hab1
  · have hb : R ≤ ‖b‖ := by linarith
    have ha' : R ≤ ‖a‖ := by linarith
    have ta := Kc_tail_whole I hG hs hC0 hK hR2 hR0 a ha'
    have tb := Kc_tail_whole I hG hs hC0 hK hR2 hR0 b hb
    calc dist (Kc I s a) (Kc I s b) ≤ ‖Kc I s a‖ + ‖Kc I s b‖ := by
          rw [dist_eq_norm]; exact norm_sub_le _ _
      _ < ε := by linarith

/-- A lattice point close to each `a`: rounding each coordinate. -/
theorem exists_lattice_round (a : Pos) : ∃ ℓ ∈ Geometry.lattice, ‖a - ℓ‖ ≤ 1 := by
  set ℓ : Pos := WithLp.toLp 2 (fun i => ((round (a i) : ℤ) : ℝ)) with hℓdef
  refine ⟨ℓ, fun i => ⟨round (a i), by simp [hℓdef]⟩, ?_⟩
  have hi : ∀ i, ‖(a - ℓ) i‖ ≤ 1 / 2 := by
    intro i
    simp only [hℓdef, PiLp.sub_apply, Real.norm_eq_abs]
    exact abs_sub_round (a i)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hsum : ‖(a - ℓ) 0‖ ^ 2 + ‖(a - ℓ) 1‖ ^ 2 + ‖(a - ℓ) 2‖ ^ 2 ≤ 1 := by
    nlinarith [hi 0, hi 1, hi 2, norm_nonneg ((a - ℓ) 0), norm_nonneg ((a - ℓ) 1),
      norm_nonneg ((a - ℓ) 2)]
  calc Real.sqrt (‖(a - ℓ) 0‖ ^ 2 + ‖(a - ℓ) 1‖ ^ 2 + ‖(a - ℓ) 2‖ ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt hsum
    _ = 1 := Real.sqrt_one

/-- Uniform continuity of `Kc` on the torus, from periodicity and compactness. -/
theorem Kc_uc_torus (I : Interaction) (hG : I.geom = .torus) {s : ℝ} (hs : 0 < s) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ a b : Pos, dist a b < δ → dist (Kc I s a) (Kc I s b) < ε := by
  obtain ⟨δ1, hδ1, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Pos) 2).uniformContinuousOn_of_continuous
      (Kc_continuous I hs).continuousOn) ε hε
  refine ⟨min δ1 1, lt_min hδ1 one_pos, fun a b hab => ?_⟩
  have hab1 : dist a b < δ1 := lt_of_lt_of_le hab (min_le_left _ _)
  have hab2 : dist a b < 1 := lt_of_lt_of_le hab (min_le_right _ _)
  obtain ⟨ℓ, hℓ, hal⟩ := exists_lattice_round a
  have hℓP : ℓ ∈ I.geom.periods := by rw [hG]; exact hℓ
  have hA : Kc I s a = Kc I s (a - ℓ) := by
    have h := Kc_add_period I hG hs (a - ℓ) hℓP
    rw [sub_add_cancel] at h
    exact h
  have hB : Kc I s b = Kc I s (b - ℓ) := by
    have h := Kc_add_period I hG hs (b - ℓ) hℓP
    rw [sub_add_cancel] at h
    exact h
  have hbl : ‖b - ℓ‖ ≤ 2 := by
    have h1 : ‖b - ℓ‖ ≤ ‖a - ℓ‖ + ‖b - a‖ := by
      calc ‖b - ℓ‖ = ‖(a - ℓ) + (b - a)‖ := by congr 1; abel
        _ ≤ ‖a - ℓ‖ + ‖b - a‖ := norm_add_le _ _
    have h2 : ‖b - a‖ = dist a b := by rw [dist_eq_norm, norm_sub_rev]
    linarith
  have hdist : dist (a - ℓ) (b - ℓ) < δ1 := by rw [dist_sub_right]; exact hab1
  rw [hA, hB]
  exact hu (a - ℓ) (mem_closedBall_zero_iff.mpr (by linarith)) (b - ℓ)
    (mem_closedBall_zero_iff.mpr hbl) hdist

/-- Uniform continuity of the cut-off kernel, on both geometries. -/
theorem Kc_uniform (I : Interaction) {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : Pos, dist a b < δ → dist (Kc I s a) (Kc I s b) < ε := by
  rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hG | hG
  · exact Kc_uc_whole I hG hs hε
  · exact Kc_uc_torus I hG hs hε

/-- Continuity of a `Pos`-valued map from continuity of its three coordinates. -/
theorem continuousOn_pos_of_coord {α : Type*} [TopologicalSpace α] {f : α → Pos} {s : Set α}
    (hf : ∀ i : Fin 3, ContinuousOn (fun a => f a i) s) : ContinuousOn f s := by
  have h : ContinuousOn (fun a => (WithLp.ofLp (f a) : Fin 3 → ℝ)) s :=
    continuousOn_pi.mpr hf
  have h2 := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn h
  refine h2.congr ?_
  intro a _
  simp

/-- Coordinates of a `Pos` vector are bounded by its norm. -/
theorem coord_norm_le (v : Pos) (i : Fin 3) : ‖v i‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (v i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- The negative of a period is a period. -/
theorem periods_neg_mem (G : Geometry) {y : Pos} (hy : y ∈ G.periods) : -y ∈ G.periods := by
  rcases (show G = .whole ∨ G = .torus by cases G <;> simp) with hG | hG
  · rw [hG] at hy ⊢
    have h0 : y = 0 := hy
    rw [h0, neg_zero]
    exact Set.mem_singleton _
  · rw [hG] at hy ⊢
    have hy' : ∀ i, ∃ n : ℤ, y i = n := hy
    intro i
    obtain ⟨n, hn⟩ := hy' i
    exact ⟨-n, by simp [hn]⟩

/-- The cut-off kernel is invariant under translation by any period. -/
theorem Kc_add_periods (I : Interaction) {s : ℝ} (hs : 0 < s) (z : Pos) {y : Pos}
    (hy : y ∈ I.geom.periods) : Kc I s (z + y) = Kc I s z := by
  rcases (show I.geom = .whole ∨ I.geom = .torus by cases h : I.geom <;> simp [h]) with hG | hG
  · have h0 : y = 0 := by rw [hG] at hy; exact hy
    simp [h0]
  · exact Kc_add_period I hG hs z hy

/-- An ENNReal-finite `normB` gives integrability of the function on the domain. -/
theorem integrable_of_normB_lt (G : Geometry) {F : Phase → ℝ} (hF : Measurable F)
    (hfin : normB G F < ⊤) : Integrable F (volume.restrict G.domain) := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  have h1 : eLpNorm F 1 (volume.restrict G.domain) ≤ normB G F := by
    unfold normB
    exact le_self_add
  rw [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable] at h1
  exact lt_of_le_of_lt h1 hfin

/-- The `L¹` norm of a function with `normB ≤ ofReal B` is bounded by `max B 0`. -/
theorem integral_norm_le_of_normB (G : Geometry) {F : Phase → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : normB G F ≤ ENNReal.ofReal B) : ∫ z in G.domain, ‖F z‖ ≤ max B 0 := by
  have h1 : eLpNorm F 1 (volume.restrict G.domain) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hB
    unfold normB
    exact le_self_add
  rw [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable] at h1
  rw [integral_norm_eq_lintegral_enorm hF.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
    (le_trans h1 (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- A measurable, bounded `Pos`-valued function times an integrable real function is integrable. -/
theorem integrable_smul_bdd {μ : Measure Phase} {F : Phase → ℝ} {f : Phase → Pos}
    (hF : Integrable F μ) (hfm : Measurable f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    Integrable (fun z => F z • f z) μ := by
  refine Integrable.mono' (hF.norm.mul_const B)
    (hF.aestronglyMeasurable.smul hfm.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)

/-- Taking the coordinate `i` commutes with the Bochner integral. -/
theorem coord_integral {μ : Measure Phase} {f : Phase → Pos} (hf : Integrable f μ) (i : Fin 3) :
    (∫ z, f z ∂μ) i = ∫ z, f z i ∂μ := by
  have h := (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).integral_comp_comm hf
  simpa using h.symm

/-- The density `ρ_h(y) = ∫ h(y,v) dv` is measurable. -/
theorem measurable_rhoOf_of {h : Phase → ℝ} (hh : Measurable h) : Measurable (rhoOf h) := by
  have h2 : StronglyMeasurable (Function.uncurry (fun (y v : Pos) => h (y, v))) :=
    hh.stronglyMeasurable
  exact (h2.integral_prod_right (ν := (volume : Measure Pos))).measurable

/-- Fubini on the phase domain: `∫_Ω h(z) g(z.1) = ∫_cell ρ_h(y) g(y)`. -/
theorem cell_fubini (G : Geometry) {h : Phase → ℝ} (hh : Integrable h (volume.restrict G.domain))
    {g : Pos → Pos} (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) :
    ∫ z in G.domain, h z • g z.1 = ∫ y in G.cell, rhoOf h y • g y := by
  have hdom : (volume : Measure Phase).restrict G.domain =
      (volume.restrict G.cell).prod (volume : Measure Pos) := by
    rw [show G.domain = G.cell ×ˢ (Set.univ : Set Pos) from rfl,
      show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
      ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hdom] at hh ⊢
  have hint : Integrable (fun z : Phase => h z • g z.1) ((volume.restrict G.cell).prod
      (volume : Measure Pos)) :=
    integrable_smul_bdd hh (hg.comp measurable_fst) (fun z => hB z.1)
  rw [integral_prod _ hint]
  congr 1
  funext y
  show ∫ v : Pos, h (y, v) • g y = rhoOf h y • g y
  rw [integral_smul_const]
  rfl

/-- A uniform bound for the cut-off kernel `Kc_s` on the whole of `Pos`. -/
theorem Kc_bound_all (I : Interaction) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Pos, ‖Kc I s z‖ ≤ B := by
  obtain ⟨C, hC0, hK0⟩ := kernel_bounds I
  exact ⟨C * s ^ (-2 : ℝ), mul_nonneg hC0 (Real.rpow_nonneg hs.le _),
    fun z => Kc_bound I hs hC0 (fun z hz => (hK0 z hz).1) z⟩

/-- The cut-off field `x ↦ ∫ h_t(z) K_s(x - z.1) dz` over the phase domain. -/
noncomputable def fieldCut (I : Interaction) (h : ℝ → Phase → ℝ) (s t : ℝ) (x : Pos) : Pos :=
  ∫ z in I.geom.domain, h t z • Kc I s (x - z.1)

/-- Integrability of the cut-off field integrand, for `t ∈ [0, T]`. -/
theorem fieldCut_integrable (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (x : Pos) : Integrable (fun z : Phase => h t z • Kc I s (x - z.1))
      (volume.restrict I.geom.domain) := by
  obtain ⟨Bc, -, hKb⟩ := Kc_bound_all I hs
  have hmt : Measurable (h t) := measurable_slice_of hh.meas t
  have hKm : Measurable (fun z : Phase => Kc I s (x - z.1)) :=
    (Kc_continuous I hs).measurable.comp (measurable_const.sub measurable_fst)
  exact integrable_smul_bdd (integrable_of_normB_lt I.geom hmt
    (lt_of_le_of_lt (hh.bound t ht) ENNReal.ofReal_lt_top)) hKm (fun z => hKb _)

/-- Coordinates of the cut-off field are scalar integrals. -/
theorem fieldCut_coord (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (x : Pos) (i : Fin 3) :
    fieldCut I h s t x i = ∫ z in I.geom.domain, h t z * Kc I s (x - z.1) i := by
  unfold fieldCut
  rw [coord_integral (fieldCut_integrable I hh hs ht x) i]
  congr 1

/-- Time continuity of the cut-off field, from weak continuity (`hw`). -/
theorem fieldCut_time_cont (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd)
    (hw : ∀ g : Phase → ℝ, Continuous g → (∃ C0, ∀ z, |g z| ≤ C0) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      ContinuousOn (fun t => ∫ z in I.geom.domain, h t z * g z) (Icc (0 : ℝ) T))
    {s : ℝ} (hs : 0 < s) (x : Pos) :
    ContinuousOn (fun t => fieldCut I h s t x) (Icc (0 : ℝ) T) := by
  obtain ⟨Bc, -, hKb⟩ := Kc_bound_all I hs
  refine continuousOn_pos_of_coord (fun i => ?_)
  have hg : Continuous (fun z : Phase => Kc I s (x - z.1) i) :=
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.comp
      ((Kc_continuous I hs).comp (continuous_const.sub continuous_fst))
  have hbd : ∃ C0, ∀ z : Phase, |Kc I s (x - z.1) i| ≤ C0 := ⟨Bc, fun z => by
    rw [← Real.norm_eq_abs]
    exact le_trans (coord_norm_le _ i) (hKb _)⟩
  have hper : ∀ y ∈ I.geom.periods, ∀ z : Phase,
      (fun z : Phase => Kc I s (x - z.1) i) (z.1 + y, z.2)
        = (fun z : Phase => Kc I s (x - z.1) i) z := by
    intro y hy z
    show Kc I s (x - (z.1 + y)) i = Kc I s (x - z.1) i
    rw [show x - (z.1 + y) = (x - z.1) + (-y) by abel,
      Kc_add_periods I hs _ (periods_neg_mem _ hy)]
  have hc := hw _ hg hbd hper
  refine hc.congr ?_
  intro t ht
  exact (fieldCut_coord I hh hs ht x i)

/-- Equicontinuity of the cut-off field in `x`, uniformly in `t ∈ [0, T]`. -/
theorem fieldCut_equicont (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ x x' : Pos, dist x x' < δ →
      dist (fieldCut I h s t x) (fieldCut I h s t x') < ε := by
  have hB'0 : (0 : ℝ) ≤ max Bd 0 := le_max_right _ _
  have hε' : 0 < ε / (max Bd 0 + 1) := by positivity
  obtain ⟨δ, hδ, hu⟩ := Kc_uniform I hs hε'
  refine ⟨δ, hδ, fun t ht x x' hxx' => ?_⟩
  have hi1 := fieldCut_integrable I hh hs ht x
  have hi2 := fieldCut_integrable I hh hs ht x'
  have hsub : fieldCut I h s t x - fieldCut I h s t x'
      = ∫ z in I.geom.domain, h t z • (Kc I s (x - z.1) - Kc I s (x' - z.1)) := by
    unfold fieldCut
    rw [← integral_sub hi1 hi2]
    congr 1
    funext z
    rw [smul_sub]
  have hmt : Measurable (h t) := measurable_slice_of hh.meas t
  have hint1 : Integrable (fun z : Phase => ‖h t z‖) (volume.restrict I.geom.domain) :=
    (integrable_of_normB_lt I.geom hmt
      (lt_of_le_of_lt (hh.bound t ht) ENNReal.ofReal_lt_top)).norm
  have hint : Integrable (fun z : Phase => ε / (max Bd 0 + 1) * ‖h t z‖)
      (volume.restrict I.geom.domain) := hint1.const_mul _
  have hnorm : ‖∫ z in I.geom.domain, h t z • (Kc I s (x - z.1) - Kc I s (x' - z.1))‖
      ≤ ε / (max Bd 0 + 1) * max Bd 0 := by
    refine le_trans (norm_integral_le_of_norm_le hint (Eventually.of_forall fun z => ?_)) ?_
    · have hd := hu (x - z.1) (x' - z.1) (by rw [dist_sub_right]; exact hxx')
      rw [dist_eq_norm] at hd
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_norm_le_of_normB I.geom hmt (hh.bound t ht)) (by positivity)
  have hlt : ε / (max Bd 0 + 1) * max Bd 0 < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < max Bd 0 + 1)]
    nlinarith
  rw [dist_eq_norm, hsub]
  exact lt_of_le_of_lt hnorm hlt

/-- Joint continuity of the cut-off field on `[0, T] × Pos`. -/
theorem fieldCut_joint (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd)
    (hw : ∀ g : Phase → ℝ, Continuous g → (∃ C0, ∀ z, |g z| ≤ C0) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      ContinuousOn (fun t => ∫ z in I.geom.domain, h t z * g z) (Icc (0 : ℝ) T))
    {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × Pos => fieldCut I h s p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) := by
  intro p0 hp0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ht0 : p0.1 ∈ Icc (0 : ℝ) T := hp0.1
  obtain ⟨δ1, hδ1, hT⟩ := Metric.continuousWithinAt_iff.mp
    (fieldCut_time_cont I hh hw hs p0.2 p0.1 ht0) (ε / 2) (by positivity)
  obtain ⟨δ2, hδ2, hE⟩ := fieldCut_equicont I hh hs (show (0 : ℝ) < ε / 2 by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun {p} hp hpd => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hpd
  have h1 : dist p.1 p0.1 < δ1 := lt_of_lt_of_le hpd.1 (min_le_left _ _)
  have h2 : dist p.2 p0.2 < δ2 := lt_of_lt_of_le hpd.2 (min_le_right _ _)
  have ht : p.1 ∈ Icc (0 : ℝ) T := hp.1
  calc dist (fieldCut I h s p.1 p.2) (fieldCut I h s p0.1 p0.2)
      ≤ dist (fieldCut I h s p.1 p.2) (fieldCut I h s p.1 p0.2)
        + dist (fieldCut I h s p.1 p0.2) (fieldCut I h s p0.1 p0.2) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hE p.1 ht p.2 p0.2 h2) (hT ht h1)
    _ = ε := add_halves ε

/-- Integrability of `F • f` for a real integrable `F` and a bounded measurable `f`, in any space. -/
theorem integrable_smul_bdd_gen {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    {f : α → Pos} (hF : Integrable F μ) (hfm : Measurable f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    Integrable (fun z => F z • f z) μ := by
  refine Integrable.mono' (hF.norm.mul_const B)
    (hF.aestronglyMeasurable.smul hfm.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)

/-- A measurable function with finite `L¹` norm is integrable. -/
theorem integrable_of_eLpNorm_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hF : Measurable F) (h1 : eLpNorm F 1 μ < ⊤) : Integrable F μ := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rwa [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable] at h1

/-- The spatial density of `h t` has the uniform `L¹` and `L²⁵⁶` bound, for `t ∈ [0, T]`. -/
theorem rho_facts (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    {Cr : ℝ} (hCr0 : 0 ≤ Cr)
    (hrho : ∀ {g : Phase → ℝ}, Measurable g → (∀ y ∈ I.geom.periods, ∀ z : Phase,
      g (z.1 + y, z.2) = g z) → eLpNorm (rhoOf g) 1 (volume.restrict I.geom.cell)
        + eLpNorm (rhoOf g) 256 (volume.restrict I.geom.cell) ≤ ENNReal.ofReal Cr * normB I.geom g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measurable (rhoOf (h t)) ∧ eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell)
        + eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell) ≤ ENNReal.ofReal (Cr * Bd) := by
  have hmt : Measurable (h t) := measurable_slice_of hh.meas t
  refine ⟨measurable_rhoOf_of hmt, ?_⟩
  refine le_trans (hrho hmt (hh.periodic t)) ?_
  rw [ENNReal.ofReal_mul hCr0]
  gcongr
  exact hh.bound t ht

/-- Approximation of the field by the cut-off field, uniformly in `t ∈ [0, T]` and `x`. -/
theorem field_approx (I : Interaction) {T Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    {Cr : ℝ} (hCr0 : 0 ≤ Cr)
    (hrho : ∀ {g : Phase → ℝ}, Measurable g → (∀ y ∈ I.geom.periods, ∀ z : Phase,
      g (z.1 + y, z.2) = g z) → eLpNorm (rhoOf g) 1 (volume.restrict I.geom.cell)
        + eLpNorm (rhoOf g) 256 (volume.restrict I.geom.cell) ≤ ENNReal.ofReal Cr * normB I.geom g)
    {Cn : ℝ} (hCn0 : 0 ≤ Cn)
    (hnear : ∀ (ρ : Pos → ℝ), Measurable ρ → ∀ x : Pos, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      eLpNorm ρ 256 (volume.restrict I.geom.cell) < ⊤ →
      ∫⁻ y in I.geom.cell, ENNReal.ofReal
          ‖(if dper I.geom (x - y) < r then ρ y • I.K (x - y) else 0)‖
        ≤ eLpNorm ρ 256 (volume.restrict I.geom.cell) *
          ENNReal.ofReal (Cn * r ^ (1 - 3 / (256 : ℝ))))
    {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Pos) :
    dist (fieldOf I h t x) (fieldCut I h s t x)
      ≤ max (Cr * Bd) 0 * (Cn * (2 * s) ^ (1 - 3 / (256 : ℝ))) := by
  obtain ⟨hρm, hsumB⟩ := rho_facts I hh hCr0 hrho ht
  set ρ := rhoOf (h t) with hρdef
  have hfin1 : eLpNorm ρ 1 (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_trans le_self_add hsumB) ENNReal.ofReal_lt_top
  have hfin256 : eLpNorm ρ 256 (volume.restrict I.geom.cell) < ⊤ :=
    lt_of_le_of_lt (le_trans le_add_self hsumB) ENNReal.ofReal_lt_top
  have hp256 : (eLpNorm ρ 256 (volume.restrict I.geom.cell)).toReal ≤ max (Cr * Bd) 0 :=
    ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (le_trans (le_trans le_add_self hsumB) (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  obtain ⟨_, _, hkb⟩ := kconv_bound I
  have hK := (hkb ρ hρm hfin1 hfin256 x).1
  have hmt : Measurable (h t) := measurable_slice_of hh.meas t
  obtain ⟨Bc, -, hKb⟩ := Kc_bound_all I hs
  have hKcm : Measurable (fun y : Pos => Kc I s (x - y)) :=
    (Kc_continuous I hs).measurable.comp (measurable_const.sub measurable_id)
  have hcellF : fieldCut I h s t x = ∫ y in I.geom.cell, ρ y • Kc I s (x - y) :=
    cell_fubini I.geom (integrable_of_normB_lt I.geom hmt
      (lt_of_le_of_lt (hh.bound t ht) ENNReal.ofReal_lt_top)) hKcm (fun y => hKb _)
  have hKc : Integrable (fun y => ρ y • Kc I s (x - y)) (volume.restrict I.geom.cell) :=
    integrable_smul_bdd_gen (integrable_of_eLpNorm_one hρm hfin1) hKcm (fun y => hKb _)
  have hdiff : fieldOf I h t x - fieldCut I h s t x
      = ∫ y in I.geom.cell, ρ y • (I.K (x - y) - Kc I s (x - y)) := by
    rw [hcellF]
    show kconv I ρ x - _ = _
    unfold kconv
    rw [← integral_sub hK hKc]
    congr 1
    funext y
    rw [smul_sub]
  have hpt : ∀ y : Pos, ‖ρ y • (I.K (x - y) - Kc I s (x - y))‖
      ≤ ‖(if dper I.geom (x - y) < 2 * s then ρ y • I.K (x - y) else 0)‖ := by
    intro y
    have hdiff' : I.K (x - y) - Kc I s (x - y)
        = (1 - cutoffS s (dper I.geom (x - y))) • I.K (x - y) := by
      unfold Kc
      rw [sub_smul, one_smul]
    rw [hdiff', smul_smul]
    by_cases hd : dper I.geom (x - y) < 2 * s
    · rw [if_pos hd, norm_smul, norm_smul]
      have hc0 := cutoffS_nonneg s (dper I.geom (x - y))
      have hc1 := cutoffS_le_one s (dper I.geom (x - y))
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [norm_mul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - cutoffS s (dper I.geom (x - y)))]
      exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)
    · rw [if_neg hd, cutoffS_eq_one hs (not_lt.mp hd)]
      simp
  have hbound : ‖∫ y in I.geom.cell, ρ y • (I.K (x - y) - Kc I s (x - y))‖
      ≤ max (Cr * Bd) 0 * (Cn * (2 * s) ^ (1 - 3 / (256 : ℝ))) := by
    have hX : 0 ≤ Cn * (2 * s) ^ (1 - 3 / (256 : ℝ)) :=
      mul_nonneg hCn0 (Real.rpow_nonneg (by linarith) _)
    calc ‖∫ y in I.geom.cell, ρ y • (I.K (x - y) - Kc I s (x - y))‖
        ≤ (∫⁻ y in I.geom.cell, ENNReal.ofReal ‖ρ y • (I.K (x - y) - Kc I s (x - y))‖).toReal :=
          norm_integral_le_lintegral_norm _
      _ ≤ (∫⁻ y in I.geom.cell, ENNReal.ofReal
          ‖(if dper I.geom (x - y) < 2 * s then ρ y • I.K (x - y) else 0)‖).toReal :=
          ENNReal.toReal_mono
            (ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin256.ne ENNReal.ofReal_ne_top)
              (hnear ρ hρm x (2 * s) (by linarith) (by linarith) hfin256))
            (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpt y))
      _ ≤ (eLpNorm ρ 256 (volume.restrict I.geom.cell)
            * ENNReal.ofReal (Cn * (2 * s) ^ (1 - 3 / (256 : ℝ)))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hfin256.ne ENNReal.ofReal_ne_top)
            (hnear ρ hρm x (2 * s) (by linarith) (by linarith) hfin256)
      _ = (eLpNorm ρ 256 (volume.restrict I.geom.cell)).toReal
            * (Cn * (2 * s) ^ (1 - 3 / (256 : ℝ))) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hX]
      _ ≤ max (Cr * Bd) 0 * (Cn * (2 * s) ^ (1 - 3 / (256 : ℝ))) :=
          mul_le_mul_of_nonneg_right hp256 hX
  rw [dist_eq_norm, hdiff]
  exact hbound

/-- **Joint continuity of the field**, from weak continuity in time and the uniform bound in `B`. -/
theorem field_continuous (I : Interaction) {T : ℝ} {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hw : ∀ g : Phase → ℝ, Continuous g → (∃ C0, ∀ z, |g z| ≤ C0) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      ContinuousOn (fun t => ∫ z in I.geom.domain, h t z * g z) (Icc (0 : ℝ) T)) :
    ContinuousOn (fun p : ℝ × Pos => fieldOf I h p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ) ∧
    (∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fieldOf I h t x‖ ≤ M) := by
  obtain ⟨Cr, hCr0, hrho⟩ := rho_bounds I.geom
  obtain ⟨Cn, hCn0, hnear⟩ := near_lintegral_norm_le I
  obtain ⟨Ck, hCk0, hkb⟩ := kconv_bound I
  have hbnd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖fieldOf I h t x‖ ≤ Ck * max (Cr * Bd) 0 := by
    intro t ht x
    obtain ⟨hρm, hsumB⟩ := rho_facts I hh hCr0 hrho ht
    have hfin1 : eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell) < ⊤ :=
      lt_of_le_of_lt (le_trans le_self_add hsumB) ENNReal.ofReal_lt_top
    have hfin256 : eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell) < ⊤ :=
      lt_of_le_of_lt (le_trans le_add_self hsumB) ENNReal.ofReal_lt_top
    have hle : (eLpNorm (rhoOf (h t)) 1 (volume.restrict I.geom.cell)
        + eLpNorm (rhoOf (h t)) 256 (volume.restrict I.geom.cell)).toReal ≤ max (Cr * Bd) 0 :=
      ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
        (le_trans hsumB (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have hK := (hkb (rhoOf (h t)) hρm hfin1 hfin256 x).2
    exact le_trans hK (mul_le_mul_of_nonneg_left hle hCk0)
  refine ⟨?_, Ck * max (Cr * Bd) 0, hbnd⟩
  have hsle : ∀ n : ℕ, (1 / 5 : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 / 4 := by
    intro n
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hspos : ∀ n : ℕ, (0 : ℝ) < (1 / 5 : ℝ) * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  have hs_tend : Tendsto (fun n : ℕ => (1 / 5 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 5 : ℝ)
    simpa using this
  have hα : (0 : ℝ) < 1 - 3 / (256 : ℝ) := by norm_num
  have hGc : Continuous (fun s : ℝ => max (Cr * Bd) 0 * (Cn * (2 * s) ^ (1 - 3 / (256 : ℝ)))) :=
    continuous_const.mul (continuous_const.mul
      ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hα.le)))
  have hgt : Tendsto (fun n : ℕ => max (Cr * Bd) 0 *
      (Cn * (2 * ((1 / 5 : ℝ) * (1 / ((n : ℝ) + 1)))) ^ (1 - 3 / (256 : ℝ)))) atTop (𝓝 0) := by
    have h1 := (hGc.tendsto 0).comp hs_tend
    have h0 : max (Cr * Bd) 0 * (Cn * (2 * (0 : ℝ)) ^ (1 - 3 / (256 : ℝ))) = 0 := by
      simp [Real.zero_rpow hα.ne']
    rw [h0] at h1
    exact h1
  have hunif : TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × Pos) => fieldCut I h ((1 / 5 : ℝ) * (1 / ((n : ℝ) + 1))) p.1 p.2)
      (fun p : ℝ × Pos => fieldOf I h p.1 p.2) atTop (Icc (0 : ℝ) T ×ˢ univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hgt.eventually (gt_mem_nhds hε)] with n hn
    intro p hp
    have hap := field_approx I hh hCr0 hrho hCn0 hnear (hspos n) (hsle n) hp.1 p.2
    exact lt_of_le_of_lt hap hn
  exact hunif.continuousOn (Eventually.of_forall fun n => fieldCut_joint I hh hw (hspos n)).frequently


/-- The kernel integral: `∫_a^b (t-s)^{-1/2} ds ≤ 2 (t-a)^{1/2}` for `a ≤ b ≤ t`. -/
theorem kernel_int_le {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) :
    ∫ s in a..b, (t - s) ^ (-(1 / 2 : ℝ)) ≤ 2 * (t - a) ^ (1 / 2 : ℝ) := by
  have h1 := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (a := a) (b := b) t
  have h2 : ∫ s in a..b, (t - s) ^ (-(1 / 2 : ℝ)) = ∫ x in t - b..t - a, x ^ (-(1 / 2 : ℝ)) := h1
  rw [h2, integral_rpow (Or.inl (by norm_num))]
  have hx : (0 : ℝ) ≤ t - b := by linarith
  have hy : (0 : ℝ) ≤ (t - b) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx _
  have e : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e]
  have e2 : ((t - a) ^ (1 / 2 : ℝ) - (t - b) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)
      = 2 * ((t - a) ^ (1 / 2 : ℝ) - (t - b) ^ (1 / 2 : ℝ)) := by ring
  rw [e2]
  linarith

/-- Near-part bound: `‖∫_c^t f‖ ≤ 2 Q (t-c)^{1/2}` when `|f(s)| ≤ Q (t-s)^{-1/2}` on `(c, t)`. -/
theorem near_bound {f : ℝ → ℝ} {c t Q : ℝ} (hc : 0 ≤ c) (hct : c ≤ t) (hQ : 0 ≤ Q)
    (hbd : ∀ s ∈ Ioo c t, ‖f s‖ ≤ Q * (t - s) ^ (-(1 / 2 : ℝ))) :
    ‖∫ s in c..t, f s‖ ≤ 2 * Q * (t - c) ^ (1 / 2 : ℝ) := by
  have hg : IntervalIntegrable (fun s => Q * (t - s) ^ (-(1 / 2 : ℝ))) volume c t := by
    have h2 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - c)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left t
    simp only [sub_zero, sub_sub_cancel] at h2
    have h' : IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ))) volume c t := ⟨h2.2, h2.1⟩
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - c)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left t
    exact h'.const_mul Q
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    rw [MeasureTheory.ae_iff]
    simp
  have h1 : ‖∫ s in c..t, f s‖ ≤ ∫ s in c..t, Q * (t - s) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hct ?_ hg
    filter_upwards [hae] with s hs hsI
    exact hbd s ⟨hsI.1, lt_of_le_of_ne hsI.2 hs⟩
  have h2 : ∫ s in c..t, Q * (t - s) ^ (-(1 / 2 : ℝ))
      = Q * ∫ s in c..t, (t - s) ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_const_mul _ _
  have h3 := kernel_int_le (a := c) (b := t) (t := t) hct le_rfl
  calc ‖∫ s in c..t, f s‖ ≤ Q * ∫ s in c..t, (t - s) ^ (-(1 / 2 : ℝ)) := h1.trans_eq h2
    _ ≤ Q * (2 * (t - c) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h3 hQ
    _ = 2 * Q * (t - c) ^ (1 / 2 : ℝ) := by ring

/-- **Continuity of a singular time-convolution.** For `f` with `|f(s,t)| ≤ Q (t-s)^{-1/2}`,
`t ↦ ∫_0^t f(s,t) ds` is continuous on `[0, T]`, by splitting off a window of length `ℓ`
before `t₀` (dominated convergence on the far part, the kernel bound on the near part). -/
theorem sing_kernel_cont {f : ℝ → ℝ → ℝ} {T Q : ℝ} (hQ : 0 ≤ Q)
    (hint : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => f s t) volume 0 t)
    (hbd : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioo (0 : ℝ) t, ‖f s t‖ ≤ Q * (t - s) ^ (-(1 / 2 : ℝ)))
    (hcont : ∀ s ∈ Ioo (0 : ℝ) T, ∀ t0 ∈ Icc (0 : ℝ) T, s < t0 →
      ContinuousWithinAt (fun t => f s t) (Icc (0 : ℝ) T) t0) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s t) (Icc (0 : ℝ) T) := by
  intro t0 ht0
  show Tendsto (fun t => ∫ s in (0 : ℝ)..t, f s t) (𝓝[Icc (0 : ℝ) T] t0)
    (𝓝 (∫ s in (0 : ℝ)..t0, f s t0))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set δ : ℝ := ε / (16 * (Q + 1)) with hδdef
  have hδpos : 0 < δ := by positivity
  set ℓ : ℝ := δ ^ 2 with hℓdef
  have hℓpos : 0 < ℓ := by positivity
  set c : ℝ := max (t0 - ℓ) 0 with hcdef
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcl : t0 - ℓ ≤ c := le_max_left _ _
  have hct0 : c ≤ t0 := max_le (by linarith) ht0.1
  have hcpos : 0 < c → c ≤ t0 - ℓ := by
    intro hcp
    rcases le_total (t0 - ℓ) 0 with h | h
    · exfalso
      have : c = 0 := max_eq_right h
      linarith
    · exact max_le le_rfl h
  have hc_le : ∀ t ∈ Icc (0 : ℝ) T, dist t t0 < ℓ / 2 → c ≤ t := by
    intro t ht hd
    rw [Real.dist_eq] at hd
    have ha := (abs_lt.mp hd).1
    exact max_le (by linarith) ht.1
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) T] t0, dist t t0 < ℓ / 2 :=
    eventually_nhdsWithin_of_eventually_nhds
      (Metric.eventually_nhds_iff.mpr ⟨ℓ / 2, by positivity, fun y hy => hy⟩)
  -- far part: dominated convergence
  have hfar : Tendsto (fun t => ∫ s in (0 : ℝ)..c, f s t) (𝓝[Icc (0 : ℝ) T] t0)
      (𝓝 (∫ s in (0 : ℝ)..c, f s t0)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Q * (ℓ / 2) ^ (-(1 / 2 : ℝ))) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev, self_mem_nhdsWithin] with t ht_d ht_I
      have hct : c ≤ t := hc_le t ht_I ht_d
      rw [Set.uIoc_of_le hc0]
      have hI : IntegrableOn (fun s => f s t) (Ioc 0 t) volume := (hint t ht_I).1
      exact (hI.mono_set (Ioc_subset_Ioc_right hct)).aestronglyMeasurable
    · filter_upwards [hev, self_mem_nhdsWithin] with t ht_d ht_I
      refine Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le hc0] at hs
      have hcp : 0 < c := lt_of_lt_of_le hs.1 hs.2
      have hc' := hcpos hcp
      rw [Real.dist_eq] at ht_d
      have hab := abs_lt.mp ht_d
      have hts : ℓ / 2 ≤ t - s := by linarith [hs.2]
      have hs_t : s ∈ Ioo (0 : ℝ) t := ⟨hs.1, by linarith⟩
      have hpow : (t - s) ^ (-(1 / 2 : ℝ)) ≤ (ℓ / 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hts (by norm_num)
      exact (hbd t ht_I s hs_t).trans (mul_le_mul_of_nonneg_left hpow hQ)
    · refine Eventually.of_forall fun s => ?_
      intro hs
      rw [Set.uIoc_of_le hc0] at hs
      have hcp : 0 < c := lt_of_lt_of_le hs.1 hs.2
      have hs0 : s < t0 := lt_of_le_of_lt (hs.2.trans (hcpos hcp)) (by linarith)
      exact hcont s ⟨hs.1, by linarith [ht0.2]⟩ t0 ht0 hs0
  obtain ⟨δ1, hδ1, hfε⟩ := Metric.tendsto_nhdsWithin_nhds.mp hfar (ε / 3) (by positivity)
  refine ⟨min δ1 (ℓ / 2), lt_min hδ1 (by positivity), fun {t} ht hdt => ?_⟩
  have hdt1 : dist t t0 < δ1 := lt_of_lt_of_le hdt (min_le_left _ _)
  have hdt2 : dist t t0 < ℓ / 2 := lt_of_lt_of_le hdt (min_le_right _ _)
  have hct : c ≤ t := hc_le t ht hdt2
  have hfarε := hfε ht hdt1
  have hi_t : IntervalIntegrable (fun s => f s t) volume 0 t := hint t ht
  have hi_t0 : IntervalIntegrable (fun s => f s t0) volume 0 t0 := hint t0 ht0
  have hi_c : IntervalIntegrable (fun s => f s t) volume 0 c :=
    hi_t.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hc0, hct⟩)))
  have hi_ct : IntervalIntegrable (fun s => f s t) volume c t :=
    hi_t.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hc0, hct⟩))
      Set.right_mem_uIcc)
  have hi_c0 : IntervalIntegrable (fun s => f s t0) volume 0 c :=
    hi_t0.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hc0, hct0⟩)))
  have hi_c0t : IntervalIntegrable (fun s => f s t0) volume c t0 :=
    hi_t0.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hc0, hct0⟩))
      Set.right_mem_uIcc)
  have hsplit_t : ∫ s in (0 : ℝ)..t, f s t
      = (∫ s in (0 : ℝ)..c, f s t) + ∫ s in c..t, f s t :=
    (intervalIntegral.integral_add_adjacent_intervals hi_c hi_ct).symm
  have hsplit_0 : ∫ s in (0 : ℝ)..t0, f s t0
      = (∫ s in (0 : ℝ)..c, f s t0) + ∫ s in c..t0, f s t0 :=
    (intervalIntegral.integral_add_adjacent_intervals hi_c0 hi_c0t).symm
  have hnear_t : ‖∫ s in c..t, f s t‖ ≤ 2 * Q * (t - c) ^ (1 / 2 : ℝ) :=
    near_bound hc0 hct hQ (fun s hs => hbd t ht s ⟨by linarith [hs.1], hs.2⟩)
  have hnear_0 : ‖∫ s in c..t0, f s t0‖ ≤ 2 * Q * (t0 - c) ^ (1 / 2 : ℝ) :=
    near_bound hc0 hct0 hQ (fun s hs => hbd t0 ht0 s ⟨by linarith [hs.1], hs.2⟩)
  -- square-root bounds for the near windows
  have hA : (t - c) ^ (1 / 2 : ℝ) ≤ 2 * δ := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (t - c) ≤ Real.sqrt ((2 * δ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [abs_lt.mp (by rw [Real.dist_eq] at hdt2; exact hdt2)])
      _ = 2 * δ := Real.sqrt_sq (by positivity)
  have hB : (t0 - c) ^ (1 / 2 : ℝ) ≤ δ := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (t0 - c) ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = δ := Real.sqrt_sq hδpos.le
  have hQδ : (Q + 1) * δ = ε / 16 := by
    rw [hδdef]
    field_simp
  have hQδ' : Q * δ ≤ ε / 16 := by
    have : Q * δ ≤ (Q + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
    linarith
  have h4 : 2 * Q * (t - c) ^ (1 / 2 : ℝ) ≤ 4 * (Q * δ) := by
    have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * Q)
    nlinarith
  have h2 : 2 * Q * (t0 - c) ^ (1 / 2 : ℝ) ≤ 2 * (Q * δ) := by
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * Q)
    nlinarith
  have hfarε' : ‖(∫ s in (0 : ℝ)..c, f s t) - ∫ s in (0 : ℝ)..c, f s t0‖ < ε / 3 := by
    simpa [Real.norm_eq_abs, Real.dist_eq, dist_eq_norm] using hfarε
  show dist (∫ s in (0 : ℝ)..t, f s t) (∫ s in (0 : ℝ)..t0, f s t0) < ε
  rw [dist_eq_norm, hsplit_t, hsplit_0]
  have e : ((∫ s in (0 : ℝ)..c, f s t) + (∫ s in c..t, f s t))
      - ((∫ s in (0 : ℝ)..c, f s t0) + (∫ s in c..t0, f s t0))
      = ((∫ s in (0 : ℝ)..c, f s t) - (∫ s in (0 : ℝ)..c, f s t0))
        + (∫ s in c..t, f s t) - (∫ s in c..t0, f s t0) := by abel
  rw [e]
  have htri : ‖((∫ s in (0 : ℝ)..c, f s t) - (∫ s in (0 : ℝ)..c, f s t0))
        + (∫ s in c..t, f s t) - (∫ s in c..t0, f s t0)‖
      ≤ ‖(∫ s in (0 : ℝ)..c, f s t) - (∫ s in (0 : ℝ)..c, f s t0)‖
        + ‖∫ s in c..t, f s t‖ + ‖∫ s in c..t0, f s t0‖ := by
    have h1 := norm_sub_le (((∫ s in (0 : ℝ)..c, f s t) - (∫ s in (0 : ℝ)..c, f s t0))
        + (∫ s in c..t, f s t)) (∫ s in c..t0, f s t0)
    have h2' := norm_add_le ((∫ s in (0 : ℝ)..c, f s t) - (∫ s in (0 : ℝ)..c, f s t0))
        (∫ s in c..t, f s t)
    linarith
  linarith

/-- Pointwise bound `|P_τ g| ≤ C0` for `τ ≥ 0` when `|g| ≤ C0`. -/
theorem abs_Pfree_le {σ : ℝ} (hσ : 0 < σ) {g : Phase → ℝ} {C0 : ℝ}
    (hC0 : ∀ z, |g z| ≤ C0) {τ : ℝ} (hτ : 0 ≤ τ) (z : Phase) : |Pfree σ τ g z| ≤ C0 := by
  rcases hτ.eq_or_lt with h0 | hpos
  · subst h0
    simp only [Pfree, lt_irrefl, if_false]
    exact hC0 z
  · unfold Pfree
    rw [if_pos hpos, ← Real.norm_eq_abs]
    have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
    calc ‖∫ q, gam σ τ q * g (z.1 + τ • z.2 + q.1, z.2 + q.2)‖
        ≤ ∫ q, gam σ τ q * C0 := by
          refine norm_integral_le_of_norm_le ((gam_integrable_gen hσ hpos).mul_const C0) ?_
          refine Eventually.of_forall fun q => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gam_nonneg σ τ hσ hpos q)]
          exact mul_le_mul_of_nonneg_left (hC0 _) (gam_nonneg σ τ hσ hpos q)
      _ = C0 := by
          rw [integral_mul_const, gam_integral σ τ hσ hpos, one_mul]

/-- Continuity of `z ↦ P_τ g z` for bounded continuous `g`, `τ ≥ 0`. -/
theorem Pfree_cont_phase {σ : ℝ} (hσ : 0 < σ) {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ}
    (hC0 : ∀ z, |g z| ≤ C0) {τ : ℝ} (hτ : 0 ≤ τ) : Continuous fun z : Phase => Pfree σ τ g z := by
  rcases hτ.eq_or_lt with h0 | hpos
  · subst h0
    simp only [Pfree, lt_irrefl, if_false]
    exact hg
  · have e : (fun z : Phase => Pfree σ τ g z)
        = fun z : Phase => ∫ q : Pos × Pos, gam σ τ q * g (z.1 + τ • z.2 + q.1, z.2 + q.2) := by
      funext z
      unfold Pfree
      rw [if_pos hpos]
    rw [e]
    refine continuous_of_dominated (bound := fun q : Pos × Pos => gam σ τ q * C0) ?_ ?_
      ((gam_integrable_gen hσ hpos).mul_const C0) ?_
    · intro z
      have hm : Measurable (fun q : Pos × Pos => g (z.1 + τ • z.2 + q.1, z.2 + q.2)) :=
        hg.measurable.comp (by fun_prop)
      exact ((gam_measurable σ τ).mul hm).aestronglyMeasurable
    · intro z
      refine Eventually.of_forall fun q => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gam_nonneg σ τ hσ hpos q)]
      exact mul_le_mul_of_nonneg_left (hC0 _) (gam_nonneg σ τ hσ hpos q)
    · refine Eventually.of_forall fun q => ?_
      exact continuous_const.mul (hg.comp (by fun_prop))

/-- The gradient of `v ↦ P_τ g (z.1, v)` at `z.2` is continuous in `z` for `τ > 0`. -/
theorem grad_cont {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {g : Phase → ℝ} (hg : Continuous g)
    {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0) :
    Continuous fun z : Phase => gradient (fun v => Pfree σ τ g (z.1, v)) z.2 := by
  have e : (fun z : Phase => gradient (fun v => Pfree σ τ g (z.1, v)) z.2)
      = fun z : Phase => -∫ q : Pos × Pos, g (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q := by
    funext z
    exact (Pfree_hasGradientAt σ τ hσ hτ hg.measurable hC0 z.1 z.2).gradient
  rw [e]
  refine Continuous.neg (continuous_of_dominated (bound := fun q : Pos × Pos => C0 * ‖gamD σ τ q‖)
    ?_ ?_ ((gamD_norm_integrable hσ hτ).const_mul C0) ?_)
  · intro z
    have hm : Measurable (fun q : Pos × Pos => g (z.1 + τ • z.2 + q.1, z.2 + q.2)) :=
      hg.measurable.comp (by fun_prop)
    exact (hm.smul (gamD_measurable σ τ)).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun q => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC0 _) (norm_nonneg _)
  · refine Eventually.of_forall fun q => ?_
    exact (hg.comp (by fun_prop)).smul continuous_const

/-- Identity for the free part: `∫ S_t f_in · g = ∫ f_in · P_t g` for `t ≥ 0`. -/
theorem Sfree_identity (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    {fIn : Phase → ℝ} (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB G fIn < ⊤)
    {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∫ z in G.domain, Sfree σ t fIn z * g z = ∫ z in G.domain, fIn z * Pfree σ t g z := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    simp [Sfree, Pfree]
  · have hfin' : ∫⁻ z in G.domain, ‖fIn z‖ₑ < ⊤ :=
      lt_of_le_of_lt (lintegral_enorm_le_normB G hf) hfin
    exact Sfree_pairing G hσ hpos hf hper hfin' hg.measurable hC0 hgper

/-- Continuity in time of the free part `t ↦ ∫ f_in · P_t g`. -/
theorem A_cont (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {T : ℝ}
    {fIn : Phase → ℝ} (hf : Measurable fIn) (hfin : normB G fIn < ⊤)
    {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0) :
    ContinuousOn (fun t => ∫ z in G.domain, fIn z * Pfree σ t g z) (Icc (0 : ℝ) T) := by
  have hfi : Integrable fIn (volume.restrict G.domain) := integrable_of_normB_lt G hf hfin
  refine continuousOn_of_dominated (bound := fun z => ‖fIn z‖ * C0) ?_ ?_ (hfi.norm.mul_const C0) ?_
  · intro t ht
    exact (hf.mul (Pfree_cont_phase hσ hg hC0 ht.1).measurable).aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun z => ?_
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_Pfree_le hσ hC0 ht.1 z) (abs_nonneg _)
  · refine Eventually.of_forall fun z => ?_
    exact (continuousOn_const.mul ((Pfree_time_continuous hσ hg hC0 z).1.mono
      (fun t ht => ht.1)))

/-- The `normB` controls the lintegral of the norm, for a general normed-space valued function. -/
theorem lintegral_enorm_le_normB_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : Geometry) {F : Phase → E} (hF : Measurable F) :
    ∫⁻ z in G.domain, ‖F z‖ₑ ≤ normB G F := by
  unfold normB
  rw [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable]
  exact le_self_add

/-- Integrability of the norm on the domain, from a finite `normB`. -/
theorem integrable_norm_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : Geometry) {F : Phase → E} (hF : Measurable F) (hfin : normB G F < ⊤) :
    Integrable (fun z => ‖F z‖) (volume.restrict G.domain) := by
  have hlt : ∫⁻ z in G.domain, ‖F z‖ₑ < ⊤ := lt_of_le_of_lt (lintegral_enorm_le_normB_gen G hF) hfin
  have hFi : Integrable F (volume.restrict G.domain) := ⟨hF.aestronglyMeasurable, hlt⟩
  exact (integrable_norm_iff hF.aestronglyMeasurable).mpr hFi

/-- `∫ ‖F‖ ≤ max B 0` when `normB F ≤ B`. -/
theorem int_norm_le_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : Geometry) {F : Phase → E} (hF : Measurable F) {B : ℝ}
    (hB : normB G F ≤ ENNReal.ofReal B) :
    ∫ z in G.domain, ‖F z‖ ≤ max B 0 := by
  have h1 : ∫⁻ z in G.domain, ‖F z‖ₑ ≤ ENNReal.ofReal (max B 0) :=
    (lintegral_enorm_le_normB_gen G hF).trans (hB.trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)))
  rw [integral_norm_eq_lintegral_eNorm hF.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right B 0) h1

/-- Measurability of `z ↦ S_τ F z` for a measurable `F`. -/
theorem measurable_SdivV_fix (σ τ : ℝ) {F : Phase → Pos} (hF : Measurable F) :
    Measurable fun z : Phase => SdivV σ τ F z := by
  have hF' : Measurable fun p : ℝ × Phase => (fun (_ : ℝ) (w : Phase) => F w) p.1 p.2 :=
    hF.comp measurable_snd
  have h := (measurable_SdivV_t (F := fun (_ : ℝ) (w : Phase) => F w) σ τ hF').comp
    (measurable_const.prodMk measurable_id : Measurable fun z : Phase => ((0 : ℝ), z))
  have h2 : Measurable fun z : Phase => SdivV σ (τ - (0 : ℝ)) (fun w => F w) z := h
  rw [sub_zero] at h2
  exact h2

/-- The gradient pairing `∫_Ω ⟨F(z), ∇_v P_τ g (z)⟩`, the kernel of the Duhamel time integral. -/
noncomputable def Psi (G : Geometry) (σ : ℝ) (g : Phase → ℝ) (F : Phase → Pos) (τ : ℝ) : ℝ :=
  ∫ z in G.domain, inner ℝ (F z) (gradient (fun v => Pfree σ τ g (z.1, v)) z.2)

/-- Uniform bound `|Psi| ≤ max B 0 · C τ^{-1/2} C0` from the gradient bound. -/
theorem Psi_bound (G : Geometry) {σ : ℝ} {C : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    {F : Phase → Pos} (hF : Measurable F) {B : ℝ} (hB : normB G F ≤ ENNReal.ofReal B)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    |Psi G σ g F τ| ≤ max B 0 * (C * τ ^ (-(1 / 2 : ℝ)) * C0) := by
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
  have hK : 0 ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0 :=
    mul_nonneg (mul_nonneg hCnn (Real.rpow_nonneg hτ.1.le _)) hC0nn
  have hfin : normB G F < ⊤ := lt_of_le_of_lt hB ENNReal.ofReal_lt_top
  unfold Psi
  rw [← Real.norm_eq_abs]
  calc ‖∫ z in G.domain, inner ℝ (F z) (gradient (fun v => Pfree σ τ g (z.1, v)) z.2)‖
      ≤ ∫ z in G.domain, ‖F z‖ * (C * τ ^ (-(1 / 2 : ℝ)) * C0) := by
        refine norm_integral_le_of_norm_le ((integrable_norm_gen G hF hfin).mul_const _) ?_
        refine Eventually.of_forall fun z => ?_
        obtain ⟨g', hgrad, hg'⟩ := hC τ hτ g C0 hg hC0 z
        rw [hgrad.gradient]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hg' (norm_nonneg _))
    _ = (∫ z in G.domain, ‖F z‖) * (C * τ ^ (-(1 / 2 : ℝ)) * C0) := integral_mul_const _ _
    _ ≤ max B 0 * (C * τ ^ (-(1 / 2 : ℝ)) * C0) :=
        mul_le_mul_of_nonneg_right (int_norm_le_gen G hF hB) hK

/-- Continuity in time of `t ↦ Psi (t - s)` within `[0, T]` at `t0 > s`, for `T ≤ 1`. -/
theorem Psi_cont_time (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {C : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    {F : Phase → Pos} (hF : Measurable F) {B : ℝ} (hB : normB G F ≤ ENNReal.ofReal B)
    {s T : ℝ} (hs0 : 0 ≤ s) (hT : T ≤ 1) {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) T) (hst : s < t0) :
    ContinuousWithinAt (fun t => Psi G σ g F (t - s)) (Icc (0 : ℝ) T) t0 := by
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
  have hfin : normB G F < ⊤ := lt_of_le_of_lt hB ENNReal.ofReal_lt_top
  set δ : ℝ := (t0 - s) / 2 with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; linarith
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) T] t0, s + δ < t :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by rw [hδdef]; linarith))
  show Tendsto (fun t => Psi G σ g F (t - s)) (𝓝[Icc (0 : ℝ) T] t0) (𝓝 (Psi G σ g F (t0 - s)))
  unfold Psi
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖F z‖ * (C * δ ^ (-(1 / 2 : ℝ)) * C0)) ?_ ?_ ?_ ?_
  · filter_upwards [hev, self_mem_nhdsWithin] with t ht hI
    have hτ : 0 < t - s := by linarith
    exact (hF.inner (grad_cont hσ hτ hg hC0).measurable).aestronglyMeasurable
  · filter_upwards [hev, self_mem_nhdsWithin] with t ht hI
    have hτ : 0 < t - s := by linarith
    have hτ1 : t - s ≤ 1 := by linarith [hI.2, hI.1]
    refine Eventually.of_forall fun z => ?_
    obtain ⟨g', hgrad, hg'⟩ := hC (t - s) ⟨hτ, hτ1⟩ g C0 hg.measurable hC0 z
    rw [hgrad.gradient]
    have hpow : (t - s) ^ (-(1 / 2 : ℝ)) ≤ δ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hδpos (by linarith) (by norm_num)
    have hkey : C * (t - s) ^ (-(1 / 2 : ℝ)) * C0 ≤ C * δ ^ (-(1 / 2 : ℝ)) * C0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCnn) hC0nn
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hg'.trans hkey) (norm_nonneg _))
  · exact (integrable_norm_gen G hF hfin).mul_const _
  · have hpos0 : 0 < t0 - s := by linarith
    refine Eventually.of_forall fun z => ?_
    have hcont := ((Pfree_time_continuous hσ hg hC0 z).2.continuousAt (Ioi_mem_nhds hpos0))
    have hlim : Tendsto (fun t => gradient (fun v => Pfree σ (t - s) g (z.1, v)) z.2) (𝓝 t0)
        (𝓝 (gradient (fun v => Pfree σ (t0 - s) g (z.1, v)) z.2)) :=
      hcont.tendsto.comp (((continuous_id.sub continuous_const).continuousAt (x := t0)).tendsto)
    exact (tendsto_const_nhds.inner (hlim.mono_left nhdsWithin_le_nhds))

/-- Joint measurability of `(s, z) ↦ S_{t-s}(F_s)(z) · g(z)`. -/
theorem Sdiv_joint_meas (σ t : ℝ) {F : ℝ → Phase → Pos} (hF : Measurable fun p : ℝ × Phase => F p.1 p.2)
    {g : Phase → ℝ} (hg : Measurable g) :
    Measurable fun p : ℝ × Phase => SdivV σ (t - p.1) (F p.1) p.2 * g p.2 :=
  (measurable_SdivV_t σ t hF).mul (hg.comp measurable_snd)

/-- Measurability in `s` of the `z`-integral `∫_Ω S_{t-s}(F_s) g`. -/
theorem Sdiv_slice_meas (G : Geometry) (σ t : ℝ) {F : ℝ → Phase → Pos}
    (hF : Measurable fun p : ℝ × Phase => F p.1 p.2) {g : Phase → ℝ} (hg : Measurable g) :
    Measurable fun s : ℝ => ∫ z in G.domain, SdivV σ (t - s) (F s) z * g z := by
  have h := (Sdiv_joint_meas σ t hF hg).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Phase).restrict G.domain)
  exact h.measurable

/-- For fixed `τ ∈ [0,1]` the function `S_τ F · g` is integrable on `Ω`, with the bound
`∫_Ω |S_τ F · g| ≤ C τ^{-1/2} max(B,0) C0`. -/
theorem Phi_fix (G : Geometry) {σ : ℝ} {C : ℝ} (hCnn : 0 ≤ C)
    (hCs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (C * τ ^ (-(1 / 2 : ℝ))) * normB G g)
    {F : Phase → Pos} (hF : Measurable F)
    (hFper : ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z)
    {B : ℝ} (hB : normB G F ≤ ENNReal.ofReal B)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z => SdivV σ τ F z * g z) (volume.restrict G.domain) ∧
      ∫ z in G.domain, ‖SdivV σ τ F z * g z‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * max B 0 * C0 := by
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
  have hcoef : 0 ≤ C * τ ^ (-(1 / 2 : ℝ)) := mul_nonneg hCnn (Real.rpow_nonneg hτ.1 _)
  have hSB : normB G (SdivV σ τ F) ≤ ENNReal.ofReal (C * τ ^ (-(1 / 2 : ℝ)) * B) := by
    refine (hCs τ hτ F hF hFper).trans ?_
    rw [ENNReal.ofReal_mul hcoef]
    gcongr
  have hfin : normB G (SdivV σ τ F) < ⊤ := lt_of_le_of_lt hSB ENNReal.ofReal_lt_top
  have hSm : Measurable fun z => SdivV σ τ F z := measurable_SdivV_fix σ τ hF
  have hint : Integrable (fun z => ‖SdivV σ τ F z‖) (volume.restrict G.domain) :=
    integrable_norm_gen G hSm hfin
  have hΦ : Integrable (fun z => SdivV σ τ F z * g z) (volume.restrict G.domain) := by
    refine Integrable.mono' (hint.mul_const C0) (hSm.mul hg).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC0 z) (abs_nonneg _)
  refine ⟨hΦ, ?_⟩
  have hmaxB : max (C * τ ^ (-(1 / 2 : ℝ)) * B) 0 ≤ C * τ ^ (-(1 / 2 : ℝ)) * max B 0 :=
    max_le (mul_le_mul_of_nonneg_left (le_max_left B 0) hcoef) (mul_nonneg hcoef (le_max_right _ _))
  calc ∫ z in G.domain, ‖SdivV σ τ F z * g z‖ ≤ ∫ z in G.domain, ‖SdivV σ τ F z‖ * C0 :=
        integral_mono hΦ.norm (hint.mul_const C0) (fun z => by
          simp only [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC0 z) (abs_nonneg _))
    _ = (∫ z in G.domain, ‖SdivV σ τ F z‖) * C0 := integral_mul_const _ _
    _ ≤ max (C * τ ^ (-(1 / 2 : ℝ)) * B) 0 * C0 :=
        mul_le_mul_of_nonneg_right (int_norm_le_gen G hSm hSB) hC0nn
    _ ≤ C * τ ^ (-(1 / 2 : ℝ)) * max B 0 * C0 :=
        mul_le_mul_of_nonneg_right hmaxB hC0nn

set_option maxHeartbeats 1000000 in
/-- Joint integrability of `(z, s) ↦ S_{t-s}(F_s)(z) · g(z)` on `Ω × (0, t]`. -/
theorem Phi_joint_integrable (G : Geometry) {σ : ℝ} {C : ℝ} (hCnn : 0 ≤ C)
    (hCs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (C * τ ^ (-(1 / 2 : ℝ))) * normB G g)
    {F : ℝ → Phase → Pos} (hFm : Measurable fun p : ℝ × Phase => F p.1 p.2)
    (hFper : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase, F s (z.1 + y, z.2) = F s z)
    {T : ℝ} (hT : T ≤ 1) {B : ℝ} (hFB : ∀ s ∈ Icc (0 : ℝ) T, normB G (F s) ≤ ENNReal.ofReal B)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Integrable (fun p : Phase × ℝ => SdivV σ (t - p.2) (F p.2) p.1 * g p.1)
      ((volume.restrict G.domain).prod (volume.restrict (Ioc (0 : ℝ) t))) := by
  have hC0nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
  have hmeas : Measurable fun p : Phase × ℝ => SdivV σ (t - p.2) (F p.2) p.1 * g p.1 := by
    have h := (Sdiv_joint_meas σ t hFm hg).comp (measurable_swap (α := Phase) (β := ℝ))
    exact h
  -- the `z`-integrability and the bound for each slice `s ∈ (0, t]`
  have hslice : ∀ s ∈ Ioc (0 : ℝ) t, Integrable (fun z => SdivV σ (t - s) (F s) z * g z)
      (volume.restrict G.domain) ∧
      ∫ z in G.domain, ‖SdivV σ (t - s) (F s) z * g z‖ ≤
        C * (t - s) ^ (-(1 / 2 : ℝ)) * max B 0 * C0 := by
    intro s hs
    have hτ : t - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    exact Phi_fix G hCnn hCs (measurable_slice_of (f := fun p : ℝ × Phase => F p.1 p.2) hFm s)
      (hFper s) (hFB s ⟨hs.1.le, by linarith [hs.2, ht.2]⟩)
      hg hC0 hτ
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hslice s hs).1
  · -- the outer `s`-integral of the norm is bounded by a multiple of `(t-s)^{-1/2}`
    have hbdint : IntegrableOn (fun s : ℝ => (C * max B 0 * C0) * (t - s) ^ (-(1 / 2 : ℝ)))
        (Ioc (0 : ℝ) t) := by
      have hr : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
        have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left t
        simp only [sub_zero, sub_self] at h
        exact ⟨h.2, h.1⟩
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hr).const_mul _
    refine Integrable.mono' hbdint ?_ ?_
    · exact ((Sdiv_joint_meas σ t hFm hg).norm).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure Phase).restrict G.domain) |>.measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h := (hslice s hs).2
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      calc _ ≤ C * (t - s) ^ (-(1 / 2 : ℝ)) * max B 0 * C0 := h
        _ = (C * max B 0 * C0) * (t - s) ^ (-(1 / 2 : ℝ)) := by ring

/-- Fubini for the Duhamel integral term:
`∫_Ω (∫_0^t S_{t-s}(F_s)) g = ∫_0^t ∫_Ω S_{t-s}(F_s) g`. -/
theorem I_swap (G : Geometry) {σ : ℝ} {C : ℝ} (hCnn : 0 ≤ C)
    (hCs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (C * τ ^ (-(1 / 2 : ℝ))) * normB G g)
    {F : ℝ → Phase → Pos} (hFm : Measurable fun p : ℝ × Phase => F p.1 p.2)
    (hFper : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase, F s (z.1 + y, z.2) = F s z)
    {T : ℝ} (hT : T ≤ 1) {B : ℝ} (hFB : ∀ s ∈ Icc (0 : ℝ) T, normB G (F s) ≤ ENNReal.ofReal B)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (Integrable (fun z => (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F s) z) * g z)
      (volume.restrict G.domain)) ∧
    ∫ z in G.domain, (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F s) z) * g z
      = ∫ s in (0 : ℝ)..t, ∫ z in G.domain, SdivV σ (t - s) (F s) z * g z := by
  have ht0 : 0 ≤ t := ht.1
  have hJ := Phi_joint_integrable G hCnn hCs hFm hFper hT hFB hg hC0 ht
  have hI : ∀ z : Phase, (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F s) z) * g z
      = ∫ s in Ioc (0 : ℝ) t, SdivV σ (t - s) (F s) z * g z := by
    intro z
    rw [intervalIntegral.integral_of_le ht0, ← integral_mul_const]
  refine ⟨?_, ?_⟩
  · have h1 := hJ.integral_prod_left
    exact h1.congr (Eventually.of_forall fun z => (hI z).symm)
  · simp only [hI]
    rw [integral_integral_swap hJ, intervalIntegral.integral_of_le ht0]

/-- Bounded-multiplier integrability for real-valued functions. -/
theorem integrable_mul_bdd_real {μ : Measure Phase} {f g : Phase → ℝ} (hf : Integrable f μ)
    (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0) :
    Integrable (fun z => f z * g z) μ := by
  refine Integrable.mono' (hf.norm.mul_const C0)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC0 z) (abs_nonneg _)

/-- The pairing identity `∫_Ω S_τ F · g = -Psi(F, τ)` for `τ > 0`. -/
theorem Sdiv_pairing_Psi (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {F : Phase → Pos} (hF : Measurable F)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z) (hfin : normB G F < ⊤)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) {τ : ℝ} (hτ : 0 < τ) :
    ∫ z in G.domain, SdivV σ τ F z * g z = -Psi G σ g F τ := by
  unfold Psi
  exact SdivV_pairing G hσ hτ hF hper (lt_of_le_of_lt (lintegral_enorm_le_normB_gen G hF) hfin)
    hg hC0 hgper

/-- Kernel bound `‖Psi(F_s, t-s)‖ ≤ Q (t-s)^{-1/2}` for `0 < s < t ≤ T ≤ 1`. -/
theorem Psi_kernel_bound (G : Geometry) {σ : ℝ} {C : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    {F : ℝ → Phase → Pos} (hFm : Measurable fun p : ℝ × Phase => F p.1 p.2)
    {T : ℝ} (hT : T ≤ 1) {B : ℝ} (hFB : ∀ s ∈ Icc (0 : ℝ) T, normB G (F s) ≤ ENNReal.ofReal B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) t) :
    ‖Psi G σ g (F s) (t - s)‖ ≤ max B 0 * (C * C0) * (t - s) ^ (-(1 / 2 : ℝ)) := by
  have hτ : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hsub : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
  have hFs : Measurable (F s) := measurable_slice_of (f := fun p : ℝ × Phase => F p.1 p.2) hFm s
  have h := Psi_bound G hCnn hC hg hC0 hFs (hFB s hsub) hτ
  rw [Real.norm_eq_abs]
  calc |Psi G σ g (F s) (t - s)| ≤ max B 0 * (C * (t - s) ^ (-(1 / 2 : ℝ)) * C0) := h
    _ = max B 0 * (C * C0) * (t - s) ^ (-(1 / 2 : ℝ)) := by ring

/-- Interval integrability of `s ↦ Psi(F_s, t - s)` on `[0, t]`. -/
theorem Psi_interval_integrable (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {C : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z)
    {F : ℝ → Phase → Pos} (hFm : Measurable fun p : ℝ × Phase => F p.1 p.2)
    (hFper : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase, F s (z.1 + y, z.2) = F s z)
    {T : ℝ} (hT : T ≤ 1) {B : ℝ} (hFB : ∀ s ∈ Icc (0 : ℝ) T, normB G (F s) ≤ ENNReal.ofReal B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => Psi G σ g (F s) (t - s)) volume 0 t := by
  have ht0 : 0 ≤ t := ht.1
  have hr : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left t
    simp only [sub_zero, sub_self] at h
    exact ⟨h.2, h.1⟩
  have hbdInt : IntegrableOn (fun s : ℝ => (max B 0 * (C * C0)) * (t - s) ^ (-(1 / 2 : ℝ)))
      (Ioc (0 : ℝ) t) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hr).const_mul _
  have hae_t : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    rw [MeasureTheory.ae_iff]
    simp
  have hmeas : AEStronglyMeasurable (fun s => Psi G σ g (F s) (t - s))
      (volume.restrict (Ioc (0 : ℝ) t)) := by
    refine ((Sdiv_slice_meas G σ t hFm hg).neg.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_t] with s hs hst
    have hFs : Measurable (F s) := measurable_slice_of (f := fun p : ℝ × Phase => F p.1 p.2) hFm s
    have hfin : normB G (F s) < ⊤ :=
      lt_of_le_of_lt (hFB s ⟨hs.1.le, by linarith [hs.2, ht.2]⟩) ENNReal.ofReal_lt_top
    show -(∫ z in G.domain, SdivV σ (t - s) (F s) z * g z) = Psi G σ g (F s) (t - s)
    rw [Sdiv_pairing_Psi G hσ hFs (hFper s) hfin hg hC0 hgper (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)),
      neg_neg]
  have hintOn : IntegrableOn (fun s => Psi G σ g (F s) (t - s)) (Ioc (0 : ℝ) t) := by
    refine Integrable.mono' hbdInt hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_t] with s hs hst
    exact Psi_kernel_bound G hCnn hC hg hC0 hFm hT hFB ht ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  exact hintOn

/-- Measurability of `w ↦ E_s(w.1)` for each `s`. -/
theorem measurable_E_slice {E : ℝ → Pos → Pos} (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (s : ℝ) : Measurable fun w : Phase => E s w.1 :=
  (hE.comp (measurable_const.prodMk measurable_id : Measurable fun w : Pos => ((s : ℝ), w))).comp
    measurable_fst

/-- The Duhamel identity for the weak form: `∫_Ω h_t g = ∫_Ω f_in P_t g + ∫_0^t Psi(F_s, t-s) ds`. -/
theorem duhamel_identity (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {E : ℝ → Pos → Pos} (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) {fIn : Phase → ℝ} (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) (hfin : normB G fIn < ⊤)
    {h : ℝ → Phase → ℝ} {Bd : ℝ} (hh : BSolution G T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h t z = duhamel σ fIn E h t z)
    {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z)
    {C Cs : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    (hCsnn : 0 ≤ Cs)
    (hCs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (Cs * τ ^ (-(1 / 2 : ℝ))) * normB G g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ z in G.domain, h t z * g z
      = (∫ z in G.domain, fIn z * Pfree σ t g z)
        + ∫ s in (0 : ℝ)..t, Psi G σ g (fun w => h s w • E s w.1) (t - s) := by
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hT1 : T ≤ 1 := hT.2
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT.1.le⟩ 0)
  have hFm : Measurable fun p : ℝ × Phase => (fun s w => h s w • E s w.1) p.1 p.2 :=
    hh.meas.smul (measurable_field_fst hE)
  have hFs_meas : ∀ s : ℝ, Measurable fun w : Phase => h s w • E s w.1 := fun s =>
    (measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas s).smul
      (measurable_E_slice hE s)
  have hFper : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase,
      (fun w => h s w • E s w.1) (z.1 + y, z.2) = (fun w => h s w • E s w.1) z := by
    intro s y hy z
    show h s (z.1 + y, z.2) • E s (z.1 + y) = h s z • E s z.1
    rw [hh.periodic s y hy z, hEper s y hy z.1]
  have hFB : ∀ s ∈ Icc (0 : ℝ) T, normB G (fun w => h s w • E s w.1) ≤ ENNReal.ofReal (M * Bd) := by
    intro s hs
    have hhs : Measurable (h s) := measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas s
    have hcM : ∀ w : Phase, ‖E s w.1‖ ≤ M := fun w => hM s hs w.1
    have hb := hh.bound s hs
    refine (normB_smul_le G hhs (measurable_E_slice hE s) hM0 hcM).trans ?_
    rw [ENNReal.ofReal_mul hM0]
    gcongr
  have hhm : Measurable (h t) := measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas t
  have hhfin : normB G (h t) < ⊤ := lt_of_le_of_lt (hh.bound t ht) ENNReal.ofReal_lt_top
  have hhi : Integrable (h t) (volume.restrict G.domain) := integrable_of_normB_lt G hhm hhfin
  have hI := I_swap G hCsnn hCs hFm hFper hT1 hFB hg.measurable hC0 ht
  have hae : ∀ᵐ z ∂(volume.restrict G.domain),
      h t z * g z + (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z) * g z
        = Sfree σ t fIn z * g z := by
    filter_upwards [hdu t ht] with z hz
    unfold duhamel at hz
    rw [hz]
    ring
  have hsum : ∫ z in G.domain, Sfree σ t fIn z * g z
      = (∫ z in G.domain, h t z * g z)
        + ∫ z in G.domain, (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z) * g z := by
    rw [← integral_add (integrable_mul_bdd_real hhi hg.measurable hC0) hI.1]
    exact integral_congr_ae (hae.mono fun z hz => hz.symm)
  have hSfree := Sfree_identity G hσ ht0 hf hper hfin hg hC0 hgper
  have hK : ∫ s in (0 : ℝ)..t, ∫ z in G.domain, SdivV σ (t - s) (fun w => h s w • E s w.1) z * g z
      = -∫ s in (0 : ℝ)..t, Psi G σ g (fun w => h s w • E s w.1) (t - s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_t : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hae_t] with s hs hsI
    rw [Set.uIoc_of_le ht0] at hsI
    have hfin' : normB G (fun w => h s w • E s w.1) < ⊤ :=
      lt_of_le_of_lt (hFB s ⟨hsI.1.le, by linarith [hsI.2, htT]⟩) ENNReal.ofReal_lt_top
    exact Sdiv_pairing_Psi G hσ (hFs_meas s) (hFper s) hfin' hg.measurable hC0 hgper
      (sub_pos.mpr (lt_of_le_of_ne hsI.2 hs))
  have hIeq := hI.2
  linarith [hsum, hSfree, hIeq, hK]

/-- **Weak continuity in time** of a solution of the linear Duhamel equation. -/
theorem duhamel_weak_continuous (G : Geometry) {σ : ℝ} (hσ : 0 < σ) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {E : ℝ → Pos → Pos} (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖E t x‖ ≤ M) {fIn : Phase → ℝ} (hf : Measurable fIn)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z) (hfin : normB G fIn < ⊤)
    {h : ℝ → Phase → ℝ} {Bd : ℝ} (hh : BSolution G T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict G.domain), h t z = duhamel σ fIn E h t z)
    {g : Phase → ℝ} (hg : Continuous g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (hgper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ContinuousOn (fun t => ∫ z in G.domain, h t z * g z) (Icc (0 : ℝ) T) := by
  obtain ⟨C, hCnn, hC⟩ := Pfree_gradv_bound σ hσ
  obtain ⟨Cs, hCsnn, hCs⟩ := normB_SdivV_le' G σ hσ
  have hT1 : T ≤ 1 := hT.2
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT.1.le⟩ 0)
  have hFm : Measurable fun p : ℝ × Phase => (fun s w => h s w • E s w.1) p.1 p.2 :=
    hh.meas.smul (measurable_field_fst hE)
  have hFs_meas : ∀ s : ℝ, Measurable fun w : Phase => h s w • E s w.1 := fun s =>
    (measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas s).smul
      (measurable_E_slice hE s)
  have hFper : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase,
      (fun w => h s w • E s w.1) (z.1 + y, z.2) = (fun w => h s w • E s w.1) z := by
    intro s y hy z
    show h s (z.1 + y, z.2) • E s (z.1 + y) = h s z • E s z.1
    rw [hh.periodic s y hy z, hEper s y hy z.1]
  have hFB : ∀ s ∈ Icc (0 : ℝ) T, normB G (fun w => h s w • E s w.1) ≤ ENNReal.ofReal (M * Bd) := by
    intro s hs
    have hhs : Measurable (h s) := measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas s
    have hcM : ∀ w : Phase, ‖E s w.1‖ ≤ M := fun w => hM s hs w.1
    have hb := hh.bound s hs
    refine (normB_smul_le G hhs (measurable_E_slice hE s) hM0 hcM).trans ?_
    rw [ENNReal.ofReal_mul hM0]
    gcongr
  have hK : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, Psi G σ g (fun w => h s w • E s w.1) (t - s))
      (Icc (0 : ℝ) T) := by
    refine sing_kernel_cont (f := fun s t => Psi G σ g (fun w => h s w • E s w.1) (t - s))
      (Q := max (M * Bd) 0 * (C * C0)) ?_ ?_ ?_ ?_
    · exact mul_nonneg (le_max_right _ _) (mul_nonneg hCnn (le_trans (abs_nonneg _) (hC0 0)))
    · intro t ht
      exact Psi_interval_integrable G hσ hCnn hC hg.measurable hC0 hgper hFm hFper hT1 hFB ht
    · intro t ht s hs
      exact Psi_kernel_bound G hCnn hC hg.measurable hC0 hFm hT1 hFB ht hs
    · intro s hs t0 ht0 hst
      exact Psi_cont_time G hσ hCnn hC hg hC0 (hFs_meas s)
        (hFB s ⟨hs.1.le, by linarith [hs.2, ht0.2]⟩) hs.1.le hT1 ht0 hst
  have hA := A_cont G hσ (T := T) hf hfin hg hC0
  exact (hA.add hK).congr fun t ht =>
    duhamel_identity G hσ hT hE hEper hM hf hper hfin hh hdu hg hC0 hgper hCnn hC hCsnn hCs ht
end VPFPChaos
