module
public import ThermalChaos.Paths.Defs
public import ThermalChaos.Stop.Shared.Ball
public import ThermalChaos.Stop.Velocity.Gaussian
public import ThermalChaos.Setting.GeometryProofs
public import Mathlib.Probability.Moments.Variance

/-! Proof of the moment bounds for the encounter speed and count (`encounter_moments`, TeX L881 region).
Mean: `E ≤ C N b²` from the one-pair bound and the ball mass; variance: the pair-sum covariance
decomposition over the product law (disjoint pairs independent, shared labels bounded by the
triple law) giving `Var ≤ C (b + N b⁴)` after the factor `(N b)^{-2}`. Helpers carry the prefix `em_`.
Constants: `Mm`, `Q2`, `Q3` below are finite and independent of `b`, `N`, `ρ`. -/

@[expose] public section
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace ThermalChaos.PathsProofs

noncomputable def em_vmeas (β : ℝ) : Measure Pos :=
  volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v))

theorem em_maxwell_nonneg (β : ℝ) (hβ : 0 < β) (v : Pos) : 0 ≤ maxwell β v := by
  unfold maxwell; positivity

theorem em_maxwell_meas (β : ℝ) : Measurable (fun v : Pos => maxwell β v) := by
  unfold maxwell; fun_prop

theorem em_vmeas_prob (β : ℝ) (hβ : 0 < β) : IsProbabilityMeasure (em_vmeas β) :=
  StopProofs.maxwell_prob β hβ

theorem em_second_fin (β : ℝ) (hβ : 0 < β) :
    ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂em_vmeas β < ⊤ := by
  set c : ℝ := (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) with hc
  set c' : ℝ := ((β / 2) / (2 * Real.pi)) ^ (3 / 2 : ℝ) with hc'
  have hc0 : 0 < c := by positivity
  have hc'0 : 0 < c' := by positivity
  set K : ℝ := c / c' * (4 / β) with hK
  have hK0 : 0 ≤ K := by positivity
  have hkey : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-β * t / 2) ≤ (4 / β) * Real.exp (-β * t / 4) := by
    intro t ht
    set u := β * t / 4 with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 : u * Real.exp (-u) ≤ 1 := by
      have := Real.add_one_le_exp (-u)
      have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      have h3 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      nlinarith [Real.exp_pos (-u), Real.exp_pos u]
    have ht' : t = (4 / β) * u := by rw [hu]; field_simp
    have e1 : -β * t / 2 = -2 * u := by rw [hu]; ring
    have e2 : -β * t / 4 = -u := by rw [hu]; ring
    rw [e1, e2, ht']
    have : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
    rw [this]
    have hpos := Real.exp_pos (-u)
    calc 4 / β * u * (Real.exp (-u) * Real.exp (-u)) = (4 / β) * (u * Real.exp (-u)) * Real.exp (-u) := by ring
      _ ≤ (4 / β) * 1 * Real.exp (-u) := by
          apply mul_le_mul_of_nonneg_right _ hpos.le
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 / β * Real.exp (-u) := by ring
  have hpt : ∀ v : Pos, ENNReal.ofReal (‖v‖ ^ 2) * ENNReal.ofReal (maxwell β v)
      ≤ ENNReal.ofReal K * ENNReal.ofReal (maxwell (β / 2) v) := by
    intro v
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_mul hK0]
    apply ENNReal.ofReal_le_ofReal
    have hm : maxwell β v = c * Real.exp (-β * ‖v‖ ^ 2 / 2) := rfl
    have hm' : maxwell (β / 2) v = c' * Real.exp (-(β / 2) * ‖v‖ ^ 2 / 2) := rfl
    rw [hm, hm']
    have e3 : -(β / 2) * ‖v‖ ^ 2 / 2 = -β * ‖v‖ ^ 2 / 4 := by ring
    rw [e3]
    have hk := hkey (‖v‖ ^ 2) (by positivity)
    have : K * (c' * Real.exp (-β * ‖v‖ ^ 2 / 4)) = c * ((4 / β) * Real.exp (-β * ‖v‖ ^ 2 / 4)) := by
      rw [hK]; field_simp
    rw [this]
    have hsq : ‖v‖ ^ 2 * (c * Real.exp (-β * ‖v‖ ^ 2 / 2)) = c * (‖v‖ ^ 2 * Real.exp (-β * ‖v‖ ^ 2 / 2)) := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hk hc0.le
  have hprob := em_vmeas_prob (β / 2) (by linarith)
  have h1 : ∫⁻ v, ENNReal.ofReal (maxwell (β / 2) v) = 1 := by
    have : ∫⁻ _v, (1 : ℝ≥0∞) ∂em_vmeas (β / 2) = ∫⁻ v, ENNReal.ofReal (maxwell (β / 2) v) := by
      unfold em_vmeas
      rw [lintegral_withDensity_eq_lintegral_mul _ (em_maxwell_meas (β/2)).ennreal_ofReal measurable_const]
      simp
    rw [← this]; simp
  have hle : ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂em_vmeas β
      ≤ ∫⁻ v, ENNReal.ofReal K * ENNReal.ofReal (maxwell (β / 2) v) := by
    unfold em_vmeas
    rw [lintegral_withDensity_eq_lintegral_mul _ (em_maxwell_meas β).ennreal_ofReal
      (by fun_prop)]
    refine lintegral_mono (fun v => ?_)
    simp only [Pi.mul_apply]
    rw [mul_comm]; exact hpt v
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, mul_one] at hle
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top


theorem em_mu_univ (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) :
    mu g ρ Set.univ = 1 := by
  obtain ⟨hm, hae, hint, hone⟩ := hρ
  unfold mu
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := (ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun x hx => hx.1))
  rw [← h, hone]; simp

theorem em_ball (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ r : ℝ, 0 < r →
      ∀ x : Position g,
        ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ r}
          (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal (C * r ^ (3 : ℝ)) := by
  obtain ⟨C0, hC0, hball⟩ := StopProofs.ball_integral g hg Cρ hCρ 0 le_rfl (by norm_num)
  refine ⟨max C0 8, lt_max_of_lt_left hC0, ?_⟩
  intro ρ hρ r hr x
  by_cases hr2 : r ≤ 1 / 2
  · have h := hball ρ hρ r hr hr2 x
    have hset : {y : Position g | distance g y.val x.val ≤ r}
        = {y : Position g | distance g x.val y.val ≤ r} := by
      ext y; simp only [Set.mem_setOf_eq, GreenProofs.gf_symm g y.val x.val]
    rw [hset]
    have hfun : (fun y : Position g => Set.indicator {y : Position g | distance g x.val y.val ≤ r}
        (fun _ => (1 : ℝ≥0∞)) y)
        = (fun y : Position g => Set.indicator {y : Position g | distance g x.val y.val ≤ r}
          (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ)))) y) := by
      funext y
      by_cases hy : distance g x.val y.val ≤ r
      · simp [Set.indicator, hy]
      · simp [Set.indicator, hy]
    rw [hfun]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push_neg at hr2
    have hmass : ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ r}
          (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ 1 := by
      calc _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂mu g ρ :=
            lintegral_mono (fun y => by unfold Set.indicator; split_ifs <;> simp)
        _ = 1 := by simp [em_mu_univ g Cρ ρ hρ]
    have h18 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by norm_num
    have hlt : (1 / 2 : ℝ) ^ (3 : ℝ) < r ^ (3 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) hr2 (by norm_num)
    have h8 : (1 : ℝ) ≤ max C0 8 * r ^ (3 : ℝ) := by
      have h1 : (1 : ℝ) ≤ 8 * r ^ (3 : ℝ) := by rw [h18] at hlt; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact hmass.trans (ENNReal.one_le_ofReal.mpr h8)

theorem em_split (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (A : Position g → ℝ≥0∞) (hA : Measurable A)
    (G : Pos → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, A z.1 * G z.2 ∂phaseLaw g β ρ
      = (∫⁻ x, A x ∂mu g ρ) * ∫⁻ v, G v ∂em_vmeas β := by
  have hw' : ∀ z : Phase g, ENNReal.ofReal (thermalDensity g β ρ z)
      = ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (maxwell β z.2) := by
    intro z
    unfold thermalDensity
    exact ENNReal.ofReal_mul' (em_maxwell_nonneg β hβ z.2)
  have hwm : Measurable (fun z : Phase g => ENNReal.ofReal (thermalDensity g β ρ z)) := by
    unfold thermalDensity
    exact ENNReal.measurable_ofReal.comp
      ((hρ.1.comp measurable_fst).mul ((em_maxwell_meas β).comp measurable_snd))
  have hF : Measurable (fun z : Phase g => A z.1 * G z.2) :=
    (hA.comp measurable_fst).mul (hG.comp measurable_snd)
  have hρm : Measurable (fun x : Position g => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρ.1
  have hmm : Measurable (fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
    ENNReal.measurable_ofReal.comp (em_maxwell_meas β)
  have e1 : ∫⁻ x, A x * ENNReal.ofReal (ρ x) ∂positionMeasure g = ∫⁻ x, A x ∂mu g ρ := by
    unfold mu
    rw [lintegral_withDensity_eq_lintegral_mul _ hρm hA]
    congr 1; funext x; simp only [Pi.mul_apply]; ring
  have e2 : ∫⁻ v, G v * ENNReal.ofReal (maxwell β v) ∂volume = ∫⁻ v, G v ∂em_vmeas β := by
    unfold em_vmeas
    rw [lintegral_withDensity_eq_lintegral_mul _ hmm hG]
    congr 1; funext x; simp only [Pi.mul_apply]; ring
  unfold phaseLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hwm hF]
  have hcongr : ∫⁻ z, ((fun z : Phase g => ENNReal.ofReal (thermalDensity g β ρ z)) *
      (fun z : Phase g => A z.1 * G z.2)) z ∂phaseMeasure g
      = ∫⁻ z, (A z.1 * ENNReal.ofReal (ρ z.1)) * (G z.2 * ENNReal.ofReal (maxwell β z.2))
        ∂phaseMeasure g :=
    lintegral_congr (fun z => by simp only [Pi.mul_apply, hw']; ring)
  rw [hcongr]
  unfold phaseMeasure
  exact (lintegral_prod_mul (hA.mul hρm).aemeasurable (hG.mul hmm).aemeasurable).trans
    (by simp only [Pi.mul_apply]; rw [e1, e2])

/-- Real pair kernel: `1{r ≤ 2b} φ(v, v')` (the summand of `encounterSpeed` / `encounterCount`). -/
noncomputable def em_pair (g : Geometry) (b : ℝ) (φ : Pos → Pos → ℝ) (z z' : Phase g) : ℝ :=
  if distance g z.1.val z'.1.val ≤ 2 * b then φ z.2 z'.2 else 0

theorem em_dist_pos (g : Geometry) (c : Pos) : Continuous (fun y : Pos => distance g c y) := by
  have h : Continuous (fun p : Pos × Pos => distance g p.1 p.2) := GreenProofs.gf_cont g
  exact Continuous.comp (g := fun p : Pos × Pos => distance g p.1 p.2) (f := fun y : Pos => (c, y))
    h (continuous_const.prodMk continuous_id)

theorem em_dist_meas (g : Geometry) (c : Position g) :
    Measurable (fun y : Position g => distance g c.val y.val) :=
  (em_dist_pos g c.val).measurable.comp measurable_subtype_coe

theorem em_pair_fwd (g : Geometry) (b : ℝ) (φ : Pos → Pos → ℝ)
    (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖) (z z' : Phase g) :
    ENNReal.ofReal (em_pair g b φ z z') ≤
      Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b} (fun _ => (1 : ℝ≥0∞)) z'.1
        * ENNReal.ofReal (1 + ‖z.2‖ + ‖z'.2‖) := by
  unfold em_pair
  split_ifs with h
  · have hm : z'.1 ∈ {y : Position g | distance g z.1.val y.val ≤ 2 * b} := h
    rw [Set.indicator_of_mem hm, one_mul]
    exact ENNReal.ofReal_le_ofReal (hφ1 _ _)
  · rw [ENNReal.ofReal_zero]; exact zero_le

theorem em_pair_rev (g : Geometry) (b : ℝ) (φ : Pos → Pos → ℝ)
    (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖) (z z' : Phase g) :
    ENNReal.ofReal (em_pair g b φ z z') ≤
      Set.indicator {y : Position g | distance g y.val z'.1.val ≤ 2 * b} (fun _ => (1 : ℝ≥0∞)) z.1
        * ENNReal.ofReal (1 + ‖z'.2‖ + ‖z.2‖) := by
  unfold em_pair
  split_ifs with h
  · have hm : z.1 ∈ {y : Position g | distance g y.val z'.1.val ≤ 2 * b} := h
    rw [Set.indicator_of_mem hm, one_mul]
    refine ENNReal.ofReal_le_ofReal ((hφ1 _ _).trans (le_of_eq_of_le ?_ le_rfl))
    ring
  · rw [ENNReal.ofReal_zero]; exact zero_le

theorem em_ball' (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ r : ℝ, 0 < r →
      ∀ x : Position g,
        ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ r}
          (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal (C * r ^ (3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := em_ball g hg Cρ hCρ
  refine ⟨C, hC, fun ρ hρ r hr x => ?_⟩
  have hset : {y : Position g | distance g x.val y.val ≤ r}
      = {y : Position g | distance g y.val x.val ≤ r} := by
    ext y; simp only [Set.mem_setOf_eq, GreenProofs.gf_symm g x.val y.val]
  rw [hset]; exact h ρ hρ r hr x

/-- First absolute velocity moment under the Maxwellian. -/
noncomputable def em_M1 (β : ℝ) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal ‖v‖ ∂em_vmeas β

theorem em_M1_fin (β : ℝ) (hβ : 0 < β) : em_M1 β < ⊤ := by
  haveI := em_vmeas_prob β hβ
  have h2 := em_second_fin β hβ
  have hle : em_M1 β ≤ ∫⁻ v, (1 + ENNReal.ofReal (‖v‖ ^ 2)) ∂em_vmeas β := by
    unfold em_M1
    refine lintegral_mono (fun v => ?_)
    calc ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (1 + ‖v‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖v‖ - 1 / 2)])
      _ = 1 + ENNReal.ofReal (‖v‖ ^ 2) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  have heq : ∫⁻ v, (1 + ENNReal.ofReal (‖v‖ ^ 2)) ∂em_vmeas β
      = 1 + ∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂em_vmeas β := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ]; simp only [one_mul]
  exact lt_of_le_of_lt (hle.trans heq.le) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h2⟩)

/-- Section bound for one fixed endpoint: the mass of the ball times the velocity weight. -/
theorem em_sec_gen (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (S : Set (Position g)) (hS : MeasurableSet S) (K : ℝ≥0∞)
    (hmass : ∫⁻ y, Set.indicator S (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ K) (w : Pos) :
    ∫⁻ y : Phase g, Set.indicator S (fun _ => (1 : ℝ≥0∞)) y.1
        * ENNReal.ofReal (1 + ‖w‖ + ‖y.2‖) ∂phaseLaw g β ρ
      ≤ K * (ENNReal.ofReal (1 + ‖w‖) + em_M1 β) := by
  have hA : Measurable (Set.indicator S (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hS
  have hG : Measurable (fun v : Pos => ENNReal.ofReal (1 + ‖w‖ + ‖v‖)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add measurable_norm)
  have hsplit := em_split g β Cρ hβ ρ hρ (Set.indicator S (fun _ => (1 : ℝ≥0∞))) hA
    (fun v => ENNReal.ofReal (1 + ‖w‖ + ‖v‖)) hG
  refine (le_of_eq hsplit).trans ?_
  haveI := em_vmeas_prob β hβ
  refine mul_le_mul' hmass ?_
  calc ∫⁻ v, ENNReal.ofReal (1 + ‖w‖ + ‖v‖) ∂em_vmeas β
      ≤ ∫⁻ v, (ENNReal.ofReal (1 + ‖w‖) + ENNReal.ofReal ‖v‖) ∂em_vmeas β := by
        refine lintegral_mono (fun v => ?_)
        rw [← ENNReal.ofReal_add (by positivity) (norm_nonneg v)]
    _ = ENNReal.ofReal (1 + ‖w‖) + em_M1 β := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        rfl

/-- Marginal of a product measure on one coordinate. -/
theorem em_pi_map_eval {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i : Fin N) : (Measure.pi fun _ : Fin N => μ).map (fun V : Fin N → α => V i) = μ := by
  rw [show (fun V : Fin N → α => V i) = Function.eval i from rfl, Measure.pi_map_eval]
  simp

/-- Two disjoint pairs of coordinates of a product measure are independent: factorisation. -/
theorem em_pi_disjoint {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l)
    (hd : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) (F G : α → α → ℝ≥0∞)
    (hF : Measurable (fun p : α × α => F p.1 p.2)) (hG : Measurable (fun p : α × α => G p.1 p.2)) :
    ∫⁻ V, F (V i) (V j) * G (V k) (V l) ∂(Measure.pi fun _ : Fin N => μ)
      = (∫⁻ p, F p.1 p.2 ∂(μ.prod μ)) * ∫⁻ p, G p.1 p.2 ∂(μ.prod μ) := by
  have hI : iIndepFun (fun (n : Fin N) (V : Fin N → α) => V n) (Measure.pi fun _ : Fin N => μ) :=
    iIndepFun_pi (X := fun _ => (id : α → α)) (μ := fun _ => μ) (fun _ => aemeasurable_id)
  have hdisj : Disjoint ({i, j} : Finset (Fin N)) {k, l} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hd.1 rfl
    · exact hd.2.1 rfl
    · exact hd.2.2.1 rfl
    · exact hd.2.2.2 rfl
  have hind : IndepFun (fun (V : Fin N → α) (x : ({i, j} : Finset (Fin N))) => V x)
      (fun (V : Fin N → α) (x : ({k, l} : Finset (Fin N))) => V x) (Measure.pi fun _ : Fin N => μ) :=
    hI.indepFun_finset {i, j} {k, l} hdisj (fun n => measurable_pi_apply n)
  have hP : Measurable (fun w : ({i, j} : Finset (Fin N)) → α =>
      (w ⟨i, by simp⟩, w ⟨j, by simp⟩)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hQ : Measurable (fun w : ({k, l} : Finset (Fin N)) → α =>
      (w ⟨k, by simp⟩, w ⟨l, by simp⟩)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hind2 : IndepFun (fun V : Fin N → α => (V i, V j)) (fun V : Fin N → α => (V k, V l))
      (Measure.pi fun _ : Fin N => μ) := hind.comp hP hQ
  have hmF : Measurable (fun V : Fin N → α => (V i, V j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hmG : Measurable (fun V : Fin N → α => (V k, V l)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply l)
  have hind3 : IndepFun (fun V : Fin N → α => F (V i) (V j)) (fun V : Fin N → α => G (V k) (V l))
      (Measure.pi fun _ : Fin N => μ) := hind2.comp hF hG
  have hfin := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (f := fun V : Fin N → α => F (V i) (V j)) (g := fun V : Fin N → α => G (V k) (V l))
    ((hF.comp hmF)) ((hG.comp hmG)) hind3
  have h1 := StopProofs.pi_pair_lintegral (fun _ : Fin N => μ) i j hij (fun p => F p.1 p.2) hF
  have h2 := StopProofs.pi_pair_lintegral (fun _ : Fin N => μ) k l hkl (fun p => G p.1 p.2) hG
  simp only at h1 h2
  rw [← h1, ← h2]
  exact hfin

/-- Three pairwise distinct coordinates: the joint law is `μ ⊗ (μ ⊗ μ)`. -/
theorem em_pi_triple {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (s p q : Fin N) (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q)
    (H : α → α → α → ℝ≥0∞) (hH : Measurable (fun t : α × α × α => H t.1 t.2.1 t.2.2)) :
    ∫⁻ V, H (V s) (V p) (V q) ∂(Measure.pi fun _ : Fin N => μ)
      = ∫⁻ a, ∫⁻ b, ∫⁻ c, H a b c ∂μ ∂μ ∂μ := by
  have hI : iIndepFun (fun (n : Fin N) (V : Fin N → α) => V n) (Measure.pi fun _ : Fin N => μ) :=
    iIndepFun_pi (X := fun _ => (id : α → α)) (μ := fun _ => μ) (fun _ => aemeasurable_id)
  have hsd : Disjoint ({s} : Finset (Fin N)) {p, q} :=
    Finset.disjoint_singleton_left.2 (by simp [hsp, hsq])
  have hind : IndepFun (fun (V : Fin N → α) (x : ({s} : Finset (Fin N))) => V x)
      (fun (V : Fin N → α) (x : ({p, q} : Finset (Fin N))) => V x) (Measure.pi fun _ : Fin N => μ) :=
    hI.indepFun_finset {s} {p, q} hsd (fun n => measurable_pi_apply n)
  have hP : Measurable (fun w : ({s} : Finset (Fin N)) → α => w ⟨s, by simp⟩) :=
    measurable_pi_apply _
  have hQ : Measurable (fun w : ({p, q} : Finset (Fin N)) → α =>
      (w ⟨p, by simp⟩, w ⟨q, by simp⟩)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hX : IndepFun (fun V : Fin N → α => V s) (fun V : Fin N → α => (V p, V q))
      (Measure.pi fun _ : Fin N => μ) := hind.comp hP hQ
  have hpair : IndepFun (fun V : Fin N → α => V p) (fun V : Fin N → α => V q)
      (Measure.pi fun _ : Fin N => μ) := hI.indepFun hpq
  have hmp : Measurable (fun V : Fin N → α => V p) := measurable_pi_apply p
  have hmq : Measurable (fun V : Fin N → α => V q) := measurable_pi_apply q
  have hms : Measurable (fun V : Fin N → α => V s) := measurable_pi_apply s
  have hYmap : (Measure.pi fun _ : Fin N => μ).map (fun V : Fin N → α => (V p, V q))
      = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmp.aemeasurable hmq.aemeasurable).1 hpair,
      em_pi_map_eval μ p, em_pi_map_eval μ q]
  have hΘ : Measurable (fun V : Fin N → α => (V s, (V p, V q))) :=
    hms.prodMk (hmp.prodMk hmq)
  have hXmap : (Measure.pi fun _ : Fin N => μ).map (fun V : Fin N → α => (V s, (V p, V q)))
      = μ.prod (μ.prod μ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hms.aemeasurable
      (hmp.prodMk hmq).aemeasurable).1 hX, em_pi_map_eval μ s, hYmap]
  have hΦ : Measurable (fun x : α × α × α => H x.1 x.2.1 x.2.2) := hH
  have key : ∫⁻ V, H (V s) (V p) (V q) ∂(Measure.pi fun _ : Fin N => μ)
      = ∫⁻ x, (fun x : α × α × α => H x.1 x.2.1 x.2.2) x
          ∂((Measure.pi fun _ : Fin N => μ).map (fun V : Fin N → α => (V s, (V p, V q)))) := by
    rw [lintegral_map hΦ hΘ]
  rw [key, hXmap, lintegral_prod _ hΦ.aemeasurable]
  congr 1; funext a
  exact lintegral_prod (fun y : α × α => H a y.1 y.2) (hΦ.comp measurable_prodMk_left).aemeasurable

/-- Two-factor section bound: `∫ a (∫ b u a b)(∫ c w a c) ≤ ∫ K²`. -/
theorem em_tri_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (u w : α → α → ℝ≥0∞) (hum : Measurable (fun p : α × α => u p.1 p.2))
    (hwm : Measurable (fun p : α × α => w p.1 p.2)) (K : α → ℝ≥0∞)
    (hu : ∀ a, ∫⁻ b, u a b ∂μ ≤ K a) (hw : ∀ a, ∫⁻ c, w a c ∂μ ≤ K a) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, u a b * w a c ∂μ ∂μ ∂μ ≤ ∫⁻ a, K a * K a ∂μ := by
  refine lintegral_mono (fun a => ?_)
  have hu' : Measurable (fun b => u a b) := hum.comp measurable_prodMk_left
  have hw' : Measurable (fun c => w a c) := hwm.comp measurable_prodMk_left
  calc ∫⁻ b, ∫⁻ c, u a b * w a c ∂μ ∂μ
      = ∫⁻ b, u a b * ∫⁻ c, w a c ∂μ ∂μ := by
        congr 1; funext b; exact lintegral_const_mul (u a b) hw'
    _ = (∫⁻ b, u a b ∂μ) * ∫⁻ c, w a c ∂μ := lintegral_mul_const (∫⁻ c, w a c ∂μ) hu'
    _ ≤ K a * K a := mul_le_mul' (hu a) (hw a)

/-- Pointwise product bound: `x y ≤ x² + y²` in `ℝ≥0∞`. -/
theorem em_ofReal_mul_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal x * ENNReal.ofReal y ≤ ENNReal.ofReal x ^ 2 + ENNReal.ofReal y ^ 2 := by
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hy,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hx hy])

/-- One shared label: `∫ u(V s, V p) w(V s, V q) ≤ D3` (triple law plus `em_tri_le`). -/
theorem em_single {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (s p q : Fin N) (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q)
    (u w : α → α → ℝ≥0∞) (hum : Measurable (fun p : α × α => u p.1 p.2))
    (hwm : Measurable (fun p : α × α => w p.1 p.2)) (K : α → ℝ≥0∞) (D3 : ℝ≥0∞)
    (hu : ∀ a, ∫⁻ b, u a b ∂μ ≤ K a) (hw : ∀ a, ∫⁻ c, w a c ∂μ ≤ K a)
    (hK : ∫⁻ a, K a * K a ∂μ ≤ D3) :
    ∫⁻ V, u (V s) (V p) * w (V s) (V q) ∂(Measure.pi fun _ : Fin N => μ) ≤ D3 := by
  have hH : Measurable (fun t : α × α × α => u t.1 t.2.1 * w t.1 t.2.2) :=
    (hum.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hwm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have := em_pi_triple μ s p q hsp hsq hpq (fun a b c => u a b * w a c) hH
  rw [this]
  exact (em_tri_le μ u w hum hwm K hu hw).trans hK

/-- Real pair term: `Y_ij(V) = 1{i≠j} F(V_i, V_j)`. -/
noncomputable def em_Y {α : Type*} {N : ℕ} (F : α → α → ℝ) (i j : Fin N) (V : Fin N → α) : ℝ :=
  if i = j then 0 else F (V i) (V j)

theorem em_pair_fn_meas {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] {N : ℕ}
    {G : α → α → γ} (hG : Measurable (fun p : α × α => G p.1 p.2)) (i j : Fin N) :
    Measurable (fun V : Fin N → α => G (V i) (V j)) := by
  have h2 : Measurable (fun V : Fin N → α => (V i, V j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact hG.comp h2

theorem em_Y_meas {α : Type*} [MeasurableSpace α] {N : ℕ} (F : α → α → ℝ)
    (hF : Measurable (fun p : α × α => F p.1 p.2)) (i j : Fin N) :
    Measurable (em_Y F i j) := by
  by_cases h : i = j
  · have e : em_Y F i j = fun _ => 0 := by funext V; simp [em_Y, h]
    rw [e]; exact measurable_const
  · have e : em_Y F i j = fun V => F (V i) (V j) := by funext V; simp [em_Y, h]
    rw [e]; exact em_pair_fn_meas hF i j

theorem em_Y_nonneg {α : Type*} {N : ℕ} (F : α → α → ℝ) (hF0 : ∀ a b, 0 ≤ F a b) (i j : Fin N)
    (V : Fin N → α) : 0 ≤ em_Y F i j V := by
  unfold em_Y; split_ifs
  · exact le_rfl
  · exact hF0 _ _

/-- Same unordered pair, same orientation: `E Y_ij² ≤ D2`. -/
theorem em_sq_pi {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j : Fin N) (hij : i ≠ j) (F : α → α → ℝ) (hFm : Measurable (fun p : α × α => F p.1 p.2))
    (D2 : ℝ≥0∞) (h4 : ∫⁻ p, ENNReal.ofReal (F p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ D2) :
    ∫⁻ V, ENNReal.ofReal (F (V i) (V j)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤ D2 := by
  have hm : Measurable (fun p : α × α => ENNReal.ofReal (F p.1 p.2) ^ 2) :=
    ((ENNReal.measurable_ofReal.comp hFm)).pow_const 2
  rw [StopProofs.pi_pair_lintegral (fun _ : Fin N => μ) i j hij (fun p => ENNReal.ofReal (F p.1 p.2) ^ 2) hm]
  exact h4

/-- Same pair in swapped order: `E Y_ij Y_ji ≤ 2 D2`. -/
theorem em_swap_pi {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j : Fin N) (hij : i ≠ j) (F : α → α → ℝ) (hFm : Measurable (fun p : α × α => F p.1 p.2))
    (hF0 : ∀ a b, 0 ≤ F a b) (D2 : ℝ≥0∞) (h4 : ∫⁻ p, ENNReal.ofReal (F p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ D2) :
    ∫⁻ V, ENNReal.ofReal (F (V i) (V j)) * ENNReal.ofReal (F (V j) (V i))
      ∂(Measure.pi fun _ : Fin N => μ) ≤ D2 + D2 := by
  have hm : Measurable (fun p : α × α => ENNReal.ofReal (F p.1 p.2) ^ 2) :=
    ((ENNReal.measurable_ofReal.comp hFm)).pow_const 2
  have hmono : ∫⁻ V, ENNReal.ofReal (F (V i) (V j)) * ENNReal.ofReal (F (V j) (V i))
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫⁻ V, (ENNReal.ofReal (F (V i) (V j)) ^ 2 + ENNReal.ofReal (F (V j) (V i)) ^ 2)
        ∂(Measure.pi fun _ : Fin N => μ) :=
    lintegral_mono (fun V => em_ofReal_mul_le _ _ (hF0 _ _) (hF0 _ _))
  refine hmono.trans ?_
  have hsplit : ∫⁻ V, (ENNReal.ofReal (F (V i) (V j)) ^ 2 + ENNReal.ofReal (F (V j) (V i)) ^ 2)
      ∂(Measure.pi fun _ : Fin N => μ)
      = ∫⁻ V, ENNReal.ofReal (F (V i) (V j)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
        + ∫⁻ V, ENNReal.ofReal (F (V j) (V i)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) := by
    refine lintegral_add_left ?_ _
    exact em_pair_fn_meas (G := fun a b => ENNReal.ofReal (F a b) ^ 2) hm i j
  rw [hsplit]
  refine add_le_add (em_sq_pi μ i j hij F hFm D2 h4) ?_
  have hsw : ∫⁻ V, ENNReal.ofReal (F (V j) (V i)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ D2 := by
    rw [StopProofs.pi_pair_lintegral (fun _ : Fin N => μ) j i (Ne.symm hij)
      (fun p => ENNReal.ofReal (F p.1 p.2) ^ 2) hm]
    exact h4
  exact hsw

/-- Same or swapped pair: `E[Y_ij Y_kl] ≤ 2 D2`. -/
theorem em_A_same {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (F : α → α → ℝ) (hF0 : ∀ a b, 0 ≤ F a b)
    (hFm : Measurable (fun p : α × α => F p.1 p.2)) (D2 : ℝ) (hD2 : 0 ≤ D2)
    (h4 : ∫⁻ p, ENNReal.ofReal (F p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ENNReal.ofReal D2)
    (i j k l : Fin N) (hij : i ≠ j) (hs : (i = k ∧ j = l) ∨ (i = l ∧ j = k)) :
    ∫⁻ V, ENNReal.ofReal (F (V i) (V j)) * ENNReal.ofReal (F (V k) (V l))
      ∂(Measure.pi fun _ : Fin N => μ) ≤ ENNReal.ofReal (2 * D2) := by
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    have := em_sq_pi μ i j hij F hFm (ENNReal.ofReal D2) h4
    simp only [pow_two] at this
    exact this.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · rw [← h1, ← h2]
    have := em_swap_pi μ i j hij F hFm hF0 (ENNReal.ofReal D2) h4
    calc _ ≤ ENNReal.ofReal D2 + ENNReal.ofReal D2 := this
      _ = ENNReal.ofReal (2 * D2) := by rw [two_mul, ENNReal.ofReal_add hD2 hD2]

/-- Exactly one shared index: `E[Y_ij Y_kl] ≤ D3`. -/
theorem em_A_single {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (F : α → α → ℝ) (hF0 : ∀ a b, 0 ≤ F a b)
    (hFm : Measurable (fun p : α × α => F p.1 p.2)) (D3 : ℝ)
    (K : α → ℝ≥0∞)
    (h1 : ∀ a, ∫⁻ b, ENNReal.ofReal (F a b) ∂μ ≤ K a)
    (h2 : ∀ a, ∫⁻ b, ENNReal.ofReal (F b a) ∂μ ≤ K a)
    (h3 : ∫⁻ a, K a * K a ∂μ ≤ ENNReal.ofReal D3)
    (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l)
    (hs : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) (hov : i = k ∨ i = l ∨ j = k ∨ j = l) :
    ∫⁻ V, ENNReal.ofReal (F (V i) (V j)) * ENNReal.ofReal (F (V k) (V l))
      ∂(Measure.pi fun _ : Fin N => μ) ≤ ENNReal.ofReal D3 := by
  have hFe : Measurable (fun p : α × α => ENNReal.ofReal (F p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp hFm
  have hFs : Measurable (fun p : α × α => ENNReal.ofReal (F p.2 p.1)) :=
    ENNReal.measurable_ofReal.comp (hFm.comp measurable_swap)
  rcases hov with h | h | h | h
  · rw [← h]
    have hil : i ≠ l := fun h' => hkl (h.symm.trans h')
    have hjl : j ≠ l := fun h' => hs (Or.inl ⟨h, h'⟩)
    exact em_single μ i j l hij hil hjl (fun a b => ENNReal.ofReal (F a b))
      (fun a b => ENNReal.ofReal (F a b)) hFe hFe K (ENNReal.ofReal D3) h1 h1 h3
  · rw [← h]
    have hik : i ≠ k := fun h' => hkl (h'.symm.trans h)
    have hjk : j ≠ k := fun h' => hs (Or.inr ⟨h, h'⟩)
    exact em_single μ i j k hij hik hjk (fun a b => ENNReal.ofReal (F a b))
      (fun a c => ENNReal.ofReal (F c a)) hFe hFs K (ENNReal.ofReal D3) h1 h2 h3
  · rw [← h]
    have hjl : j ≠ l := fun h' => hkl (h.symm.trans h')
    have hil : i ≠ l := fun h' => hs (Or.inr ⟨h', h⟩)
    exact em_single μ j i l hij.symm hjl hil
      (fun a b => ENNReal.ofReal (F b a)) (fun a c => ENNReal.ofReal (F a c)) hFs hFe K
      (ENNReal.ofReal D3) h2 h1 h3
  · rw [← h]
    have hjk : j ≠ k := fun h' => hkl (h'.symm.trans h)
    have hik : i ≠ k := fun h' => hs (Or.inl ⟨h', h⟩)
    exact em_single μ j i k hij.symm hjk hik
      (fun a b => ENNReal.ofReal (F b a)) (fun a c => ENNReal.ofReal (F c a)) hFs hFs K
      (ENNReal.ofReal D3) h2 h2 h3

/-- Real covariance of two pair terms: the per-term bound `β`. -/
theorem em_term_real {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (F : α → α → ℝ) (hF0 : ∀ a b, 0 ≤ F a b)
    (hFm : Measurable (fun p : α × α => F p.1 p.2)) (D2 D3 : ℝ) (hD2 : 0 ≤ D2) (hD3 : 0 ≤ D3)
    (K : α → ℝ≥0∞)
    (h1 : ∀ a, ∫⁻ b, ENNReal.ofReal (F a b) ∂μ ≤ K a)
    (h2 : ∀ a, ∫⁻ b, ENNReal.ofReal (F b a) ∂μ ≤ K a)
    (h3 : ∫⁻ a, K a * K a ∂μ ≤ ENNReal.ofReal D3)
    (h4 : ∫⁻ p, ENNReal.ofReal (F p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ENNReal.ofReal D2)
    (i j k l : Fin N) :
    ∫ V, em_Y F i j V * em_Y F k l V ∂(Measure.pi fun _ : Fin N => μ)
        - (∫ V, em_Y F i j V ∂(Measure.pi fun _ : Fin N => μ))
          * (∫ V, em_Y F k l V ∂(Measure.pi fun _ : Fin N => μ))
      ≤ (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 2 * D2 else 0)
        + (if i = k ∨ i = l ∨ j = k ∨ j = l then D3 else 0) := by
  have hβ0 : 0 ≤ (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 2 * D2 else 0)
        + (if i = k ∨ i = l ∨ j = k ∨ j = l then D3 else 0) := by
    split_ifs <;> linarith
  by_cases hij : i = j
  · subst hij
    refine Eq.trans_le ?_ hβ0
    simp [em_Y]
  by_cases hkl : k = l
  · subst hkl
    refine Eq.trans_le ?_ hβ0
    simp [em_Y]
  have hY1 : ∀ V : Fin N → α, em_Y F i j V = F (V i) (V j) := fun V => by simp [em_Y, hij]
  have hY2 : ∀ V : Fin N → α, em_Y F k l V = F (V k) (V l) := fun V => by simp [em_Y, hkl]
  simp only [hY1, hY2]
  have hFe : Measurable (fun p : α × α => ENNReal.ofReal (F p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp hFm
  have eA : ∫ V, F (V i) (V j) * F (V k) (V l) ∂(Measure.pi fun _ : Fin N => μ)
      = (∫⁻ V, ENNReal.ofReal (F (V i) (V j)) * ENNReal.ofReal (F (V k) (V l))
          ∂(Measure.pi fun _ : Fin N => μ)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      apply lintegral_congr
      intro V
      exact ENNReal.ofReal_mul (hF0 _ _)
    · exact ae_of_all _ (fun V => mul_nonneg (hF0 _ _) (hF0 _ _))
    · exact ((em_pair_fn_meas hFm i j).mul (em_pair_fn_meas hFm k l)).aestronglyMeasurable
  have eM : ∫ V, F (V i) (V j) ∂(Measure.pi fun _ : Fin N => μ)
      = (∫⁻ V, ENNReal.ofReal (F (V i) (V j)) ∂(Measure.pi fun _ : Fin N => μ)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun V => hF0 _ _))
      (em_pair_fn_meas hFm i j).aestronglyMeasurable]
  have eM' : ∫ V, F (V k) (V l) ∂(Measure.pi fun _ : Fin N => μ)
      = (∫⁻ V, ENNReal.ofReal (F (V k) (V l)) ∂(Measure.pi fun _ : Fin N => μ)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun V => hF0 _ _))
      (em_pair_fn_meas hFm k l).aestronglyMeasurable]
  rw [eA, eM, eM']
  by_cases hd : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
  · have e1 := StopProofs.pi_pair_lintegral (fun _ : Fin N => μ) i j hij
      (fun p => ENNReal.ofReal (F p.1 p.2)) hFe
    have e2 := StopProofs.pi_pair_lintegral (fun _ : Fin N => μ) k l hkl
      (fun p => ENNReal.ofReal (F p.1 p.2)) hFe
    have hdis := em_pi_disjoint μ i j k l hij hkl hd (fun a b => ENNReal.ofReal (F a b))
      (fun a b => ENNReal.ofReal (F a b)) hFe hFe
    simp only at e1 e2 hdis
    rw [e1, e2] at *
    rw [hdis, ENNReal.toReal_mul, sub_self]
    exact hβ0
  · have hT : (∫⁻ V, ENNReal.ofReal (F (V i) (V j)) * ENNReal.ofReal (F (V k) (V l))
          ∂(Measure.pi fun _ : Fin N => μ)).toReal
        - (∫⁻ V, ENNReal.ofReal (F (V i) (V j)) ∂(Measure.pi fun _ : Fin N => μ)).toReal
          * (∫⁻ V, ENNReal.ofReal (F (V k) (V l)) ∂(Measure.pi fun _ : Fin N => μ)).toReal
        ≤ (∫⁻ V, ENNReal.ofReal (F (V i) (V j)) * ENNReal.ofReal (F (V k) (V l))
          ∂(Measure.pi fun _ : Fin N => μ)).toReal :=
      sub_le_self _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    refine hT.trans ?_
    by_cases hs : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
    · have hA2 := em_A_same μ F hF0 hFm D2 hD2 h4 i j k l hij hs
      have hβ2 : 2 * D2 ≤ (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 2 * D2 else 0)
          + (if i = k ∨ i = l ∨ j = k ∨ j = l then D3 else 0) := by
        rw [if_pos hs]; split_ifs <;> linarith
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) (hA2.trans (ENNReal.ofReal_le_ofReal hβ2))
    · have hov : i = k ∨ i = l ∨ j = k ∨ j = l := by
        by_contra hc
        push_neg at hc
        exact hd hc
      have hA3 := em_A_single μ F hF0 hFm D3 K h1 h2 h3 i j k l hij hkl hs hov
      have hβ3 : D3 ≤ (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 2 * D2 else 0)
          + (if i = k ∨ i = l ∨ j = k ∨ j = l then D3 else 0) := by
        rw [if_neg hs, if_pos hov]; linarith [show (0:ℝ) ≤ 0 from le_rfl]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) (hA3.trans (ENNReal.ofReal_le_ofReal hβ3))

theorem em_int_sq_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Ω → ℝ)
    (hg : Measurable g) (hnn : ∀ ω, 0 ≤ g ω) (h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ < ⊤) :
    Integrable g μ := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr (fun ω => ?_))) h
  rw [Real.enorm_eq_ofReal (hnn ω)]

theorem em_count_ik_jl (N : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if i = k ∧ j = l then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
  simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, pow_two]

theorem em_count_il_jk (N : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if i = l ∧ j = k then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
  simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, pow_two]

theorem em_count_ik (N : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if i = k then (1 : ℝ) else 0) = (N : ℝ) ^ 3 := by
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, pow_succ, mul_assoc]

theorem em_count_il (N : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if i = l then (1 : ℝ) else 0) = (N : ℝ) ^ 3 := by
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, pow_succ, mul_assoc]

theorem em_count_jk (N : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if j = k then (1 : ℝ) else 0) = (N : ℝ) ^ 3 := by
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, pow_succ, mul_assoc]

theorem em_count_jl (N : ℕ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (if j = l then (1 : ℝ) else 0) = (N : ℝ) ^ 3 := by
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, pow_succ, mul_assoc]

theorem em_beta_le (N : ℕ) (D2 D3 : ℝ) (hD2 : 0 ≤ D2) (hD3 : 0 ≤ D3) (i k j l : Fin N) :
    (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 2 * D2 else 0)
        + (if i = k ∨ i = l ∨ j = k ∨ j = l then D3 else 0)
      ≤ 2 * D2 * ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0))
        + D3 * ((if i = k then (1 : ℝ) else 0) + (if i = l then (1 : ℝ) else 0)
          + (if j = k then (1 : ℝ) else 0) + (if j = l then (1 : ℝ) else 0)) := by
  have hA : (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 2 * D2 else 0)
      ≤ 2 * D2 * ((if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0)) := by
    split_ifs <;> first | nlinarith [hD2] | (exfalso; tauto)
  have hB : (if i = k ∨ i = l ∨ j = k ∨ j = l then D3 else 0)
      ≤ D3 * ((if i = k then (1 : ℝ) else 0) + (if i = l then (1 : ℝ) else 0)
          + (if j = k then (1 : ℝ) else 0) + (if j = l then (1 : ℝ) else 0)) := by
    split_ifs <;> first | nlinarith [hD3] | (exfalso; tauto)
  linarith

theorem em_cnt_a (N : ℕ) : ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
    (if i = k ∧ j = l then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
  simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, pow_two]

theorem em_cnt_b (N : ℕ) : ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
    (if i = l ∧ j = k then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
  simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, pow_two]

theorem em_cnt_c (N : ℕ) : ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
    (if i = k then (1 : ℝ) else 0) = (N : ℝ) ^ 3 := by
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, pow_succ, mul_assoc]

theorem em_cnt_d (N : ℕ) : ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
    (if i = l then (1 : ℝ) else 0) = (N : ℝ) ^ 3 := by
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, pow_succ, mul_assoc]

theorem em_cnt_e (N : ℕ) : ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
    (if j = k then (1 : ℝ) else 0) = (N : ℝ) ^ 3 := by
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, pow_succ, mul_assoc]

theorem em_cnt_f (N : ℕ) : ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
    (if j = l then (1 : ℝ) else 0) = (N : ℝ) ^ 3 := by
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, pow_succ, mul_assoc]

theorem em_sum_beta_le (N : ℕ) (D2 D3 : ℝ) (hD2 : 0 ≤ D2) (hD3 : 0 ≤ D3) :
    ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
      ((if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 2 * D2 else 0)
        + (if i = k ∨ i = l ∨ j = k ∨ j = l then D3 else 0))
      ≤ 4 * (N : ℝ) ^ 2 * D2 + 4 * (N : ℝ) ^ 3 * D3 := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
      em_beta_le N D2 D3 hD2 hD3 i k j l).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [em_cnt_a, em_cnt_b, em_cnt_c, em_cnt_d, em_cnt_e, em_cnt_f]
  ring

/-- Variance of a sum of pair terms over a product measure: `≤ 4 N² D2 + 4 N³ D3`. -/
theorem em_var_pairs {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (F : α → α → ℝ) (hF0 : ∀ a b, 0 ≤ F a b)
    (hFm : Measurable (fun p : α × α => F p.1 p.2)) (D2 D3 : ℝ) (hD2 : 0 ≤ D2) (hD3 : 0 ≤ D3)
    (K : α → ℝ≥0∞)
    (h1 : ∀ a, ∫⁻ b, ENNReal.ofReal (F a b) ∂μ ≤ K a)
    (h2 : ∀ a, ∫⁻ b, ENNReal.ofReal (F b a) ∂μ ≤ K a)
    (h3 : ∫⁻ a, K a * K a ∂μ ≤ ENNReal.ofReal D3)
    (h4 : ∫⁻ p, ENNReal.ofReal (F p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ENNReal.ofReal D2) :
    evariance (fun V : Fin N → α => ∑ i, ∑ j, em_Y F i j V) (Measure.pi fun _ : Fin N => μ)
      ≤ ENNReal.ofReal (4 * (N : ℝ) ^ 2 * D2 + 4 * (N : ℝ) ^ 3 * D3) := by
  set P := Measure.pi fun _ : Fin N => μ with hP
  have hmem : ∀ i j, MemLp (em_Y F i j) 2 P := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e : em_Y F i i = fun _ => 0 := by funext V; simp [em_Y]
      rw [e]; exact memLp_const 0
    · have hsq := em_sq_pi μ i j hij F hFm (ENNReal.ofReal D2) h4
      refine (memLp_two_iff_integrable_sq (em_Y_meas F hFm i j).aestronglyMeasurable).2
        (em_int_sq_of _ ((em_Y_meas F hFm i j).pow_const 2) (fun V => sq_nonneg _) ?_)
      have e : ∀ V : Fin N → α, ENNReal.ofReal (em_Y F i j V ^ 2)
          = ENNReal.ofReal (F (V i) (V j)) ^ 2 := by
        intro V
        simp only [em_Y, ite_eq_right_iff]
        rw [if_neg hij, ← ENNReal.ofReal_pow (hF0 _ _)]
      rw [lintegral_congr e]
      exact lt_of_le_of_lt hsq ENNReal.ofReal_lt_top
  have hint : ∀ i j k l, Integrable (fun V => em_Y F i j V * em_Y F k l V) P :=
    fun i j k l => (hmem i j).integrable_mul (hmem k l)
  have hS : MemLp (fun V : Fin N → α => ∑ i, ∑ j, em_Y F i j V) 2 P :=
    memLp_finsetSum _ (fun i _ => memLp_finsetSum _ (fun j _ => hmem i j))
  rw [← ofReal_variance hS]
  apply ENNReal.ofReal_le_ofReal
  rw [variance_eq_sub hS]
  have hpt : ∀ V : Fin N → α, (∑ i, ∑ j, em_Y F i j V) ^ 2
      = ∑ i, ∑ k, ∑ j, ∑ l, em_Y F i j V * em_Y F k l V := by
    intro V; simp only [pow_two, Finset.sum_mul_sum]
  have hsq : ∫ V, (∑ i, ∑ j, em_Y F i j V) ^ 2 ∂P
      = ∑ i, ∑ k, ∑ j, ∑ l, ∫ V, em_Y F i j V * em_Y F k l V ∂P := by
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
      integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => hint i j k l))))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun l _ => hint i j k l)))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => hint i j k l))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum _ (fun l _ => hint i j k l)]
  have hsm : ∫ V, ∑ i, ∑ j, em_Y F i j V ∂P = ∑ i, ∑ j, ∫ V, em_Y F i j V ∂P := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (hmem i j).integrable (by norm_num)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => (hmem i j).integrable (by norm_num))]
  have hsq2 : (∑ i, ∑ j, ∫ V, em_Y F i j V ∂P) ^ 2
      = ∑ i, ∑ k, ∑ j, ∑ l, (∫ V, em_Y F i j V ∂P) * (∫ V, em_Y F k l V ∂P) := by
    simp only [pow_two, Finset.sum_mul_sum]
  have key : ∫ V, (∑ i, ∑ j, em_Y F i j V) ^ 2 ∂P - (∫ V, ∑ i, ∑ j, em_Y F i j V ∂P) ^ 2
      ≤ 4 * (N : ℝ) ^ 2 * D2 + 4 * (N : ℝ) ^ 3 * D3 := by
    rw [hsq, hsm, hsq2]
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
        em_term_real μ F hF0 hFm D2 D3 hD2 hD3 K h1 h2 h3 h4 i j k l).trans
      (em_sum_beta_le N D2 D3 hD2 hD3))
    simp only [Finset.sum_sub_distrib]
    try rfl
  exact key

noncomputable def em_Mm (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, (ENNReal.ofReal (1 + ‖v‖) + em_M1 β) ∂em_vmeas β

noncomputable def em_Q2 (β : ℝ) : ℝ≥0∞ :=
  (∫⁻ v, ENNReal.ofReal (2 * (1 + ‖v‖) ^ 2) ∂em_vmeas β)
    + ∫⁻ v, ENNReal.ofReal (2 * ‖v‖ ^ 2) ∂em_vmeas β

noncomputable def em_Q3 (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, (ENNReal.ofReal (1 + ‖v‖) + em_M1 β) * (ENNReal.ofReal (1 + ‖v‖) + em_M1 β) ∂em_vmeas β

theorem em_weight_meas (β : ℝ) :
    Measurable (fun v : Pos => ENNReal.ofReal (1 + ‖v‖) + em_M1 β) :=
  (ENNReal.measurable_ofReal.comp (measurable_const.add continuous_norm.measurable)).add
    measurable_const

theorem em_Mm_fin (β : ℝ) (hβ : 0 < β) : em_Mm β < ⊤ := by
  haveI := em_vmeas_prob β hβ
  have hM := em_M1_fin β hβ
  unfold em_Mm
  have hle : ∀ v : Pos, ENNReal.ofReal (1 + ‖v‖) + em_M1 β
      ≤ 1 + (ENNReal.ofReal ‖v‖ + em_M1 β) := by
    intro v
    have h1 : ENNReal.ofReal (1 + ‖v‖) ≤ 1 + ENNReal.ofReal ‖v‖ := by
      have := ENNReal.ofReal_add_le (p := 1) (q := ‖v‖)
      rwa [ENNReal.ofReal_one] at this
    calc ENNReal.ofReal (1 + ‖v‖) + em_M1 β ≤ (1 + ENNReal.ofReal ‖v‖) + em_M1 β := by gcongr
      _ = 1 + (ENNReal.ofReal ‖v‖ + em_M1 β) := by ring
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,
    lintegral_add_right _ measurable_const, lintegral_const, measure_univ]
  have hM1 : ∫⁻ v, ENNReal.ofReal ‖v‖ ∂em_vmeas β = em_M1 β := rfl
  rw [hM1]
  simp only [mul_one]
  simp only [ENNReal.add_lt_top, ENNReal.one_lt_top, hM, and_self, true_and]

theorem em_dist_meas_rev (g : Geometry) (c : Position g) :
    Measurable (fun y : Position g => distance g y.val c.val) := by
  have h : Continuous (fun p : Pos × Pos => distance g p.1 p.2) := GreenProofs.gf_cont g
  have hc : Continuous (fun y : Pos => distance g y c.val) :=
    Continuous.comp (g := fun p : Pos × Pos => distance g p.1 p.2) (f := fun y : Pos => (y, c.val))
      h (continuous_id.prodMk continuous_const)
  exact hc.measurable.comp measurable_subtype_coe

theorem em_split_one (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (G : Pos → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z : Phase g, G z.2 ∂phaseLaw g β ρ = ∫⁻ v, G v ∂em_vmeas β := by
  have h := em_split g β Cρ hβ ρ hρ (fun _ => 1) measurable_const G hG
  simpa [em_mu_univ g Cρ ρ hρ] using h

theorem em_prob_phase (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) : IsProbabilityMeasure (phaseLaw g β ρ) := by
  haveI := em_vmeas_prob β hβ
  constructor
  have h := em_split_one g β Cρ hβ ρ hρ (fun _ => 1) measurable_const
  have h2 := em_split g β Cρ hβ ρ hρ (fun _ => 1) measurable_const (fun _ => 1) measurable_const
  simpa [em_mu_univ g Cρ ρ hρ] using h2

theorem em_pair_nonneg (g : Geometry) (b : ℝ) (φ : Pos → Pos → ℝ) (hφ0 : ∀ v v', 0 ≤ φ v v')
    (z z' : Phase g) : 0 ≤ em_pair g b φ z z' := by
  unfold em_pair
  split_ifs
  · exact hφ0 _ _
  · exact le_rfl

theorem em_pair_meas (g : Geometry) (b : ℝ) (φ : Pos → Pos → ℝ)
    (hφm : Measurable (fun p : Pos × Pos => φ p.1 p.2)) :
    Measurable (fun p : Phase g × Phase g => em_pair g b φ p.1 p.2) := by
  have hd : Measurable (fun p : Phase g × Phase g => distance g p.1.1.val p.2.1.val) := by
    have h2 : Measurable (fun p : Phase g × Phase g => ((p.1.1.val, p.2.1.val) : Pos × Pos)) :=
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
    exact Measurable.comp (g := fun q : Pos × Pos => distance g q.1 q.2)
      (f := fun p : Phase g × Phase g => ((p.1.1.val, p.2.1.val) : Pos × Pos))
      (GreenProofs.gf_cont g).measurable h2
  have hφ' : Measurable (fun p : Phase g × Phase g => φ p.1.2 p.2.2) :=
    hφm.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  unfold em_pair
  exact Measurable.ite (measurableSet_le hd measurable_const) hφ' measurable_const

/-- Kernel bounds, first and second slot (`h1`, `h2` of the variance lemma). -/
theorem em_K1 (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (b Kc : ℝ) (φ : Pos → Pos → ℝ)
    (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖)
    (hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc)
    (hb2 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc) :
    (∀ z : Phase g, ∫⁻ z', ENNReal.ofReal (em_pair g b φ z z') ∂phaseLaw g β ρ
        ≤ ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖z.2‖) + em_M1 β)) ∧
    (∀ z' : Phase g, ∫⁻ z, ENNReal.ofReal (em_pair g b φ z z') ∂phaseLaw g β ρ
        ≤ ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖z'.2‖) + em_M1 β)) := by
  constructor
  · intro z
    have hS : MeasurableSet {y : Position g | distance g z.1.val y.val ≤ 2 * b} :=
      measurableSet_le (em_dist_meas g z.1) measurable_const
    calc ∫⁻ z', ENNReal.ofReal (em_pair g b φ z z') ∂phaseLaw g β ρ
        ≤ ∫⁻ z', Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
            (fun _ => (1 : ℝ≥0∞)) z'.1 * ENNReal.ofReal (1 + ‖z.2‖ + ‖z'.2‖) ∂phaseLaw g β ρ :=
          lintegral_mono (fun z' => em_pair_fwd g b φ hφ1 z z')
      _ ≤ ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖z.2‖) + em_M1 β) :=
          em_sec_gen g β Cρ hβ ρ hρ _ hS (ENNReal.ofReal Kc) (hb1 z.1) z.2
  · intro z'
    have hS : MeasurableSet {y : Position g | distance g y.val z'.1.val ≤ 2 * b} :=
      measurableSet_le (em_dist_meas_rev g z'.1) measurable_const
    calc ∫⁻ z, ENNReal.ofReal (em_pair g b φ z z') ∂phaseLaw g β ρ
        ≤ ∫⁻ z, Set.indicator {y : Position g | distance g y.val z'.1.val ≤ 2 * b}
            (fun _ => (1 : ℝ≥0∞)) z.1 * ENNReal.ofReal (1 + ‖z'.2‖ + ‖z.2‖) ∂phaseLaw g β ρ :=
          lintegral_mono (fun z => em_pair_rev g b φ hφ1 z z')
      _ ≤ ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖z'.2‖) + em_M1 β) :=
          em_sec_gen g β Cρ hβ ρ hρ _ hS (ENNReal.ofReal Kc) (hb2 z'.1) z'.2

/-- Pointwise square bound (second moment of one pair). -/
theorem em_sq_pointwise (g : Geometry) (b : ℝ) (φ : Pos → Pos → ℝ)
    (hφ0 : ∀ v v', 0 ≤ φ v v') (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖) (z z' : Phase g) :
    ENNReal.ofReal (em_pair g b φ z z') ^ 2 ≤
      Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b} (fun _ => (1 : ℝ≥0∞)) z'.1 *
        (ENNReal.ofReal (2 * (1 + ‖z.2‖) ^ 2) + ENNReal.ofReal (2 * ‖z'.2‖ ^ 2)) := by
  unfold em_pair
  split_ifs with h
  · have hm : z'.1 ∈ {y : Position g | distance g z.1.val y.val ≤ 2 * b} := h
    rw [Set.indicator_of_mem hm, one_mul]
    have hφ : φ z.2 z'.2 ≤ 1 + ‖z.2‖ + ‖z'.2‖ := hφ1 _ _
    have h0 := hφ0 z.2 z'.2
    have hsq : φ z.2 z'.2 ^ 2 ≤ 2 * (1 + ‖z.2‖) ^ 2 + 2 * ‖z'.2‖ ^ 2 := by
      nlinarith [mul_self_le_mul_self h0 hφ, sq_nonneg ((1 + ‖z.2‖) - ‖z'.2‖)]
    calc ENNReal.ofReal (φ z.2 z'.2) ^ 2 = ENNReal.ofReal (φ z.2 z'.2 ^ 2) := by
          rw [ENNReal.ofReal_pow h0]
      _ ≤ ENNReal.ofReal (2 * (1 + ‖z.2‖) ^ 2 + 2 * ‖z'.2‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (2 * (1 + ‖z.2‖) ^ 2) + ENNReal.ofReal (2 * ‖z'.2‖ ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
  · simp

theorem em_phase_mass (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (A : Position g → ℝ≥0∞) (hA : Measurable A) :
    ∫⁻ z : Phase g, A z.1 ∂phaseLaw g β ρ = ∫⁻ x, A x ∂mu g ρ := by
  haveI := em_vmeas_prob β hβ
  have h := em_split g β Cρ hβ ρ hρ A hA (fun _ => 1) measurable_const
  simpa using h

/-- Two-slot integral: `∫∫ 1_{S(z)}(z') (A z.2 + B z'.2) ≤ K (∫A + ∫B)`. -/
theorem em_two_fold (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (b Kc : ℝ)
    (hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc)
    (A B : Pos → ℝ≥0∞) (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ z, ∫⁻ z', Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
        (fun _ => (1 : ℝ≥0∞)) z'.1 * (A z.2 + B z'.2) ∂phaseLaw g β ρ ∂phaseLaw g β ρ
      ≤ ENNReal.ofReal Kc * (∫⁻ v, A v ∂em_vmeas β + ∫⁻ v, B v ∂em_vmeas β) := by
  haveI := em_prob_phase g β Cρ hβ ρ hρ
  have hinner : ∀ z : Phase g,
      ∫⁻ z', Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
          (fun _ => (1 : ℝ≥0∞)) z'.1 * (A z.2 + B z'.2) ∂phaseLaw g β ρ
        ≤ ENNReal.ofReal Kc * A z.2 + ENNReal.ofReal Kc * ∫⁻ v, B v ∂em_vmeas β := by
    intro z
    have hS : MeasurableSet {y : Position g | distance g z.1.val y.val ≤ 2 * b} :=
      measurableSet_le (em_dist_meas g z.1) measurable_const
    have hind : Measurable (Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
        (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hS
    have hm1 : ∫⁻ z', Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
          (fun _ => (1 : ℝ≥0∞)) z'.1 ∂phaseLaw g β ρ ≤ ENNReal.ofReal Kc := by
      rw [em_phase_mass g β Cρ hβ ρ hρ _ hind]
      exact hb1 z.1
    have hm2 : ∫⁻ z', Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
          (fun _ => (1 : ℝ≥0∞)) z'.1 * B z'.2 ∂phaseLaw g β ρ
        ≤ ENNReal.ofReal Kc * ∫⁻ v, B v ∂em_vmeas β := by
      rw [em_split g β Cρ hβ ρ hρ _ hind B hB]
      gcongr
      exact hb1 z.1
    have hmeasA : Measurable (fun z' : Phase g => Set.indicator
        {y : Position g | distance g z.1.val y.val ≤ 2 * b} (fun _ => (1 : ℝ≥0∞)) z'.1 * A z.2) :=
      (hind.comp measurable_fst).mul measurable_const
    have hI2 : ∫⁻ z', Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
          (fun _ => (1 : ℝ≥0∞)) z'.1 * A z.2 ∂phaseLaw g β ρ
        = (∫⁻ z', Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
          (fun _ => (1 : ℝ≥0∞)) z'.1 ∂phaseLaw g β ρ) * A z.2 :=
      lintegral_mul_const _ (hind.comp measurable_fst)
    simp_rw [mul_add]
    rw [lintegral_add_left hmeasA, hI2]
    exact add_le_add (by gcongr) hm2
  calc ∫⁻ z, ∫⁻ z', Set.indicator {y : Position g | distance g z.1.val y.val ≤ 2 * b}
          (fun _ => (1 : ℝ≥0∞)) z'.1 * (A z.2 + B z'.2) ∂phaseLaw g β ρ ∂phaseLaw g β ρ
      ≤ ∫⁻ z, (ENNReal.ofReal Kc * A z.2 + ENNReal.ofReal Kc * ∫⁻ v, B v ∂em_vmeas β)
          ∂phaseLaw g β ρ := lintegral_mono hinner
    _ = ENNReal.ofReal Kc * ∫⁻ v, A v ∂em_vmeas β + ENNReal.ofReal Kc * ∫⁻ v, B v ∂em_vmeas β := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, em_split_one g β Cρ hβ ρ hρ A hA]
    _ = ENNReal.ofReal Kc * (∫⁻ v, A v ∂em_vmeas β + ∫⁻ v, B v ∂em_vmeas β) := (mul_add _ _ _).symm

theorem em_Q2_fin (β : ℝ) (hβ : 0 < β) : em_Q2 β < ⊤ := by
  haveI := em_vmeas_prob β hβ
  have hI2 := em_second_fin β hβ
  have hA : ∫⁻ v, ENNReal.ofReal (2 * (1 + ‖v‖) ^ 2) ∂em_vmeas β < ⊤ := by
    have hpt : ∀ v : Pos, ENNReal.ofReal (2 * (1 + ‖v‖) ^ 2)
        ≤ ENNReal.ofReal 4 + ENNReal.ofReal 4 * ENNReal.ofReal (‖v‖ ^ 2) := by
      intro v
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖v‖ - 1)])
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI2⟩
  have hB : ∫⁻ v, ENNReal.ofReal (2 * ‖v‖ ^ 2) ∂em_vmeas β < ⊤ := by
    have hpt : ∀ v : Pos, ENNReal.ofReal (2 * ‖v‖ ^ 2) = ENNReal.ofReal 2 * ENNReal.ofReal (‖v‖ ^ 2) :=
      fun v => ENNReal.ofReal_mul (by norm_num)
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI2
  unfold em_Q2
  exact ENNReal.add_lt_top.2 ⟨hA, hB⟩

theorem em_Q3_fin (β : ℝ) (hβ : 0 < β) : em_Q3 β < ⊤ := by
  haveI := em_vmeas_prob β hβ
  have hI2 := em_second_fin β hβ
  set m : ℝ := (em_M1 β).toReal with hm
  have hM : em_M1 β = ENNReal.ofReal m :=
    (ENNReal.ofReal_toReal (ne_top_of_lt (em_M1_fin β hβ))).symm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hpt : ∀ v : Pos, (ENNReal.ofReal (1 + ‖v‖) + em_M1 β) * (ENNReal.ofReal (1 + ‖v‖) + em_M1 β)
      ≤ ENNReal.ofReal (3 * (1 + m ^ 2)) + ENNReal.ofReal 3 * ENNReal.ofReal (‖v‖ ^ 2) := by
    intro v
    have hx : 0 ≤ 1 + ‖v‖ := by positivity
    rw [hM, ← ENNReal.ofReal_add hx hm0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (‖v‖ - m), sq_nonneg (1 - m), sq_nonneg (1 - ‖v‖), norm_nonneg v]
  unfold em_Q3
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI2⟩

theorem em_sq_int (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (b Kc : ℝ) (φ : Pos → Pos → ℝ)
    (hφ0 : ∀ v v', 0 ≤ φ v v') (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖)
    (hφm : Measurable (fun p : Pos × Pos => φ p.1 p.2))
    (hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc) :
    ∫⁻ p, ENNReal.ofReal (em_pair g b φ p.1 p.2) ^ 2
        ∂((phaseLaw g β ρ).prod (phaseLaw g β ρ)) ≤ ENNReal.ofReal Kc * em_Q2 β := by
  haveI := em_prob_phase g β Cρ hβ ρ hρ
  have hmeas : Measurable (fun p : Phase g × Phase g => ENNReal.ofReal (em_pair g b φ p.1 p.2) ^ 2) :=
    (ENNReal.measurable_ofReal.comp (em_pair_meas g b φ hφm)).pow_const 2
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hn1 : Measurable (fun v : Pos => 1 + ‖v‖) := measurable_const.add continuous_norm.measurable
  have hA : Measurable (fun v : Pos => ENNReal.ofReal (2 * (1 + ‖v‖) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hn1.pow_const 2).const_mul 2)
  have hB : Measurable (fun v : Pos => ENNReal.ofReal (2 * ‖v‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.measurable.pow_const 2).const_mul 2)
  refine le_trans (lintegral_mono fun z => lintegral_mono fun z' =>
    em_sq_pointwise g b φ hφ0 hφ1 z z') ?_
  refine le_trans (em_two_fold g β Cρ hβ ρ hρ b Kc hb1 (fun v => ENNReal.ofReal (2 * (1 + ‖v‖) ^ 2))
    (fun v => ENNReal.ofReal (2 * ‖v‖ ^ 2)) hA hB) (le_of_eq ?_)
  rfl

theorem em_mean_prod (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (b Kc : ℝ) (φ : Pos → Pos → ℝ)
    (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖)
    (hφm : Measurable (fun p : Pos × Pos => φ p.1 p.2))
    (hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc)
    (hb2 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc) :
    ∫⁻ p, ENNReal.ofReal (em_pair g b φ p.1 p.2) ∂((phaseLaw g β ρ).prod (phaseLaw g β ρ))
      ≤ ENNReal.ofReal Kc * em_Mm β := by
  haveI := em_prob_phase g β Cρ hβ ρ hρ
  rw [lintegral_prod (fun p : Phase g × Phase g => ENNReal.ofReal (em_pair g b φ p.1 p.2))
    (ENNReal.measurable_ofReal.comp (em_pair_meas g b φ hφm)).aemeasurable]
  refine le_trans (lintegral_mono fun z => (em_K1 g β Cρ hβ ρ hρ b Kc φ hφ1 hb1 hb2).1 z) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold em_Mm
  refine le_of_eq (congrArg _ ?_)
  exact em_split_one g β Cρ hβ ρ hρ (fun v => ENNReal.ofReal (1 + ‖v‖) + em_M1 β) (em_weight_meas β)

theorem em_cube_int (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (Kc : ℝ) :
    ∫⁻ a : Phase g, (ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖a.2‖) + em_M1 β))
        * (ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖a.2‖) + em_M1 β)) ∂phaseLaw g β ρ
      ≤ ENNReal.ofReal Kc * ENNReal.ofReal Kc * em_Q3 β := by
  have hG : Measurable (fun v : Pos => (ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖v‖) + em_M1 β))
        * (ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖v‖) + em_M1 β))) :=
    ((measurable_const.mul (em_weight_meas β)).mul (measurable_const.mul (em_weight_meas β)))
  refine le_trans (le_of_eq (em_split_one g β Cρ hβ ρ hρ _ hG)) ?_
  have hc : ∀ v : Pos, (ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖v‖) + em_M1 β))
        * (ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖v‖) + em_M1 β))
      = ENNReal.ofReal Kc * ENNReal.ofReal Kc *
        ((ENNReal.ofReal (1 + ‖v‖) + em_M1 β) * (ENNReal.ofReal (1 + ‖v‖) + em_M1 β)) :=
    fun v => by ring
  simp_rw [hc]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  unfold em_Q3
  exact le_rfl

theorem em_mean_sum (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (b Kc : ℝ) (φ : Pos → Pos → ℝ)
    (hφ0 : ∀ v v', 0 ≤ φ v v') (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖)
    (hφm : Measurable (fun p : Pos × Pos => φ p.1 p.2))
    (hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc)
    (hb2 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc) (N : ℕ) :
    ∫⁻ Z : Config g N, ENNReal.ofReal (∑ i, ∑ j, em_Y (em_pair g b φ) i j Z)
        ∂Measure.pi (fun _ : Fin N => phaseLaw g β ρ)
      ≤ (N : ℝ≥0∞) * ((N : ℝ≥0∞) * (ENNReal.ofReal Kc * em_Mm β)) := by
  haveI := em_prob_phase g β Cρ hβ ρ hρ
  have hF0 := em_pair_nonneg g b φ hφ0
  have hFm := em_pair_meas g b φ hφm
  have hYnn : ∀ (i j : Fin N) (Z : Config g N), 0 ≤ em_Y (em_pair g b φ) i j Z :=
    fun i j Z => by unfold em_Y; split_ifs; exact le_rfl; exact hF0 _ _
  have hYm : ∀ i j : Fin N, Measurable (fun Z : Config g N => ENNReal.ofReal (em_Y (em_pair g b φ) i j Z)) :=
    fun i j => ENNReal.measurable_ofReal.comp (em_Y_meas _ hFm i j)
  have hsum : ∀ Z : Config g N, ENNReal.ofReal (∑ i, ∑ j, em_Y (em_pair g b φ) i j Z)
      = ∑ i, ∑ j, ENNReal.ofReal (em_Y (em_pair g b φ) i j Z) := by
    intro Z
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hYnn i j Z)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg (fun j _ => hYnn i j Z)
  simp only [hsum]
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hYm i j))]
  have hterm : ∀ i j : Fin N, ∫⁻ Z : Config g N, ENNReal.ofReal (em_Y (em_pair g b φ) i j Z)
      ∂Measure.pi (fun _ : Fin N => phaseLaw g β ρ) ≤ ENNReal.ofReal Kc * em_Mm β := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [em_Y]
    · have e : ∀ Z : Config g N, ENNReal.ofReal (em_Y (em_pair g b φ) i j Z)
          = ENNReal.ofReal (em_pair g b φ (Z i) (Z j)) := by
        intro Z; simp [em_Y, hij]
      simp_rw [e]
      have hm : Measurable (fun p : Phase g × Phase g => ENNReal.ofReal (em_pair g b φ p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp hFm
      rw [StopProofs.pi_pair_lintegral (fun _ : Fin N => phaseLaw g β ρ) i j hij
        (fun p => ENNReal.ofReal (em_pair g b φ p.1 p.2)) hm]
      exact em_mean_prod g β Cρ hβ ρ hρ b Kc φ hφ1 hφm hb1 hb2
  have hi : ∀ i : Fin N, ∫⁻ Z : Config g N, ∑ j, ENNReal.ofReal (em_Y (em_pair g b φ) i j Z)
      ∂Measure.pi (fun _ : Fin N => phaseLaw g β ρ) ≤ (N : ℝ≥0∞) * (ENNReal.ofReal Kc * em_Mm β) := by
    intro i
    rw [lintegral_finsetSum _ (fun j _ => hYm i j)]
    refine le_trans (Finset.sum_le_sum fun j _ => hterm i j) (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => hi i) (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem em_var_sum (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (b Kc : ℝ) (hKc : 0 ≤ Kc) (φ : Pos → Pos → ℝ)
    (hφ0 : ∀ v v', 0 ≤ φ v v') (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖)
    (hφm : Measurable (fun p : Pos × Pos => φ p.1 p.2))
    (hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc)
    (hb2 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal Kc) (N : ℕ) :
    evariance (fun Z : Config g N => ∑ i, ∑ j, em_Y (em_pair g b φ) i j Z)
        (Measure.pi (fun _ : Fin N => phaseLaw g β ρ))
      ≤ ENNReal.ofReal (4 * (N : ℝ) ^ 2 * (Kc * (em_Q2 β).toReal)
          + 4 * (N : ℝ) ^ 3 * (Kc * Kc * (em_Q3 β).toReal)) := by
  haveI := em_prob_phase g β Cρ hβ ρ hρ
  have hβ' := em_Q2_fin β hβ
  have hβ3 := em_Q3_fin β hβ
  have hD2 : 0 ≤ Kc * (em_Q2 β).toReal := mul_nonneg hKc ENNReal.toReal_nonneg
  have hD3 : 0 ≤ Kc * Kc * (em_Q3 β).toReal := mul_nonneg (mul_nonneg hKc hKc) ENNReal.toReal_nonneg
  have e2 : ENNReal.ofReal Kc * em_Q2 β = ENNReal.ofReal (Kc * (em_Q2 β).toReal) := by
    rw [ENNReal.ofReal_mul hKc, ENNReal.ofReal_toReal (ne_top_of_lt hβ')]
  have e3 : ENNReal.ofReal Kc * ENNReal.ofReal Kc * em_Q3 β
      = ENNReal.ofReal (Kc * Kc * (em_Q3 β).toReal) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hKc hKc), ENNReal.ofReal_mul hKc,
      ENNReal.ofReal_toReal (ne_top_of_lt hβ3)]
  exact em_var_pairs (phaseLaw g β ρ) (em_pair g b φ) (em_pair_nonneg g b φ hφ0)
    (em_pair_meas g b φ hφm) (Kc * (em_Q2 β).toReal) (Kc * Kc * (em_Q3 β).toReal) hD2 hD3
    (fun a => ENNReal.ofReal Kc * (ENNReal.ofReal (1 + ‖a.2‖) + em_M1 β))
    (fun a => (em_K1 g β Cρ hβ ρ hρ b Kc φ hφ1 hb1 hb2).1 a)
    (fun a => (em_K1 g β Cρ hβ ρ hρ b Kc φ hφ1 hb1 hb2).2 a)
    (le_trans (em_cube_int g β Cρ hβ ρ hρ Kc) (le_of_eq e3))
    (le_of_le_of_eq (em_sq_int g β Cρ hβ ρ hρ b Kc φ hφ0 hφ1 hφm hb1) e2)

theorem em_speed_eq {g : Geometry} {N : ℕ} (b : ℝ) (Z : Config g N) :
    encounterSpeed g b Z = ((N : ℝ) * b)⁻¹ *
      ∑ i, ∑ j, em_Y (em_pair g b (fun v v' => ‖v - v'‖)) i j Z := by
  unfold encounterSpeed
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp [em_Y]
  · simp [em_Y, em_pair, pairDist, configPos, h, Ne.symm h]
    try congr 1

theorem em_count_eq {g : Geometry} {N : ℕ} (b : ℝ) (Z : Config g N) :
    encounterCount g b Z = ((N : ℝ) * b)⁻¹ *
      ∑ i, ∑ j, em_Y (em_pair g b (fun _ _ => (1 : ℝ))) i j Z := by
  unfold encounterCount
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp [em_Y]
  · simp [em_Y, em_pair, pairDist, configPos, h, Ne.symm h]
    try congr 1

theorem em_pow_cube (b : ℝ) : (2 * b) ^ (3 : ℝ) = 8 * b ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

theorem em_mean_bound (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (Cb : ℝ) (hCb : 0 < Cb) (b : ℝ) (hb : 0 < b)
    (φ : Pos → Pos → ℝ) (hφ0 : ∀ v v', 0 ≤ φ v v') (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖)
    (hφm : Measurable (fun p : Pos × Pos => φ p.1 p.2))
    (hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal (Cb * (2 * b) ^ (3 : ℝ)))
    (hb2 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal (Cb * (2 * b) ^ (3 : ℝ)))
    (N : ℕ) (hN : 2 ≤ N) (C : ℝ) (hC : 8 * Cb * (em_Mm β).toReal ≤ C)
    (X : Config g N → ℝ) (hX : ∀ Z, X Z = ((N : ℝ) * b)⁻¹ * ∑ i, ∑ j, em_Y (em_pair g b φ) i j Z) :
    ∫⁻ Z, ENNReal.ofReal (X Z) ∂Measure.pi (fun _ : Fin N => phaseLaw g β ρ)
      ≤ ENNReal.ofReal (C * N * b ^ 2) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hbne : b ≠ 0 := ne_of_gt hb
  have hKc : 0 ≤ Cb * (2 * b) ^ (3 : ℝ) := mul_nonneg hCb.le (by positivity)
  have hc0 : 0 ≤ ((N : ℝ) * b)⁻¹ := inv_nonneg.2 (mul_nonneg hNpos.le hb.le)
  set Mr := (em_Mm β).toReal with hMr_def
  have hMr : em_Mm β = ENNReal.ofReal Mr :=
    (ENNReal.ofReal_toReal (ne_top_of_lt (em_Mm_fin β hβ))).symm
  have hbound := em_mean_sum g β Cρ hβ ρ hρ b (Cb * (2 * b) ^ (3 : ℝ)) φ hφ0 hφ1 hφm hb1 hb2 N
  calc ∫⁻ Z, ENNReal.ofReal (X Z) ∂Measure.pi (fun _ : Fin N => phaseLaw g β ρ)
      = ∫⁻ Z, ENNReal.ofReal ((N : ℝ) * b)⁻¹ * ENNReal.ofReal (∑ i, ∑ j, em_Y (em_pair g b φ) i j Z)
          ∂Measure.pi (fun _ : Fin N => phaseLaw g β ρ) :=
        lintegral_congr (fun Z => by rw [hX Z, ENNReal.ofReal_mul hc0])
    _ = ENNReal.ofReal ((N : ℝ) * b)⁻¹ * ∫⁻ Z, ENNReal.ofReal (∑ i, ∑ j, em_Y (em_pair g b φ) i j Z)
          ∂Measure.pi (fun _ : Fin N => phaseLaw g β ρ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((N : ℝ) * b)⁻¹ * ((N : ℝ≥0∞) * ((N : ℝ≥0∞)
          * (ENNReal.ofReal (Cb * (2 * b) ^ (3 : ℝ)) * em_Mm β))) := by gcongr
    _ = ENNReal.ofReal (((N : ℝ) * b)⁻¹ * ((N : ℝ) * ((N : ℝ) * (Cb * (2 * b) ^ (3 : ℝ) * Mr)))) := by
        rw [hMr, ← ENNReal.ofReal_natCast N, ENNReal.ofReal_mul hc0,
          ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_mul (Nat.cast_nonneg N),
          ENNReal.ofReal_mul hKc]
    _ ≤ ENNReal.ofReal (C * N * b ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [em_pow_cube]
        have key : ((N : ℝ) * b)⁻¹ * ((N : ℝ) * ((N : ℝ) * (Cb * (8 * b ^ 3) * Mr)))
            = 8 * Cb * Mr * ((N : ℝ) * b ^ 2) := by
          field_simp
          try ring
        rw [key]
        have h := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ (N : ℝ) * b ^ 2)
        linarith [show C * N * b ^ 2 = C * ((N : ℝ) * b ^ 2) by ring]

theorem em_var_bound (g : Geometry) (β Cρ : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (Cb : ℝ) (hCb : 0 < Cb) (b : ℝ) (hb : 0 < b)
    (φ : Pos → Pos → ℝ) (hφ0 : ∀ v v', 0 ≤ φ v v') (hφ1 : ∀ v v', φ v v' ≤ 1 + ‖v‖ + ‖v'‖)
    (hφm : Measurable (fun p : Pos × Pos => φ p.1 p.2))
    (hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal (Cb * (2 * b) ^ (3 : ℝ)))
    (hb2 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal (Cb * (2 * b) ^ (3 : ℝ)))
    (N : ℕ) (hN : 2 ≤ N) (C : ℝ) (hC2 : 32 * Cb * (em_Q2 β).toReal ≤ C)
    (hC3 : 256 * (Cb * Cb) * (em_Q3 β).toReal ≤ C)
    (X : Config g N → ℝ) (hX : ∀ Z, X Z = ((N : ℝ) * b)⁻¹ * ∑ i, ∑ j, em_Y (em_pair g b φ) i j Z) :
    evariance X (Measure.pi (fun _ : Fin N => phaseLaw g β ρ))
      ≤ ENNReal.ofReal (C * (b + N * b ^ 4)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hbne : b ≠ 0 := ne_of_gt hb
  have hKc : 0 ≤ Cb * (2 * b) ^ (3 : ℝ) := mul_nonneg hCb.le (by positivity)
  have hfun : X = fun Z => ((N : ℝ) * b)⁻¹ * ∑ i, ∑ j, em_Y (em_pair g b φ) i j Z := funext hX
  have hv := em_var_sum g β Cρ hβ ρ hρ b (Cb * (2 * b) ^ (3 : ℝ)) hKc φ hφ0 hφ1 hφm hb1 hb2 N
  rw [hfun, evariance_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hv zero_le) ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [em_pow_cube]
  have key : ((N : ℝ) * b)⁻¹ ^ 2 * (4 * (N : ℝ) ^ 2 * (Cb * (8 * b ^ 3) * (em_Q2 β).toReal)
      + 4 * (N : ℝ) ^ 3 * (Cb * (8 * b ^ 3) * (Cb * (8 * b ^ 3)) * (em_Q3 β).toReal))
      = 32 * Cb * (em_Q2 β).toReal * b + 256 * (Cb * Cb) * (em_Q3 β).toReal * ((N : ℝ) * b ^ 4) := by
    field_simp
    try ring
  rw [key]
  have hNb4 : (0 : ℝ) ≤ (N : ℝ) * b ^ 4 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hC2 hb.le
  have h2 := mul_le_mul_of_nonneg_right hC3 hNb4
  nlinarith [h1, h2]

theorem encounter_moments_proof (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ b : ℝ, 0 < b → b ≤ (N:ℝ)^(-(1/2 : ℝ)) →
        (∫⁻ Z, ENNReal.ofReal (encounterSpeed g b Z) ∂initialLaw g β ρ N ≤
          ENNReal.ofReal (C * N * b^2)) ∧
        (∫⁻ Z, ENNReal.ofReal (encounterCount g b Z) ∂initialLaw g β ρ N ≤
          ENNReal.ofReal (C * N * b^2)) ∧
        (evariance (fun Z : Config g N => encounterSpeed g b Z) (initialLaw g β ρ N) ≤
          ENNReal.ofReal (C * (b + N * b^4))) ∧
        (evariance (fun Z : Config g N => encounterCount g b Z) (initialLaw g β ρ N) ≤
          ENNReal.ofReal (C * (b + N * b^4))) := by
  obtain ⟨Cb, hCb, hball⟩ := em_ball' g hg Cρ hCρ
  have hMr0 : 0 ≤ (em_Mm β).toReal := ENNReal.toReal_nonneg
  have hQ2 : 0 ≤ (em_Q2 β).toReal := ENNReal.toReal_nonneg
  have hQ3 : 0 ≤ (em_Q3 β).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ 8 * Cb * (em_Mm β).toReal := mul_nonneg (mul_nonneg (by norm_num) hCb.le) hMr0
  have h2 : 0 ≤ 32 * Cb * (em_Q2 β).toReal := mul_nonneg (mul_nonneg (by norm_num) hCb.le) hQ2
  have h3 : 0 ≤ 256 * (Cb * Cb) * (em_Q3 β).toReal :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCb.le hCb.le)) hQ3
  refine ⟨1 + 8 * Cb * (em_Mm β).toReal + 32 * Cb * (em_Q2 β).toReal
    + 256 * (Cb * Cb) * (em_Q3 β).toReal, by linarith, ?_⟩
  intro ρ hρ N hN b hb _hbN
  have hb1 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal (Cb * (2 * b) ^ (3 : ℝ)) :=
    fun x => hball ρ hρ (2 * b) (by positivity) x
  have hb2 : ∀ x : Position g, ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ 2 * b}
      (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ ≤ ENNReal.ofReal (Cb * (2 * b) ^ (3 : ℝ)) := by
    intro x
    have e : ∫⁻ y, Set.indicator {y : Position g | distance g y.val x.val ≤ 2 * b}
        (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ
        = ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
        (fun _ => (1 : ℝ≥0∞)) y ∂mu g ρ :=
      lintegral_congr (fun y => by
        simp only [Set.indicator_apply, Set.mem_setOf_eq, GreenProofs.gf_symm g y.val x.val])
    rw [e]
    exact hb1 x
  have hφs0 : ∀ v v' : Pos, 0 ≤ ‖v - v'‖ := fun v v' => norm_nonneg _
  have hφs1 : ∀ v v' : Pos, ‖v - v'‖ ≤ 1 + ‖v‖ + ‖v'‖ := fun v v' => by
    have := norm_sub_le v v'
    linarith [norm_nonneg v, norm_nonneg v']
  have hφsm : Measurable (fun p : Pos × Pos => ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm.measurable
  have hφc0 : ∀ v v' : Pos, (0 : ℝ) ≤ (fun _ _ => (1 : ℝ)) v v' := fun _ _ => zero_le_one
  have hφc1 : ∀ v v' : Pos, (fun _ _ => (1 : ℝ)) v v' ≤ 1 + ‖v‖ + ‖v'‖ := fun v v' => by
    linarith [norm_nonneg v, norm_nonneg v']
  have hφcm : Measurable (fun p : Pos × Pos => (fun _ _ => (1 : ℝ)) p.1 p.2) := measurable_const
  have hC1 : 8 * Cb * (em_Mm β).toReal ≤ 1 + 8 * Cb * (em_Mm β).toReal + 32 * Cb * (em_Q2 β).toReal
      + 256 * (Cb * Cb) * (em_Q3 β).toReal := by linarith
  have hC2 : 32 * Cb * (em_Q2 β).toReal ≤ 1 + 8 * Cb * (em_Mm β).toReal + 32 * Cb * (em_Q2 β).toReal
      + 256 * (Cb * Cb) * (em_Q3 β).toReal := by linarith
  have hC3 : 256 * (Cb * Cb) * (em_Q3 β).toReal ≤ 1 + 8 * Cb * (em_Mm β).toReal
      + 32 * Cb * (em_Q2 β).toReal + 256 * (Cb * Cb) * (em_Q3 β).toReal := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold initialLaw
    exact em_mean_bound g β Cρ hβ ρ hρ Cb hCb b hb (fun v v' => ‖v - v'‖) hφs0 hφs1 hφsm hb1 hb2
      N hN _ hC1 (fun Z => encounterSpeed g b Z) (fun Z => em_speed_eq b Z)
  · unfold initialLaw
    exact em_mean_bound g β Cρ hβ ρ hρ Cb hCb b hb (fun _ _ => (1 : ℝ)) hφc0 hφc1 hφcm hb1 hb2
      N hN _ hC1 (fun Z => encounterCount g b Z) (fun Z => em_count_eq b Z)
  · unfold initialLaw
    exact em_var_bound g β Cρ hβ ρ hρ Cb hCb b hb (fun v v' => ‖v - v'‖) hφs0 hφs1 hφsm hb1 hb2
      N hN _ hC2 hC3 (fun Z => encounterSpeed g b Z) (fun Z => em_speed_eq b Z)
  · unfold initialLaw
    exact em_var_bound g β Cρ hβ ρ hρ Cb hCb b hb (fun _ _ => (1 : ℝ)) hφc0 hφc1 hφcm hb1 hb2
      N hN _ hC2 hC3 (fun Z => encounterCount g b Z) (fun Z => em_count_eq b Z)
end ThermalChaos.PathsProofs
