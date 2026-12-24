module

public import ThermalChaos.Setting.EquilibriumDefs
public import ThermalChaos.Infra.Torus.Bounds
public import ThermalChaos.Infra.Torus.Green
public import ThermalChaos.Setting.GeometryProofs

/-! Part E, block EB: regularity of the potential `potential g ρ = ∫ green(x−y) dμ` for a bounded density
(plan `harness/blueprint/E-PROOFS.md` section 4, statements `harness/blueprint/lean/EquilibriumProofs.lean` EB1–EB3).
This file: kernel bounds of `green` and its gradient away from the singular set. -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open MeasureTheory Set
open scoped ENNReal

/-- Kernel bounds: `|G(w)| ≤ K (1 + d(w)⁻¹)` and `‖∇G(w)‖ ≤ K (1 + d(w)^(-2))` off the singular set, with `d = distance g · 0`. -/
theorem eb_green_bounds (g : Geometry) (hg : ValidGeometry g) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : Pos, w ∉ singularSet g →
      |green g w| ≤ K * (1 + (distance g w 0)⁻¹) ∧
      ‖gradient (green g) w‖ ≤ K * (1 + (distance g w 0) ^ (-2 : ℝ)) := by
  cases g with
  | torus =>
    obtain ⟨C, hC, h⟩ := GreenProofs.gc_torus_bounds
    refine ⟨C, hC, fun w hw => ?_⟩
    obtain ⟨-, h1, h2, -⟩ := h w hw
    exact ⟨h1, h2⟩
  | trap ω =>
    refine ⟨1, one_pos, fun w hw => ?_⟩
    have hw0 : w ≠ 0 := by simpa [singularSet] using hw
    obtain ⟨hgr, -⟩ := GreenProofs.gc_trap_bounds w hw0
    have hd : distance (.trap ω) w 0 = ‖w‖ := by simp [distance]
    have hG : green (.trap ω) w = ‖w‖⁻¹ := rfl
    have hn : ‖gradient (green (.trap ω)) w‖ = ‖w‖ ^ (-2 : ℝ) := by
      show ‖gradient invRadius w‖ = _
      rw [hgr, norm_smul, norm_neg, norm_pow, norm_inv, norm_norm,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
      have : 0 < ‖w‖ := norm_pos_iff.2 hw0
      field_simp
    rw [hd, hG, hn]
    have h1 : 0 ≤ ‖w‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    have h2 : 0 ≤ ‖w‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    constructor
    · rw [abs_of_nonneg h1]; linarith
    · linarith

theorem eb_seg_hyper (h : Pos) : ∃ n : Pos, n ≠ 0 ∧ inner ℝ n h = 0 := by
  have hdim : Module.finrank ℝ (Submodule.span ℝ {h})ᗮ ≠ 0 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {h})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {h}) ≤ 1 := by
      simpa using finrank_span_le_card ({h} : Set Pos)
    have h3 : Module.finrank ℝ Pos = 3 := by simp
    omega
  have hbot : (Submodule.span ℝ {h})ᗮ ≠ ⊥ := fun hb => hdim (by rw [hb]; simp)
  obtain ⟨n, hn, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine ⟨n, hne, ?_⟩
  have := (Submodule.mem_orthogonal _ _).1 hn h (Submodule.mem_span_singleton_self h)
  rw [real_inner_comm]
  exact this

theorem eb_seg_null (a h : Pos) : volume {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, y = a + t • h} = 0 := by
  obtain ⟨n, hn0, hnh⟩ := eb_seg_hyper h
  have hKtop : (ℝ ∙ n)ᗮ ≠ ⊤ := by
    intro htop
    have hnn : n ∈ (ℝ ∙ n)ᗮ := by rw [htop]; trivial
    have := (Submodule.mem_orthogonal _ _).1 hnn n (Submodule.mem_span_singleton_self n)
    exact hn0 (inner_self_eq_zero.1 this)
  have hK0 : volume (((ℝ ∙ n)ᗮ : Submodule ℝ Pos) : Set Pos) = 0 :=
    Measure.addHaar_submodule volume _ hKtop
  have hsub : {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, y = a + t • h} ⊆
      (fun y => y + -a) ⁻¹' (((ℝ ∙ n)ᗮ : Submodule ℝ Pos) : Set Pos) := by
    rintro y ⟨t, -, rfl⟩
    show a + t • h + -a ∈ (ℝ ∙ n)ᗮ
    rw [show a + t • h + -a = t • h by abel, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_smul_right, hnh, mul_zero]
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  exact hK0

theorem eb_lattice_countable : lattice.Countable := by
  have hsub : lattice ⊆ Set.range (fun k : Fin 3 → ℤ => (WithLp.toLp 2 (fun i => (k i : ℝ)) : Pos)) := by
    intro x hx
    choose n hn using hx
    exact ⟨n, by ext i; simp [hn]⟩
  exact (Set.countable_range _).mono hsub

/-- The exceptional set of a segment (`x + t h - y` singular for some `t ∈ [0,1]`) is null. -/
theorem eb_exc_null (g : Geometry) (x h : Pos) :
    volume {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, x + t • h - y ∈ singularSet g} = 0 := by
  cases g with
  | torus =>
    have hsub : {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, x + t • h - y ∈ singularSet .torus} ⊆
        ⋃ k ∈ lattice, {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, y = (x - k) + t • h} := by
      rintro y ⟨t, ht, hk⟩
      simp only [mem_iUnion]
      exact ⟨x + t • h - y, hk, t, ht, by abel⟩
    refine measure_mono_null hsub ?_
    rw [measure_biUnion_null_iff eb_lattice_countable]
    intro k _
    exact eb_seg_null _ _
  | trap ω =>
    have hsub : {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, x + t • h - y ∈ singularSet (.trap ω)} ⊆
        {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, y = x + t • h} := by
      rintro y ⟨t, ht, hk⟩
      refine ⟨t, ht, ?_⟩
      have : x + t • h - y = 0 := hk
      exact (sub_eq_zero.1 this).symm
    exact measure_mono_null hsub (eb_seg_null _ _)

theorem eb_lattice_closed : IsClosed lattice := by
  have : lattice = ⋂ i : Fin 3, (fun x : Pos => x i) ⁻¹' (Set.range (Int.cast : ℤ → ℝ)) := by
    ext x
    simp only [lattice, mem_setOf_eq, mem_iInter, mem_preimage, mem_range]
    constructor
    · intro hx i
      obtain ⟨n, hn⟩ := hx i
      exact ⟨n, hn.symm⟩
    · intro hx i
      obtain ⟨n, hn⟩ := hx i
      exact ⟨n, hn.symm⟩
  rw [this]
  exact isClosed_iInter fun i => (Int.isClosedEmbedding_coe_real.isClosed_range).preimage (by fun_prop)

/-- Off the singular set the Green function is `C²` (torus: smooth on the open complement of the lattice; trap: `invRadius`). -/
theorem eb_green_cdAt (g : Geometry) {q : Pos} (hq : q ∉ singularSet g) : ContDiffAt ℝ 2 (green g) q := by
  cases g with
  | torus =>
    have hopen : IsOpen (lattice : Set Pos)ᶜ := eb_lattice_closed.isOpen_compl
    have hs := (GreenProofs.gb_torusGreen_spec.smooth.mono (subset_refl _))
    exact ((hs.contDiffAt (hopen.mem_nhds hq))).of_le (by simp)
  | trap ω =>
    have hq0 : q ≠ 0 := by simpa [singularSet] using hq
    exact (GreenProofs.gc_invRadius_smooth.contDiffAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hq0)))

theorem eb_deriv_line (g : Geometry) (x h y : Pos) (s : ℝ)
    (hq : x + s • h - y ∉ singularSet g) :
    HasDerivAt (fun r : ℝ => green g (x + r • h - y))
      (inner ℝ (gradient (green g) (x + s • h - y)) h) s := by
  have hG : HasFDerivAt (green g) (fderiv ℝ (green g) (x + s • h - y)) (x + s • h - y) :=
    ((eb_green_cdAt g hq).differentiableAt (by norm_num)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => x + r • h - y) h s := by
    simpa using (((hasDerivAt_id s).smul_const h).const_add x).sub_const y
  have hc := hG.comp_hasDerivAt s hline
  rw [show (inner ℝ (gradient (green g) (x + s • h - y)) h) = fderiv ℝ (green g) (x + s • h - y) h from
    InnerProductSpace.toDual_symm_apply]
  exact hc

/-- FTC along a segment for a point `y` whose segment avoids the singular set. -/
theorem eb_ftc_point (g : Geometry) (x h y : Pos)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, x + t • h - y ∉ singularSet g) :
    green g (x + h - y) - green g (x - y) =
      ∫ t in (0:ℝ)..1, inner ℝ (gradient (green g) (x + t • h - y)) h := by
  have hcont : ContinuousOn (fun t : ℝ => inner ℝ (gradient (green g) (x + t • h - y)) h) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hcd := eb_green_cdAt g (hy t ht)
    have hgrad : ContinuousAt (gradient (green g)) (x + t • h - y) := by
      have hf : ContinuousAt (fderiv ℝ (green g)) (x + t • h - y) :=
        (hcd.fderiv_right (m := 1) (by norm_num)).continuousAt
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.continuousAt.comp hf
    have hin : Continuous (fun v : Pos => inner ℝ v h) := continuous_id.inner continuous_const
    have haff : ContinuousAt (fun r : ℝ => x + r • h - y) t :=
      (show Continuous (fun r : ℝ => x + r • h - y) by fun_prop).continuousAt
    have hgrad' : ContinuousAt (fun r : ℝ => gradient (green g) (x + r • h - y)) t :=
      ContinuousAt.comp (g := gradient (green g)) (f := fun r : ℝ => x + r • h - y) (x := t) hgrad haff
    exact (hin.continuousAt.comp hgrad').continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => inner ℝ (gradient (green g) (x + t • h - y)) h) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa [uIcc_of_le zero_le_one] using hcont)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => green g (x + r • h - y))
    (f' := fun t : ℝ => inner ℝ (gradient (green g) (x + t • h - y)) h)
    (fun t ht => eb_deriv_line g x h y t (by
      rw [uIcc_of_le zero_le_one] at ht; exact hy t ht)) hint
  rw [key]
  simp

theorem eb_green_measurable (g : Geometry) : Measurable (green g) := by
  cases g with
  | torus => exact GreenProofs.gb_torusGreen_spec.measurable
  | trap ω => exact measurable_norm.inv

theorem eb_grad_measurable (g : Geometry) : Measurable (gradient (green g)) :=
  (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp (measurable_fderiv (𝕜 := ℝ) (f := green g))

/-- The distance from a point of `Pos` to `y` may be computed from the wrapped point. -/
theorem eb_dist_wrap (g : Geometry) (z y : Pos) :
    distance g (z - y) 0 = distance g ((wrap g z).val - y) 0 := by
  cases g with
  | trap ω => rfl
  | torus =>
    have hk : z - (wrap .torus z).val ∈ lattice := by
      intro i
      refine ⟨⌊z i⌋, ?_⟩
      simp [wrap, wrapVec]
    have hdec : z - y = ((wrap .torus z).val - y) + (z - (wrap .torus z).val) := by abel
    rw [hdec, GreenProofs.ga_distance_lattice_invariant _ _ _ hk]

theorem eb_row_pt (g : Geometry) (hg : ValidGeometry g) (s : ℝ) (hs0 : 0 ≤ s) (hs3 : s < 3) (M : ℝ) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g M ρ → ∀ z : Pos,
      Integrable (fun y : Position g => (distance g (z - y.val) 0) ^ (-s)) (mu g ρ) ∧
      (∫ y, (distance g (z - y.val) 0) ^ (-s) ∂mu g ρ) ≤ B := by
  obtain ⟨B, hB, h⟩ := GreenProofs.gc_row_power_general g hg s hs0 hs3 M hM
  refine ⟨B, hB, fun ρ hρ z => ?_⟩
  have key : (fun y : Position g => (distance g (z - y.val) 0) ^ (-s)) =
      (fun y : Position g => (distance g ((wrap g z).val - y.val) 0) ^ (-s)) := by
    funext y
    rw [eb_dist_wrap g z y.val]
  rw [key]
  exact h ρ hρ (wrap g z)

theorem eb_sing_countable (g : Geometry) : (singularSet g).Countable := by
  cases g with
  | torus => exact eb_lattice_countable
  | trap ω => exact Set.countable_singleton 0

theorem eb_posdom_meas (g : Geometry) : MeasurableSet (positionDomain g) := by
  cases g with
  | torus => exact (GreenProofs.ga_cell).1
  | trap ω => exact MeasurableSet.univ

/-- A countable set of `Pos` is avoided `positionMeasure`-a.e. -/
theorem eb_ae_pos (g : Geometry) (E : Set Pos) (hnull : volume E = 0) :
    ∀ᵐ y ∂(positionMeasure g), y.val ∉ E := by
  rw [ae_iff]
  have hemb := (MeasurableEmbedding.subtypeVal (eb_posdom_meas g))
  have : {a : Position g | ¬ a.val ∉ E} = Subtype.val ⁻¹' E := by ext a; simp
  rw [this, positionMeasure, hemb.comap_apply]
  exact measure_mono_null (Set.image_preimage_subset _ _) hnull

/-- A countable set of `Pos` is avoided `mu`-a.e. (`mu ≪ positionMeasure`). -/
theorem eb_ae_mu (g : Geometry) (ρ : Position g → ℝ) (E : Set Pos) (hnull : volume E = 0) :
    ∀ᵐ y ∂(mu g ρ), y.val ∉ E :=
  (withDensity_absolutelyContinuous _ _).ae_le (eb_ae_pos g E hnull)

theorem eb_mu_finite (g : Geometry) (C : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) :
    IsFiniteMeasure (mu g ρ) := by
  constructor
  have hnn : 0 ≤ᵐ[positionMeasure g] ρ := hρ.2.1.mono fun x hx => hx.1
  rw [mu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ.2.2.1 hnn, hρ.2.2.2]
  exact ENNReal.ofReal_lt_top

theorem eb_int_green (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (z : Pos) :
    Integrable (fun y : Position g => green g (z - y.val)) (mu g ρ) := by
  have := eb_mu_finite g C ρ hρ
  obtain ⟨K, hK, hb⟩ := eb_green_bounds g hg
  obtain ⟨B, -, hrow⟩ := eb_row_pt g hg 1 (by norm_num) (by norm_num) C hC
  have hint : Integrable (fun y : Position g => (distance g (z - y.val) 0) ^ (-(1:ℝ))) (mu g ρ) :=
    (hrow ρ hρ z).1
  have hbound := ((integrable_const (1:ℝ)).add hint).const_mul K
  refine hbound.mono' ((eb_green_measurable g).comp (measurable_const.sub measurable_subtype_coe)).aestronglyMeasurable ?_
  filter_upwards [eb_ae_mu g ρ ((fun s => z - s) '' singularSet g) (((eb_sing_countable g).image _).measure_zero volume)] with y hy
  have hn : z - y.val ∉ singularSet g := fun h => hy ⟨z - y.val, h, by abel⟩
  have h1 := (hb (z - y.val) hn).1
  show ‖green g (z - y.val)‖ ≤ K * (1 + distance g (z - y.val) 0 ^ (-(1:ℝ)))
  rw [Real.norm_eq_abs, Real.rpow_neg_one]
  exact h1

theorem eb_int_grad (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (z : Pos) :
    Integrable (fun y : Position g => gradient (green g) (z - y.val)) (mu g ρ) := by
  have := eb_mu_finite g C ρ hρ
  obtain ⟨K, hK, hb⟩ := eb_green_bounds g hg
  obtain ⟨B, -, hrow⟩ := eb_row_pt g hg 2 (by norm_num) (by norm_num) C hC
  have hint : Integrable (fun y : Position g => (distance g (z - y.val) 0) ^ (-(2:ℝ))) (mu g ρ) :=
    (hrow ρ hρ z).1
  have hbound := ((integrable_const (1:ℝ)).add hint).const_mul K
  refine hbound.mono' ((eb_grad_measurable g).comp (measurable_const.sub measurable_subtype_coe)).aestronglyMeasurable ?_
  filter_upwards [eb_ae_mu g ρ ((fun s => z - s) '' singularSet g) (((eb_sing_countable g).image _).measure_zero volume)] with y hy
  have hn : z - y.val ∉ singularSet g := fun h => hy ⟨z - y.val, h, by abel⟩
  have h1 := (hb (z - y.val) hn).2
  show ‖gradient (green g) (z - y.val)‖ ≤ K * (1 + distance g (z - y.val) 0 ^ (-(2:ℝ)))
  exact h1

theorem eb_dist_meas (g : Geometry) : Measurable (fun q : Pos => distance g q (0 : Pos)) := by
  cases g with
  | torus => exact measurable_norm.comp (GreenProofs.gc_nearRep_measurable.comp (measurable_id.sub_const _))
  | trap ω => exact measurable_norm.comp (measurable_id.sub_const _)

theorem eb_dist_nonneg (g : Geometry) (a : Pos) : 0 ≤ distance g a (0 : Pos) := by
  cases g <;> simp [distance, norm_nonneg]

/-- Continuity of the segment integrand for a good `y`. -/
theorem eb_cont_seg (g : Geometry) (x h y : Pos)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, x + t • h - y ∉ singularSet g) :
    ContinuousOn (fun t : ℝ => inner ℝ (gradient (green g) (x + t • h - y)) h) (uIcc 0 1) := by
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hcd := eb_green_cdAt g (hy t ht)
  have hgrad : ContinuousAt (gradient (green g)) (x + t • h - y) := by
    have hf : ContinuousAt (fderiv ℝ (green g)) (x + t • h - y) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.continuousAt.comp hf
  have haff : ContinuousAt (fun r : ℝ => x + r • h - y) t :=
    (show Continuous (fun r : ℝ => x + r • h - y) by fun_prop).continuousAt
  have hgrad' : ContinuousAt (fun r : ℝ => gradient (green g) (x + r • h - y)) t :=
    ContinuousAt.comp (g := gradient (green g)) (f := fun r : ℝ => x + r • h - y) (x := t) hgrad haff
  have hin : Continuous (fun v : Pos => inner ℝ v h) := continuous_id.inner continuous_const
  exact (hin.continuousAt.comp hgrad').continuousWithinAt

theorem eb_row_lint (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ z : Pos,
      ∫⁻ y : Position g, ENNReal.ofReal (distance g (z - y.val) 0 ^ (-(2:ℝ))) ∂mu g ρ ≤ ENNReal.ofReal B := by
  obtain ⟨B, -, hrow⟩ := eb_row_pt g hg 2 (by norm_num) (by norm_num) C hC
  refine ⟨B, fun ρ hρ z => ?_⟩
  have hnn : 0 ≤ᵐ[mu g ρ] fun y : Position g => distance g (z - y.val) 0 ^ (-(2:ℝ)) :=
    Filter.Eventually.of_forall fun y => Real.rpow_nonneg (eb_dist_nonneg g _) _
  rw [← ofReal_integral_eq_lintegral_ofReal (hrow ρ hρ z).1 hnn]
  exact ENNReal.ofReal_le_ofReal (hrow ρ hρ z).2

theorem eb_meas_pd (g : Geometry) (x h : Pos) :
    Measurable (fun p : Position g × ℝ => distance g (x + p.2 • h - p.1.val) (0 : Pos)) :=
  (eb_dist_meas g).comp (Measurable.sub (measurable_const.add (measurable_snd.smul_const h))
    (measurable_subtype_coe.comp measurable_fst))

theorem eb_prod_lint (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (x h : Pos) :
    ∃ B : ℝ, ∫⁻ p, ENNReal.ofReal (distance g (x + p.2 • h - p.1.val) 0 ^ (-(2:ℝ)))
      ∂((mu g ρ).prod (volume.restrict (Ioc (0:ℝ) 1))) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB⟩ := eb_row_lint g hg C hC
  have := eb_mu_finite g C ρ hρ
  refine ⟨B, ?_⟩
  have hmeas : Measurable (fun p : Position g × ℝ =>
      ENNReal.ofReal (distance g (x + p.2 • h - p.1.val) 0 ^ (-(2:ℝ)))) :=
    ENNReal.measurable_ofReal.comp ((eb_meas_pd g x h).pow_const _)
  rw [lintegral_prod _ hmeas.aemeasurable, lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ t, ∫⁻ y : Position g, ENNReal.ofReal (distance g (x + t • h - y.val) 0 ^ (-(2:ℝ)))
          ∂(mu g ρ) ∂(volume.restrict (Ioc (0:ℝ) 1))
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal B ∂(volume.restrict (Ioc (0:ℝ) 1)) :=
          lintegral_mono fun t => hB ρ hρ (x + t • h)
    _ = ENNReal.ofReal B := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
          simp

theorem eb_prod_integrable (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (x h : Pos) :
    Integrable (fun p : Position g × ℝ => inner ℝ (gradient (green g) (x + p.2 • h - p.1.val)) h)
      ((mu g ρ).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have hfin := eb_mu_finite g C ρ hρ
  have hνfin : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨K, hK, hb⟩ := eb_green_bounds g hg
  obtain ⟨B, hBlint⟩ := eb_prod_lint g hg C hC ρ hρ x h
  have hmeasD : Measurable (fun p : Position g × ℝ => distance g (x + p.2 • h - p.1.val) 0 ^ (-(2:ℝ))) :=
    (eb_meas_pd g x h).pow_const _
  have hD : Integrable (fun p : Position g × ℝ => distance g (x + p.2 • h - p.1.val) 0 ^ (-(2:ℝ)))
      ((mu g ρ).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine ⟨hmeasD.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      Real.rpow_nonneg (eb_dist_nonneg g _) _)]
    exact lt_of_le_of_lt hBlint ENNReal.ofReal_lt_top
  have hbound : Integrable (fun p : Position g × ℝ => K * (1 + distance g (x + p.2 • h - p.1.val) 0 ^ (-(2:ℝ))) * ‖h‖)
      ((mu g ρ).prod (volume.restrict (Ioc (0:ℝ) 1))) :=
    (((integrable_const (1:ℝ)).add hD).const_mul K).mul_const ‖h‖
  have hmeasI : Measurable (fun p : Position g × ℝ =>
      inner ℝ (gradient (green g) (x + p.2 • h - p.1.val)) h) :=
    (continuous_id.inner continuous_const).measurable.comp
      ((eb_grad_measurable g).comp (Measurable.sub (measurable_const.add (measurable_snd.smul_const h))
        (measurable_subtype_coe.comp measurable_fst)))
  refine hbound.mono' hmeasI.aestronglyMeasurable ?_
  have hexc : ∀ᵐ y ∂(mu g ρ), y.val ∉ {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, x + t • h - y ∈ singularSet g} :=
    eb_ae_mu g ρ _ (eb_exc_null g x h)
  have hae : ∀ᵐ p ∂((mu g ρ).prod (volume.restrict (Ioc (0:ℝ) 1))),
      p.1.val ∉ {y : Pos | ∃ t ∈ Icc (0:ℝ) 1, x + t • h - y ∈ singularSet g} :=
    (Measure.quasiMeasurePreserving_fst).ae hexc
  have hae2 : ∀ᵐ p ∂((mu g ρ).prod (volume.restrict (Ioc (0:ℝ) 1))), p.2 ∈ Ioc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae, hae2] with p hp1 hp2
  have hn : x + p.2 • h - p.1.val ∉ singularSet g := fun hs => hp1 ⟨p.2, Ioc_subset_Icc_self hp2, hs⟩
  have hb1 := (hb _ hn).2
  calc ‖inner ℝ (gradient (green g) (x + p.2 • h - p.1.val)) h‖
      ≤ ‖gradient (green g) (x + p.2 • h - p.1.val)‖ * ‖h‖ := norm_inner_le_norm _ _
    _ ≤ K * (1 + distance g (x + p.2 • h - p.1.val) 0 ^ (-(2:ℝ))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)

/-- EB2. Fundamental theorem along segments for the potential. -/
theorem eb_segment (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (x h : Pos) :
    potential g ρ (x + h) - potential g ρ x =
      ∫ t in (0 : ℝ)..1, inner ℝ (∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) h := by
  have hI : ∀ z : Pos, Integrable (fun y : Position g => green g (z - y.val)) (mu g ρ) :=
    fun z => eb_int_green g hg C hC ρ hρ z
  have hF := eb_prod_integrable g hg C hC ρ hρ x h
  have := eb_mu_finite g C ρ hρ
  unfold potential
  rw [← integral_sub (hI (x + h)) (hI x), intervalIntegral.integral_of_le zero_le_one]
  have hL : ∫ y : Position g, (green g (x + h - y.val) - green g (x - y.val)) ∂mu g ρ =
      ∫ y : Position g, (∫ t in Ioc (0:ℝ) 1, inner ℝ (gradient (green g) (x + t • h - y.val)) h) ∂mu g ρ := by
    apply integral_congr_ae
    filter_upwards [eb_ae_mu g ρ _ (eb_exc_null g x h)] with y hy
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact eb_ftc_point g x h y.val (fun t ht hmem => hy ⟨t, ht, hmem⟩)
  rw [hL, integral_integral_swap hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have key := integral_inner (𝕜 := ℝ) (eb_int_grad g hg C hC ρ hρ (x + t • h)) h
  simp only [real_inner_comm] at key ⊢
  exact key

end ThermalChaos.EquilibriumProofs
