module

public import VPFPChaos.Limit.Translate
public import VPFPChaos.Limit.Nonlinear

/-!
# Group R, part 1: translation bound (blueprint `LIMIT.md`, R1)

Translation estimates for the nonlinear solution: `‖h_t(· + ξ) - h_t‖_B ≤ C |ξ| t^{-3/2}`.
This file starts with the shift invariance of the cell integral (Bochner version), which gives
the translation identity for the field `fieldOf`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Shift invariance of the cell integral of a `G`-periodic function: the cell integral of
`F (· - s)` equals that of `F`. -/
theorem cell_shift_integral (G : Geometry) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Pos → E) (hper : ∀ y ∈ G.periods, ∀ x, F (x + y) = F x) (s : Pos) :
    ∫ x in G.cell, F (x - s) = ∫ x in G.cell, F x := by
  cases G with
  | whole =>
    have hc : Geometry.cell Geometry.whole = Set.univ := rfl
    rw [hc, Measure.restrict_univ]
    exact integral_sub_right_eq_self F s
  | torus =>
    have hcellE : Geometry.cell Geometry.torus = {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} := by
      ext z
      simp [Geometry.cell, Set.mem_Ico]
    have hA := box_isAddFundamentalDomain (fun _ => Set.Ico (0 : ℝ) 1) (fun _ => measurableSet_Ico)
      (fun i t => exists_unique_shift_Ico 0 1 t (by norm_num))
    have hB := box_isAddFundamentalDomain (fun i => Set.Ico (-s i) (-s i + 1))
      (fun _ => measurableSet_Ico) (fun i t => exists_unique_shift_Ico (-s i) (-s i + 1) t (by ring))
    have hinv : ∀ (g : latticeSub) (x : Pos), F (g +ᵥ x) = F x := by
      intro g x
      show F ((g : Pos) + x) = F x
      rw [add_comm]
      exact hper _ g.2 x
    have hJm : MeasurableSet {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)} :=
      measurableSet_box _ (fun _ => measurableSet_Ico)
    have hB0 : MeasurableSet {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} :=
      measurableSet_box _ (fun _ => measurableSet_Ico)
    have step1 : ∫ x in Geometry.cell Geometry.torus, F (x - s)
        = ∫ x in {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)}, F x := by
      rw [hcellE, ← integral_indicator hB0, ← integral_indicator hJm,
        ← integral_sub_right_eq_self (Set.indicator {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)} F) s]
      congr 1
      funext x
      have hsub : ∀ i, (x - s) i = x i - s i := fun i => rfl
      have hiff : (∀ i, (0 : ℝ) ≤ x i ∧ x i < 1) ↔
          (∀ i, -s i ≤ (x - s) i ∧ (x - s) i < -s i + 1) := by
        refine forall_congr' fun i => ?_
        rw [hsub]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases h : ∀ i, (0 : ℝ) ≤ x i ∧ x i < 1
      · rw [Set.indicator_of_mem (show x ∈ {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} from h),
          Set.indicator_of_mem (show x - s ∈ {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)} from
            hiff.mp h)]
      · rw [Set.indicator_of_notMem (show x ∉ {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} from h),
          Set.indicator_of_notMem (show x - s ∉ {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)} from
            fun h' => h (hiff.mpr h'))]
    rw [step1, hcellE]
    exact IsAddFundamentalDomain.setIntegral_eq hB hA hinv

/-- The period set is closed under sums and differences. -/
theorem periods_add_sub_mem (G : Geometry) {a y : Pos} (ha : a ∈ G.periods) (hy : y ∈ G.periods) :
    a + y ∈ G.periods ∧ a - y ∈ G.periods := by
  cases G with
  | whole =>
    have ha0 : a = 0 := Set.mem_singleton_iff.1 ha
    have hy0 : y = 0 := Set.mem_singleton_iff.1 hy
    subst ha0; subst hy0
    simp [Geometry.periods]
  | torus =>
    have ha' : ∀ i, ∃ n : ℤ, a i = n := ha
    have hy' : ∀ i, ∃ n : ℤ, y i = n := hy
    constructor
    · show ∀ i, ∃ n : ℤ, (a + y) i = n
      intro i
      obtain ⟨m, hm⟩ := ha' i
      obtain ⟨n, hn⟩ := hy' i
      exact ⟨m + n, by simp [Pi.add_apply, hm, hn]⟩
    · show ∀ i, ∃ n : ℤ, (a - y) i = n
      intro i
      obtain ⟨m, hm⟩ := ha' i
      obtain ⟨n, hn⟩ := hy' i
      exact ⟨m - n, by simp [Pi.sub_apply, hm, hn]⟩

/-- Translation identity for the kernel convolution: for a lattice-periodic density `ρ`,
the convolution of the translate `ρ(· + ξ)` at `x` equals the convolution of `ρ` at `x + ξ`. -/
theorem kconv_shift (I : Interaction) (ρ : Pos → ℝ)
    (hρ : ∀ y ∈ I.geom.periods, ∀ x, ρ (x + y) = ρ x) (ξ x : Pos) :
    kconv I (fun y => ρ (y + ξ)) x = kconv I ρ (x + ξ) := by
  classical
  set g : Pos → Pos := fun w =>
    if (x + ξ - w) ∈ I.geom.periods then 0 else ρ w • I.K (x + ξ - w) with hg
  have hgper : ∀ y ∈ I.geom.periods, ∀ w, g (w + y) = g w := by
    intro y hy w
    have e : x + ξ - (w + y) = (x + ξ - w) - y := by abel
    have hiff : (x + ξ - (w + y)) ∈ I.geom.periods ↔ (x + ξ - w) ∈ I.geom.periods := by
      rw [e]
      constructor
      · intro h
        have := (periods_add_sub_mem I.geom h hy).1
        simpa using this
      · intro h
        exact (periods_add_sub_mem I.geom h hy).2
    simp only [hg]
    by_cases h : (x + ξ - w) ∈ I.geom.periods
    · rw [if_pos h, if_pos (hiff.2 h)]
    · have hnot : (x + ξ - w - y) ∉ I.geom.periods := fun h' =>
        h (by simpa using (periods_add_sub_mem I.geom h' hy).1)
      rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), hρ y hy w, e]
      congr 1
      exact (K_add_period I hy hnot).symm.trans (congrArg I.K (sub_add_cancel _ _))
  have hA : ∫ y in I.geom.cell, ρ (y + ξ) • I.K (x - y) = ∫ y in I.geom.cell, g (y + ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_notMem_periods I.geom x)] with y hy
    have hn : x + ξ - (y + ξ) = x - y := by abel
    have hy' : (x + ξ - (y + ξ)) ∉ I.geom.periods := by rw [hn]; exact hy
    rw [hg]
    dsimp only
    rw [if_neg hy', hn]
  have hB : ∫ y in I.geom.cell, g (y + ξ) = ∫ y in I.geom.cell, g y := by
    simpa only [sub_neg_eq_add] using cell_shift_integral I.geom g hgper (-ξ)
  have hC : ∫ y in I.geom.cell, g y = ∫ y in I.geom.cell, ρ y • I.K (x + ξ - y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_notMem_periods I.geom (x + ξ))] with y hy
    rw [hg]
    dsimp only
    rw [if_neg hy]
  unfold kconv
  exact hA.trans (hB.trans hC)

/-- Shift invariance of the lintegral over the cell of a `G`-periodic function. -/
theorem cell_shift_lintegral (G : Geometry) (F : Pos → ℝ≥0∞)
    (hper : ∀ y ∈ G.periods, ∀ x, F (x + y) = F x) (s : Pos) :
    ∫⁻ x in G.cell, F (x - s) = ∫⁻ x in G.cell, F x := by
  cases G with
  | whole =>
    have hc : Geometry.cell Geometry.whole = Set.univ := rfl
    rw [hc, Measure.restrict_univ]
    exact lintegral_sub_right_eq_self F s
  | torus => exact lintegral_cell_shift F hper s

/-- The `q`-th power lintegral of a translated function over the domain of `G`. -/
theorem lintegral_shift_domain (G : Geometry) {f : Phase → ℝ} (hm : Measurable f)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, f (z.1 + y, z.2) = f z) (ξ : Pos) (q : ℝ) :
    ∫⁻ z in G.domain, ‖f (z.1 + ξ, z.2)‖ₑ ^ q = ∫⁻ z in G.domain, ‖f z‖ₑ ^ q := by
  have hmS : Measurable (fun z : Phase => f (z.1 + ξ, z.2)) :=
    hm.comp ((measurable_fst.add_const ξ).prodMk measurable_snd)
  have hmq : ∀ g : Phase → ℝ, Measurable g → Measurable (fun z : Phase => ‖g z‖ₑ ^ q) :=
    fun g hg => (hg.enorm).pow_const q
  rw [restrict_domain_eq]
  rw [lintegral_prod _ (hmq _ hmS).aemeasurable, lintegral_prod _ (hmq _ hm).aemeasurable]
  set Φ : Pos → ℝ≥0∞ := fun x => ∫⁻ v, ‖f (x, v)‖ₑ ^ q with hΦ
  have hΦper : ∀ y ∈ G.periods, ∀ x, Φ (x + y) = Φ x := by
    intro y hy x
    simp only [hΦ]
    congr 1
    funext v
    exact congrArg (fun a => ‖a‖ₑ ^ q) (hper y hy (x, v))
  have key := cell_shift_lintegral G Φ hΦper (-ξ)
  simp only [sub_neg_eq_add] at key
  exact key

/-- Translation invariance of the `L^p` seminorm (for `p ≠ 0, ∞`) over the domain of `G`. -/
theorem eLpNorm_shift_domain (G : Geometry) {f : Phase → ℝ} (hm : Measurable f)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, f (z.1 + y, z.2) = f z) (ξ : Pos) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm (fun z : Phase => f (z.1 + ξ, z.2)) p (volume.restrict G.domain)
      = eLpNorm f p (volume.restrict G.domain) := by
  have hmS : Measurable (fun z : Phase => f (z.1 + ξ, z.2)) :=
    hm.comp ((measurable_fst.add_const ξ).prodMk measurable_snd)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmS.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm.aestronglyMeasurable,
    lintegral_shift_domain G hm hper ξ p.toReal]

/-- Translation invariance of the `B`-norm in the position variable. -/
theorem normB_shift (G : Geometry) {f : Phase → ℝ} (hm : Measurable f)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, f (z.1 + y, z.2) = f z) (ξ : Pos) :
    normB G (fun z => f (z.1 + ξ, z.2)) = normB G f := by
  have hjb : Measurable (fun z : Phase => jb z.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  have hw : Measurable (fun z : Phase => jb z.2 ^ 4 • f z) := hjb.smul hm
  have hwper : ∀ y ∈ G.periods, ∀ z : Phase,
      (fun z : Phase => jb z.2 ^ 4 • f z) (z.1 + y, z.2) = (fun z : Phase => jb z.2 ^ 4 • f z) z := by
    intro y hy z
    simp only [hper y hy z]
  unfold normB
  congr 1
  · exact eLpNorm_shift_domain G hm hper ξ one_ne_zero (by simp)
  · exact eLpNorm_shift_domain G hw hwper ξ (by norm_num) (by simp)

/-- The density of a `G`-periodic phase function is `G`-periodic in position. -/
theorem rhoOf_periodic_pos (G : Geometry) {f : Phase → ℝ}
    (hf : ∀ y ∈ G.periods, ∀ z : Phase, f (z.1 + y, z.2) = f z) :
    ∀ y ∈ G.periods, ∀ x : Pos, rhoOf f (x + y) = rhoOf f x := by
  intro y hy x
  unfold rhoOf
  congr 1
  funext v
  exact hf y hy (x, v)

/-- Translation of the field: the field of the translated solution is the translated field. -/
theorem fieldOf_shift (I : Interaction) (h : ℝ → Phase → ℝ) (t : ℝ)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z) (ξ x : Pos) :
    fieldOf I (fun s z => h s (z.1 + ξ, z.2)) t x = fieldOf I h t (x + ξ) := by
  show kconv I (rhoOf (fun z => h t (z.1 + ξ, z.2))) x = kconv I (rhoOf (h t)) (x + ξ)
  exact kconv_shift I (rhoOf (h t)) (rhoOf_periodic_pos I.geom hper) ξ x

/-- The field difference under a spatial translation is Lipschitz in the translation
difference of the solution in the `B`-norm (with the constant of `field_const`). -/
theorem field_shift_bound (I : Interaction) : ∃ CN : ℝ, 0 ≤ CN ∧
    ∀ (h : ℝ → Phase → ℝ) (ξ : Pos) (t : ℝ), Measurable (h t) →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z) →
      normB I.geom (h t) < ⊤ → ∀ x : Pos,
      ‖fieldOf I h t (x + ξ) - fieldOf I h t x‖
        ≤ CN * (normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z)).toReal := by
  obtain ⟨CN, hCN0, _, hfl⟩ := field_const I
  refine ⟨CN, hCN0, fun h ξ t hm hper hfin x => ?_⟩
  have hmS : Measurable (fun z : Phase => h t (z.1 + ξ, z.2)) :=
    hm.comp ((measurable_fst.add_const ξ).prodMk measurable_snd)
  have hperS : ∀ y ∈ I.geom.periods, ∀ z : Phase,
      (fun z : Phase => h t (z.1 + ξ, z.2)) (z.1 + y, z.2)
        = (fun z : Phase => h t (z.1 + ξ, z.2)) z := by
    intro y hy z
    show h t ((z.1 + y) + ξ, z.2) = h t (z.1 + ξ, z.2)
    have e : (z.1 + y) + ξ = (z.1 + ξ) + y := by abel
    rw [e]
    exact hper y hy (z.1 + ξ, z.2)
  have hfinS : normB I.geom (fun z : Phase => h t (z.1 + ξ, z.2)) < ⊤ := by
    rw [normB_shift I.geom hm hper ξ]
    exact hfin
  have key := hfl (fun s z => h s (z.1 + ξ, z.2)) h t hmS hm hperS hper hfinS hfin x
  rw [fieldOf_shift I h t hper ξ x] at key
  exact key

/-- The shear map commutes with spatial translation of the argument. -/
theorem shearPt_fst_shift (τ : ℝ) (q : Pos × Pos) (z : Phase) (ξ : Pos) :
    shearPt τ q (z.1 + ξ, z.2) = ((shearPt τ q z).1 + ξ, (shearPt τ q z).2) := by
  unfold shearPt
  refine Prod.ext ?_ rfl
  simp only
  abel

/-- `Sfree` commutes with spatial translation. -/
theorem Sfree_comp_shift (σ τ : ℝ) (hτ : 0 < τ) (h : Phase → ℝ) (ξ : Pos) (z : Phase) :
    Sfree σ τ (fun w => h (w.1 + ξ, w.2)) z = Sfree σ τ h (z.1 + ξ, z.2) := by
  rw [Sfree_eq σ τ hτ, Sfree_eq σ τ hτ]
  congr 1
  funext q
  congr 1
  rw [shearPt_fst_shift]

/-- `SdivV` commutes with spatial translation. -/
theorem SdivV_comp_shift (σ τ : ℝ) (g : Phase → Pos) (ξ : Pos) (z : Phase) :
    SdivV σ τ (fun w => g (w.1 + ξ, w.2)) z = SdivV σ τ g (z.1 + ξ, z.2) := by
  rw [SdivV_eq, SdivV_eq]
  congr 1
  funext q
  congr 2
  rw [shearPt_fst_shift]

/-- Minkowski's inequality for the `B`-norm of a time integral: the `B`-norm of
`z ↦ ∫_a^b Δ s z ds` is at most the integral over `s` of the `B`-norms of `Δ s`. -/
theorem normB_integral_le (G : Geometry) {Δ : ℝ → Phase → ℝ}
    (hΔ : Measurable fun p : ℝ × Phase => Δ p.1 p.2) {a b : ℝ} (hab : a ≤ b) :
    normB G (fun z => ∫ s in a..b, Δ s z) ≤ ∫⁻ s in Set.Ioc a b, normB G (Δ s) := by
  have hΔs : ∀ s, Measurable (Δ s) := fun s => hΔ.comp (measurable_const.prodMk measurable_id)
  have hΔsw : Measurable fun p : Phase × ℝ => Δ p.2 p.1 := hΔ.comp measurable_swap
  have hW : ∀ z, (∫ s in a..b, Δ s z) = ∫ s in Set.Ioc a b, Δ s z :=
    fun z => intervalIntegral.integral_of_le hab
  have hWm : Measurable (fun z => ∫ s in a..b, Δ s z) := by
    simp only [hW]
    exact (hΔsw.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))).measurable
  have hWpt : ∀ z, ‖∫ s in a..b, Δ s z‖ₑ ≤ ∫⁻ s in Set.Ioc a b, ‖Δ s z‖ₑ := fun z => by
    rw [hW z]
    exact eNorm_integral_le_lintegral_eNorm _
  have hL1 : ∫⁻ z in G.domain, ‖∫ s in a..b, Δ s z‖ₑ
      ≤ ∫⁻ s in Set.Ioc a b, eLpNorm (Δ s) 1 (volume.restrict G.domain) := by
    calc ∫⁻ z in G.domain, ‖∫ s in a..b, Δ s z‖ₑ
        ≤ ∫⁻ z in G.domain, ∫⁻ s in Set.Ioc a b, ‖Δ s z‖ₑ := lintegral_mono hWpt
      _ = ∫⁻ s in Set.Ioc a b, ∫⁻ z in G.domain, ‖Δ s z‖ₑ :=
          lintegral_lintegral_swap (f := fun z s => ‖Δ s z‖ₑ) hΔsw.enorm.aemeasurable
      _ = ∫⁻ s in Set.Ioc a b, eLpNorm (Δ s) 1 (volume.restrict G.domain) := by
          refine lintegral_congr fun s => ?_
          rw [eLpNorm_one_eq_lintegral_eNorm (hΔs s).aestronglyMeasurable]
  have hjbz : Measurable (fun z : Phase => jb z.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  have hnorm : ∀ (s : ℝ) (z : Phase), ENNReal.ofReal (jb z.2 ^ 4) * ‖Δ s z‖ₑ
      = ‖jb z.2 ^ 4 • Δ s z‖ₑ := by
    intro s z
    rw [eNorm_smul, Real.eNorm_of_nonneg (pow_nonneg (jb_pos z.2).le 4)]
  have hpt : ∀ z, ‖jb z.2 ^ 4 • ∫ s in a..b, Δ s z‖ₑ
      ≤ ∫⁻ s in Set.Ioc a b, ENNReal.ofReal (jb z.2 ^ 4) * ‖Δ s z‖ₑ := by
    intro z
    have hj : 0 ≤ jb z.2 ^ 4 := pow_nonneg (jb_pos z.2).le 4
    rw [eNorm_smul, Real.eNorm_of_nonneg hj, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left (hWpt z) zero_le
  have hF2m : Measurable (fun p : ℝ × Phase =>
      ENNReal.ofReal (jb p.2.2 ^ 4) * ‖Δ p.1 p.2‖ₑ) :=
    (ENNReal.measurable_ofReal.comp ((measurable_jb.comp (measurable_snd.comp measurable_snd)).pow_const 4)).mul
      hΔ.enorm
  have hmink := minkowski_integral (μ := volume.restrict G.domain) (ν := volume.restrict (Set.Ioc a b))
    (F := fun s z => ENNReal.ofReal (jb z.2 ^ 4) * ‖Δ s z‖ₑ) hF2m (p := (256 : ℝ)) (by norm_num)
  have hL2 : eLpNorm (fun z => jb z.2 ^ 4 • ∫ s in a..b, Δ s z) 256 (volume.restrict G.domain)
      ≤ ∫⁻ s in Set.Ioc a b, eLpNorm (fun z => jb z.2 ^ 4 • Δ s z) 256 (volume.restrict G.domain) := by
    calc eLpNorm (fun z => jb z.2 ^ 4 • ∫ s in a..b, Δ s z) 256 (volume.restrict G.domain)
        = (∫⁻ z in G.domain, ‖jb z.2 ^ 4 • ∫ s in a..b, Δ s z‖ₑ ^ (256 : ℝ)) ^ (1 / (256 : ℝ)) :=
          eLpNorm256_eq (hjbz.smul hWm).aestronglyMeasurable
      _ ≤ (∫⁻ z in G.domain, (∫⁻ s in Set.Ioc a b, ENNReal.ofReal (jb z.2 ^ 4) * ‖Δ s z‖ₑ)
            ^ (256 : ℝ)) ^ (1 / (256 : ℝ)) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow (hpt z) (by norm_num))
            (by norm_num)
      _ ≤ ∫⁻ s in Set.Ioc a b, (∫⁻ z in G.domain, (ENNReal.ofReal (jb z.2 ^ 4)
            * ‖Δ s z‖ₑ) ^ (256 : ℝ)) ^ (1 / (256 : ℝ)) := hmink
      _ = ∫⁻ s in Set.Ioc a b, eLpNorm (fun z => jb z.2 ^ 4 • Δ s z) 256
          (volume.restrict G.domain) := by
        refine lintegral_congr fun s => ?_
        rw [eLpNorm256_eq (f := fun z => jb z.2 ^ 4 • Δ s z) (hjbz.smul (hΔs s)).aestronglyMeasurable]
        simp only [hnorm]
  calc normB G (fun z => ∫ s in a..b, Δ s z)
      = (∫⁻ z in G.domain, ‖∫ s in a..b, Δ s z‖ₑ)
        + eLpNorm (fun z => jb z.2 ^ 4 • ∫ s in a..b, Δ s z) 256 (volume.restrict G.domain) := by
        unfold normB
        rw [eLpNorm_one_eq_lintegral_eNorm hWm.aestronglyMeasurable]
    _ ≤ (∫⁻ s in Set.Ioc a b, eLpNorm (Δ s) 1 (volume.restrict G.domain))
        + ∫⁻ s in Set.Ioc a b, eLpNorm (fun z => jb z.2 ^ 4 • Δ s z) 256 (volume.restrict G.domain) :=
        add_le_add hL1 hL2
    _ ≤ ∫⁻ s in Set.Ioc a b, (eLpNorm (Δ s) 1 (volume.restrict G.domain)
        + eLpNorm (fun z => jb z.2 ^ 4 • Δ s z) 256 (volume.restrict G.domain)) :=
        le_lintegral_add _ _
    _ = ∫⁻ s in Set.Ioc a b, normB G (Δ s) := rfl

/-- The `B`-norm of the zero function vanishes. -/
theorem normB_zero_fn (G : Geometry) : normB G (fun _ : Phase => (0 : ℝ)) = 0 := by
  unfold normB
  simp

/-- A function vanishing a.e. on the domain stays a.e. zero after a spatial translation. -/
theorem ae_shift_zero (G : Geometry) {u : Phase → ℝ} (hu : Measurable u)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, u (z.1 + y, z.2) = u z)
    (hz : u =ᵐ[volume.restrict G.domain] fun _ => (0 : ℝ)) (ξ : Pos) :
    ∀ᵐ z ∂(volume.restrict G.domain), u (z.1 + ξ, z.2) = 0 := by
  have h0 : normB G u = 0 := by
    rw [normB_congr_ae G hz, normB_zero_fn]
  have hs : normB G (fun z : Phase => u (z.1 + ξ, z.2)) = 0 := by
    rw [normB_shift G hu hper ξ]
    exact h0
  have hae := ae_eq_of_normB_eq_zero G (f := fun z : Phase => u (z.1 + ξ, z.2))
    (g := fun _ => (0 : ℝ)) (by simpa only [sub_zero] using hs)
  filter_upwards [hae] with z hz'
  exact hz'

/-- The Duhamel integrand `z ↦ h_s(z) E_s(z.1)` is bounded in `B`, uniformly on `[0, T]`. -/
theorem g_bound (I : Interaction) {T : ℝ} {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun w : Phase => h s w • fieldOf I h s w.1) ≤ ENNReal.ofReal K := by
  obtain ⟨CN, hCN0, hfb, _⟩ := field_const I
  set Bp : ℝ := max Bd 0 with hBp
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  refine ⟨CN * Bp * Bp, mul_nonneg (mul_nonneg hCN0 hBp0) hBp0, fun s hs => ?_⟩
  have hEb : ∀ x, ‖fieldOf I h s x‖ ≤ CN * Bp := fun x =>
    hfb h s Bp hBp0 (measurable_slice_of hh.meas s) (hh.periodic s)
      ((hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) x
  have hbB : normB I.geom (h s) ≤ ENNReal.ofReal Bp :=
    (hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  refine (prod_slice_normB_le I.geom hh.meas (measurable_fieldOf_joint I hh.meas)
    (mul_nonneg hCN0 hBp0) hEb).trans ?_
  calc ENNReal.ofReal (CN * Bp) * normB I.geom (h s)
      ≤ ENNReal.ofReal (CN * Bp) * ENNReal.ofReal Bp :=
        mul_le_mul_of_nonneg_left hbB zero_le
    _ = ENNReal.ofReal (CN * Bp * Bp) := (ENNReal.ofReal_mul (mul_nonneg hCN0 hBp0)).symm

/-- The translated Duhamel identity, a.e. in `z`: the translate of the Duhamel formula, with the
time integral of the translated kernel difference. -/
theorem duhamel_shift_ae (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ}
    (hfm : Measurable fIn) (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z)
    (ξ : Pos) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ᵐ z ∂(volume.restrict I.geom.domain), h t (z.1 + ξ, z.2) - h t z
      = (Sfree I.σ t fIn (z.1 + ξ, z.2) - Sfree I.σ t fIn z)
        - ∫ s in (0 : ℝ)..t, (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
            - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z) := by
  obtain ⟨K, hK0, hKb⟩ := g_bound I hh
  obtain ⟨CN, hCN0, hfb, _⟩ := field_const I
  obtain ⟨Cdu, _, hest⟩ := duhamel_estimate I.geom I.σ I.σ_pos
  set Bp : ℝ := max Bd 0 with hBp
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  set F : ℝ → Phase → Pos := fun s w => h s w • fieldOf I h s w.1 with hF
  have hFm : Measurable fun p : ℝ × Phase => F p.1 p.2 :=
    hh.meas.smul (measurable_field_fst (measurable_fieldOf_joint I hh.meas))
  have hFper : ∀ s, ∀ y ∈ I.geom.periods, ∀ z : Phase, F s (z.1 + y, z.2) = F s z :=
    fun s y hy z => field_periodic I.geom (fun t => fieldOf_periodic I h t) hh.periodic s y hy z
  have hFbd : ∃ K' : NNReal, ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (F s) ≤ K' :=
    ⟨Real.toNNReal K, fun s hs => hKb s hs⟩
  -- the translated integrand `z ↦ h_s(z + ξ) E_s(z + ξ)` is bounded in `B`
  have hF'bd : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (fun w : Phase => F s (w.1 + ξ, w.2))
      ≤ ENNReal.ofReal (CN * Bp * Bp) := by
    intro s hs
    have hEs : ∀ x, ‖fieldOf I h s (x + ξ)‖ ≤ CN * Bp := fun x =>
      hfb h s Bp hBp0 (measurable_slice_of hh.meas s) (hh.periodic s)
        ((hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (x + ξ)
    have hhm : Measurable fun p : ℝ × Phase => h p.1 (p.2.1 + ξ, p.2.2) :=
      hh.meas.comp (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).add_const ξ).prodMk
        (measurable_snd.comp measurable_snd)))
    have hEm : Measurable fun p : ℝ × Pos => fieldOf I h p.1 (p.2 + ξ) :=
      (measurable_fieldOf_joint I hh.meas).comp (measurable_fst.prodMk (measurable_snd.add_const ξ))
    have hsh : normB I.geom (fun w : Phase => h s (w.1 + ξ, w.2)) = normB I.geom (h s) :=
      normB_shift I.geom (measurable_slice_of hh.meas s) (hh.periodic s) ξ
    have hb : normB I.geom (fun w : Phase => h s (w.1 + ξ, w.2) • fieldOf I h s (w.1 + ξ))
        ≤ ENNReal.ofReal (CN * Bp) * normB I.geom (fun w : Phase => h s (w.1 + ξ, w.2)) :=
      prod_slice_normB_le I.geom (h := fun s w => h s (w.1 + ξ, w.2)) hhm
        (E := fun s x => fieldOf I h s (x + ξ)) hEm (mul_nonneg hCN0 hBp0) hEs (s := s)
    rw [hsh] at hb
    have hb' : normB I.geom (fun w : Phase => F s (w.1 + ξ, w.2))
        ≤ ENNReal.ofReal (CN * Bp) * normB I.geom (h s) := hb
    calc normB I.geom (fun w : Phase => F s (w.1 + ξ, w.2))
        ≤ ENNReal.ofReal (CN * Bp) * normB I.geom (h s) := hb'
      _ ≤ ENNReal.ofReal (CN * Bp) * ENNReal.ofReal Bp :=
          mul_le_mul_of_nonneg_left ((hh.bound s hs).trans
            (ENNReal.ofReal_le_ofReal (le_max_left _ _))) zero_le
      _ = ENNReal.ofReal (CN * Bp * Bp) := (ENNReal.ofReal_mul (mul_nonneg hCN0 hBp0)).symm
  have hae1 := (hest T hT F hFm hFper hFbd t ht).1
  have hae2 : ∀ᵐ z ∂(volume.restrict I.geom.domain),
      IntervalIntegrable (fun s => SdivV I.σ (t - s) (F s) (z.1 + ξ, z.2)) volume 0 t := by
    have hest' := (hest T hT (fun s w => F s (w.1 + ξ, w.2))
      (hFm.comp (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).add_const ξ).prodMk
        (measurable_snd.comp measurable_snd))))
      (fun s y hy z => by
        show F s ((z.1 + y) + ξ, z.2) = F s (z.1 + ξ, z.2)
        have e : (z.1 + y) + ξ = (z.1 + ξ) + y := by abel
        rw [e]
        exact hFper s y hy (z.1 + ξ, z.2))
      ⟨Real.toNNReal (CN * Bp * Bp), fun s hs => hF'bd s hs⟩ t ht).1
    filter_upwards [hest'] with z hz
    have e : ∀ s, SdivV I.σ (t - s) (fun w => F s (w.1 + ξ, w.2)) z
        = SdivV I.σ (t - s) (F s) (z.1 + ξ, z.2) := fun s =>
      SdivV_comp_shift I.σ (t - s) (F s) ξ z
    simpa only [e] using hz
  have hu0 : (fun z : Phase => h t z - duhamel I.σ fIn (fieldOf I h) h t z)
      =ᵐ[volume.restrict I.geom.domain] fun _ => (0 : ℝ) := by
    filter_upwards [hdu t ht] with z hz
    simp [hz]
  have hu_meas : Measurable (fun z : Phase => h t z - duhamel I.σ fIn (fieldOf I h) h t z) :=
    (measurable_slice_of hh.meas t).sub
      (measurable_slice_of (duhamel_measurable I.σ hfm (measurable_fieldOf_joint I hh.meas) hh.meas) t)
  have hu_per : ∀ y ∈ I.geom.periods, ∀ z : Phase,
      (fun z : Phase => h t z - duhamel I.σ fIn (fieldOf I h) h t z) (z.1 + y, z.2)
        = (fun z : Phase => h t z - duhamel I.σ fIn (fieldOf I h) h t z) z := by
    intro y hy z
    show h t (z.1 + y, z.2) - duhamel I.σ fIn (fieldOf I h) h t (z.1 + y, z.2)
      = h t z - duhamel I.σ fIn (fieldOf I h) h t z
    rw [hh.periodic t y hy z,
      (duhamel_periodic I.geom I.σ hper (fun t => fieldOf_periodic I h t) hh.periodic t) y hy z]
  have hd' : ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t (z.1 + ξ, z.2) = duhamel I.σ fIn (fieldOf I h) h t (z.1 + ξ, z.2) := by
    filter_upwards [ae_shift_zero I.geom hu_meas hu_per hu0 ξ] with z hz
    exact sub_eq_zero.1 hz
  filter_upwards [hdu t ht, hd', hae1, hae2] with z hz hzξ hi1 hi2
  rw [hzξ, hz, intervalIntegral.integral_sub hi2 hi1]
  unfold duhamel
  ring

/-- The near part of the time integral: the kernel is translated (E4), giving the gain `|ξ| t^{-1}`. -/
theorem near_piece (G : Geometry) (σ : ℝ) {CS : ℝ} (hCS0 : 0 ≤ CS) {K : ℝ} (hK0 : 0 ≤ K)
    (hE4 : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (g : Phase → Pos) (ξ : Pos), Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (fun z => SdivV σ τ g (z.1 + ξ, z.2) - SdivV σ τ g z)
        ≤ ENNReal.ofReal (CS * ‖ξ‖ * τ ^ (-(2 : ℝ))) * normB G g)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {ξ : Pos} {F : ℝ → Phase → Pos}
    (hFm : Measurable fun p : ℝ × Phase => F p.1 p.2)
    (hFper : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase, F s (z.1 + y, z.2) = F s z)
    (hFK : ∀ s ∈ Icc (0 : ℝ) t, normB G (F s) ≤ ENNReal.ofReal K) :
    normB G (fun z => ∫ s in (0 : ℝ)..(t / 2),
        (SdivV σ (t - s) (F s) (z.1 + ξ, z.2) - SdivV σ (t - s) (F s) z))
      ≤ ENNReal.ofReal (2 * CS * K * ‖ξ‖ * t⁻¹) := by
  have ht0 : 0 < t := ht.1
  have ht2 : 0 ≤ t / 2 := by linarith
  have hΔ : Measurable fun p : ℝ × Phase =>
      SdivV σ (t - p.1) (F p.1) (p.2.1 + ξ, p.2.2) - SdivV σ (t - p.1) (F p.1) p.2 := by
    refine Measurable.sub ?_ ?_
    · exact (measurable_SdivV_t σ t hFm).comp (measurable_fst.prodMk
        (((measurable_fst.comp measurable_snd).add_const ξ).prodMk (measurable_snd.comp measurable_snd)))
    · exact measurable_SdivV_t σ t hFm
  refine (normB_integral_le G hΔ ht2).trans ?_
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) (t / 2), normB G (fun z : Phase =>
      SdivV σ (t - s) (F s) (z.1 + ξ, z.2) - SdivV σ (t - s) (F s) z)
        ≤ ENNReal.ofReal (4 * CS * K * ‖ξ‖ * (t ^ 2)⁻¹) := by
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, by linarith [hs.2]⟩
    have hτ : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [ht.2, hs.1]⟩
    have hτ2 : t / 2 ≤ t - s := by linarith [hs.2]
    have hτpos : 0 < t - s := hτ.1
    have hmeasF : Measurable (F s) := hFm.comp (measurable_const.prodMk measurable_id)
    have hE := hE4 (t - s) hτ (F s) ξ hmeasF (hFper s)
    rw [rpow_neg_two hτpos] at hE
    refine hE.trans ?_
    have hinv : ((t - s) ^ 2)⁻¹ ≤ 4 * (t ^ 2)⁻¹ := by
      have h1 : ((t - s) ^ 2)⁻¹ ≤ (t ^ 2 / 4)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      have e : (t ^ 2 / 4)⁻¹ = 4 * (t ^ 2)⁻¹ := by
        rw [inv_div]; ring
      linarith
    calc ENNReal.ofReal (CS * ‖ξ‖ * ((t - s) ^ 2)⁻¹) * normB G (F s)
        ≤ ENNReal.ofReal (CS * ‖ξ‖ * ((t - s) ^ 2)⁻¹) * ENNReal.ofReal K :=
          mul_le_mul_of_nonneg_left (hFK s hsI) zero_le
      _ = ENNReal.ofReal (CS * ‖ξ‖ * ((t - s) ^ 2)⁻¹ * K) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (4 * CS * K * ‖ξ‖ * (t ^ 2)⁻¹) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hn : 0 ≤ CS * ‖ξ‖ * K := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hinv hn]
  calc ∫⁻ s in Set.Ioc (0 : ℝ) (t / 2), normB G (fun z : Phase =>
          SdivV σ (t - s) (F s) (z.1 + ξ, z.2) - SdivV σ (t - s) (F s) z)
      ≤ ∫⁻ s in Set.Ioc (0 : ℝ) (t / 2), ENNReal.ofReal (4 * CS * K * ‖ξ‖ * (t ^ 2)⁻¹) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (4 * CS * K * ‖ξ‖ * (t ^ 2)⁻¹) * ENNReal.ofReal (t / 2) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ = ENNReal.ofReal (2 * CS * K * ‖ξ‖ * t⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

/-- The far part of the time integral: the kernel-difference is linearised (`SdivV_sub_ae`) and
estimated by E2, with the product bound `hgb` for the translated integrand. -/
theorem far_piece (G : Geometry) (σ : ℝ) (hσ : 0 < σ) {CS : ℝ} (hCS0 : 0 ≤ CS)
    (hE2 : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (CS * τ ^ (-(1 / 2 : ℝ))) * normB G g)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {ξ : Pos} {F : ℝ → Phase → Pos}
    (hFm : Measurable fun p : ℝ × Phase => F p.1 p.2)
    (hFper : ∀ s, ∀ y ∈ G.periods, ∀ z : Phase, F s (z.1 + y, z.2) = F s z)
    (hFfin : ∀ s ∈ Icc (0 : ℝ) t, normB G (F s) < ⊤)
    (hF'fin : ∀ s ∈ Icc (0 : ℝ) t, normB G (fun w : Phase => F s (w.1 + ξ, w.2)) < ⊤)
    {Cg : ℝ} (hCg0 : 0 ≤ Cg) {B : ℝ → ENNReal}
    (hgb : ∀ s ∈ Icc (0 : ℝ) t, normB G (fun w : Phase => F s (w.1 + ξ, w.2) - F s w)
      ≤ ENNReal.ofReal Cg * B s) :
    normB G (fun z => ∫ s in (t / 2)..t,
        (SdivV σ (t - s) (F s) (z.1 + ξ, z.2) - SdivV σ (t - s) (F s) z))
      ≤ ENNReal.ofReal (CS * Cg) * ∫⁻ s in Set.Ioc (t / 2) t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * B s := by
  have ht0 : 0 < t := ht.1
  have hΔ : Measurable fun p : ℝ × Phase =>
      SdivV σ (t - p.1) (F p.1) (p.2.1 + ξ, p.2.2) - SdivV σ (t - p.1) (F p.1) p.2 := by
    refine Measurable.sub ?_ ?_
    · exact (measurable_SdivV_t σ t hFm).comp (measurable_fst.prodMk
        (((measurable_fst.comp measurable_snd).add_const ξ).prodMk (measurable_snd.comp measurable_snd)))
    · exact measurable_SdivV_t σ t hFm
  have hab : t / 2 ≤ t := by linarith
  refine (normB_integral_le G hΔ hab).trans ?_
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
  calc ∫⁻ s in Set.Ioo (t / 2) t, normB G (fun z : Phase =>
          SdivV σ (t - s) (F s) (z.1 + ξ, z.2) - SdivV σ (t - s) (F s) z)
      ≤ ∫⁻ s in Set.Ioo (t / 2) t, ENNReal.ofReal (CS * Cg)
          * (ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * B s) := by
        refine setLIntegral_mono' measurableSet_Ioo (fun s hs => ?_)
        have hsI : s ∈ Icc (0 : ℝ) t := ⟨by linarith [hs.1], hs.2.le⟩
        have hτ : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [ht.2, hs.1]⟩
        set g1 : Phase → Pos := fun w => F s (w.1 + ξ, w.2) with hg1def
        have hg2m : Measurable (F s) := hFm.comp (measurable_const.prodMk measurable_id)
        have hg1m : Measurable g1 := hg2m.comp ((measurable_fst.add_const ξ).prodMk measurable_snd)
        have hg1per : ∀ y ∈ G.periods, ∀ z : Phase, g1 (z.1 + y, z.2) = g1 z := by
          intro y hy z
          show F s ((z.1 + y) + ξ, z.2) = F s (z.1 + ξ, z.2)
          have e : (z.1 + y) + ξ = (z.1 + ξ) + y := by abel
          rw [e]
          exact hFper s y hy (z.1 + ξ, z.2)
        have hf1 : ∫⁻ z in G.domain, ‖g1 z‖ₑ < ⊤ :=
          lintegral_lt_top_of_normB_vec G hg1m (hF'fin s hsI)
        have hf2 : ∫⁻ z in G.domain, ‖F s z‖ₑ < ⊤ :=
          lintegral_lt_top_of_normB_vec G hg2m (hFfin s hsI)
        have hsub := SdivV_sub_ae G σ hσ hτ hg1m hg2m hg1per (hFper s) hf1 hf2
        have hae : (fun z : Phase => SdivV σ (t - s) (F s) (z.1 + ξ, z.2) - SdivV σ (t - s) (F s) z)
            =ᵐ[volume.restrict G.domain]
              (fun z : Phase => SdivV σ (t - s) (fun w => g1 w - F s w) z) := by
          filter_upwards [hsub] with z hz
          rw [hz, SdivV_comp_shift σ (t - s) (F s) ξ z]
        have hbound := hE2 (t - s) hτ (fun w => g1 w - F s w)
          (hg1m.sub hg2m) (fun y hy z => by
            show g1 (z.1 + y, z.2) - F s (z.1 + y, z.2) = g1 z - F s z
            rw [hg1per y hy z, hFper s y hy z])
        rw [normB_congr_ae G hae]
        calc normB G (fun z : Phase => SdivV σ (t - s) (fun w => g1 w - F s w) z)
            ≤ ENNReal.ofReal (CS * (t - s) ^ (-(1 / 2 : ℝ))) * normB G (fun w => g1 w - F s w) := hbound
          _ ≤ ENNReal.ofReal (CS * (t - s) ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal Cg * B s) :=
              mul_le_mul_of_nonneg_left (hgb s hsI) zero_le
          _ = ENNReal.ofReal (CS * Cg) * (ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * B s) := by
              rw [ENNReal.ofReal_mul hCS0, ENNReal.ofReal_mul hCS0]
              ring
    _ = ENNReal.ofReal (CS * Cg) * ∫⁻ s in Set.Ioo (t / 2) t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * B s := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (CS * Cg) * ∫⁻ s in Set.Ioc (t / 2) t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * B s := by
        rw [setLIntegral_congr Ioo_ae_eq_Ioc]

/-- Bound of the translated Duhamel integrand `w ↦ g_s(w + ξ)` by the `B`-norm of `h_s`. -/
theorem g_shift_bound (I : Interaction) {T : ℝ} {Bd : ℝ} {h : ℝ → Phase → ℝ}
    (hh : BSolution I.geom T h Bd) (ξ : Pos) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun w : Phase => h s (w.1 + ξ, w.2) • fieldOf I h s (w.1 + ξ)) ≤ ENNReal.ofReal K := by
  obtain ⟨CN, hCN0, hfb, _⟩ := field_const I
  set Bp : ℝ := max Bd 0 with hBp
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  refine ⟨CN * Bp * Bp, mul_nonneg (mul_nonneg hCN0 hBp0) hBp0, fun s hs => ?_⟩
  have hEs : ∀ x, ‖fieldOf I h s (x + ξ)‖ ≤ CN * Bp := fun x =>
    hfb h s Bp hBp0 (measurable_slice_of hh.meas s) (hh.periodic s)
      ((hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (x + ξ)
  have hhm : Measurable fun p : ℝ × Phase => h p.1 (p.2.1 + ξ, p.2.2) :=
    hh.meas.comp (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).add_const ξ).prodMk
      (measurable_snd.comp measurable_snd)))
  have hEm : Measurable fun p : ℝ × Pos => fieldOf I h p.1 (p.2 + ξ) :=
    (measurable_fieldOf_joint I hh.meas).comp (measurable_fst.prodMk (measurable_snd.add_const ξ))
  have hsh : normB I.geom (fun w : Phase => h s (w.1 + ξ, w.2)) = normB I.geom (h s) :=
    normB_shift I.geom (measurable_slice_of hh.meas s) (hh.periodic s) ξ
  have hb : normB I.geom (fun w : Phase => h s (w.1 + ξ, w.2) • fieldOf I h s (w.1 + ξ))
      ≤ ENNReal.ofReal (CN * Bp) * normB I.geom (fun w : Phase => h s (w.1 + ξ, w.2)) :=
    prod_slice_normB_le I.geom (h := fun s w => h s (w.1 + ξ, w.2)) hhm
      (E := fun s x => fieldOf I h s (x + ξ)) hEm (mul_nonneg hCN0 hBp0) hEs (s := s)
  rw [hsh] at hb
  have hbB : normB I.geom (h s) ≤ ENNReal.ofReal Bp :=
    (hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  calc normB I.geom (fun w : Phase => h s (w.1 + ξ, w.2) • fieldOf I h s (w.1 + ξ))
      ≤ ENNReal.ofReal (CN * Bp) * normB I.geom (h s) := hb
    _ ≤ ENNReal.ofReal (CN * Bp) * ENNReal.ofReal Bp := mul_le_mul_of_nonneg_left hbB zero_le
    _ = ENNReal.ofReal (CN * Bp * Bp) := (ENNReal.ofReal_mul (mul_nonneg hCN0 hBp0)).symm

/-- A.e. interval integrability of the Duhamel time integrand at `z` and at `z + ξ`. -/
theorem shift_integrable_ae (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {Bd : ℝ}
    {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd) (ξ : Pos) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∀ᵐ z ∂(volume.restrict I.geom.domain), IntervalIntegrable
        (fun s => SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z) volume 0 t) ∧
    (∀ᵐ z ∂(volume.restrict I.geom.domain), IntervalIntegrable
        (fun s => SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)) volume 0 t) := by
  obtain ⟨K, hK0, hKb⟩ := g_bound I hh
  obtain ⟨K', hK'0, hK'b⟩ := g_shift_bound I hh ξ
  obtain ⟨_, _, hest⟩ := duhamel_estimate I.geom I.σ I.σ_pos
  have hFm : Measurable fun p : ℝ × Phase => (fun s w => h s w • fieldOf I h s w.1) p.1 p.2 :=
    hh.meas.smul (measurable_field_fst (measurable_fieldOf_joint I hh.meas))
  have hFper : ∀ s, ∀ y ∈ I.geom.periods, ∀ z : Phase,
      (fun w => h s w • fieldOf I h s w.1) (z.1 + y, z.2) = (fun w => h s w • fieldOf I h s w.1) z :=
    fun s y hy z => field_periodic I.geom (fun t => fieldOf_periodic I h t) hh.periodic s y hy z
  have hFbd : ∃ K'' : NNReal, ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun w : Phase => h s w • fieldOf I h s w.1) ≤ K'' :=
    ⟨Real.toNNReal K, fun s hs => hKb s hs⟩
  have hF'm : Measurable fun p : ℝ × Phase =>
      (fun s w => (fun w' : Phase => h s w' • fieldOf I h s w'.1) (w.1 + ξ, w.2)) p.1 p.2 :=
    hFm.comp (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).add_const ξ).prodMk
      (measurable_snd.comp measurable_snd)))
  have hF'per : ∀ s, ∀ y ∈ I.geom.periods, ∀ z : Phase,
      (fun w : Phase => (fun w' : Phase => h s w' • fieldOf I h s w'.1) (w.1 + ξ, w.2)) (z.1 + y, z.2)
        = (fun w : Phase => (fun w' : Phase => h s w' • fieldOf I h s w'.1) (w.1 + ξ, w.2)) z := by
    intro s y hy z
    show (fun w' : Phase => h s w' • fieldOf I h s w'.1) ((z.1 + y) + ξ, z.2)
      = (fun w' : Phase => h s w' • fieldOf I h s w'.1) (z.1 + ξ, z.2)
    have e : (z.1 + y) + ξ = (z.1 + ξ) + y := by abel
    rw [e]
    exact hFper s y hy (z.1 + ξ, z.2)
  have hF'bd : ∃ K'' : NNReal, ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun w : Phase => (fun w' : Phase => h s w' • fieldOf I h s w'.1) (w.1 + ξ, w.2))
        ≤ K'' := by
    refine ⟨Real.toNNReal K', fun s hs => ?_⟩
    exact hK'b s hs
  have hest1 := (hest T hT (fun s w => h s w • fieldOf I h s w.1) hFm hFper hFbd t ht).1
  have hest2 := (hest T hT (fun s w => (fun w' : Phase => h s w' • fieldOf I h s w'.1) (w.1 + ξ, w.2))
    hF'm hF'per hF'bd t ht).1
  refine ⟨hest1, ?_⟩
  filter_upwards [hest2] with z hz
  have e : ∀ s, SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
      = SdivV I.σ (t - s) (fun w => (fun w' : Phase => h s w' • fieldOf I h s w'.1) (w.1 + ξ, w.2)) z := by
    intro s
    rw [SdivV_comp_shift I.σ (t - s) (fun w : Phase => h s w • fieldOf I h s w.1) ξ z]
  simpa only [e] using hz

/-- The key pointwise-in-time inequality for the translation difference, with constants
independent of `t` and `ξ`. -/
theorem translate_key_ineq (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ}
    (hfm : Measurable fIn) (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    {Bd : ℝ} {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ fIn (fieldOf I h) h t z) :
    ∃ CS K Cg : ℝ, 0 ≤ CS ∧ 0 ≤ K ∧ 0 ≤ Cg ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
      normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z)
        ≤ ENNReal.ofReal (CS * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) * normB I.geom fIn
          + ENNReal.ofReal (2 * CS * K * ‖ξ‖ * t⁻¹)
          + ENNReal.ofReal (CS * Cg) * ∫⁻ s in Set.Ioc (t / 2) t,
              ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ)))
                * normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) := by
  obtain ⟨CS, hCS0, hSE⟩ := S_estimates I.geom I.σ I.σ_pos
  obtain ⟨K, hK0, hKb⟩ := g_bound I hh
  obtain ⟨Cs, hCs0, hfs⟩ := field_shift_bound I
  obtain ⟨CN, hCN0, hfb, _⟩ := field_const I
  set Bp : ℝ := max Bd 0 with hBp
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  set Cm : ℝ := max CN Cs with hCm
  have hCm0 : 0 ≤ Cm := le_trans hCN0 (le_max_left _ _)
  refine ⟨CS, K, Cm * (Bp + Bp), hCS0, hK0, mul_nonneg hCm0 (by linarith), fun t ht ξ => ?_⟩
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT.2⟩
  have hSt := hSE t ht1
  obtain ⟨K', hK'0, hK'b⟩ := g_shift_bound I hh ξ
  have hbfin : ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) < ⊤ := by
    intro s hs
    refine lt_of_le_of_lt (normB_sub_le I.geom (fun z : Phase => h s (z.1 + ξ, z.2)) (fun z => h s z)) ?_
    rw [normB_shift I.geom (measurable_slice_of hh.meas s) (hh.periodic s) ξ]
    exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hh.bound s hs) ENNReal.ofReal_lt_top,
      lt_of_le_of_lt (hh.bound s hs) ENNReal.ofReal_lt_top⟩
  have hgb : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (fun w : Phase =>
      h s (w.1 + ξ, w.2) • fieldOf I h s (w.1 + ξ) - h s w • fieldOf I h s w.1)
        ≤ ENNReal.ofReal (Cm * (Bp + Bp)) * normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) := by
    intro s hs
    have hfinb : normB I.geom (h s) < ⊤ := lt_of_le_of_lt (hh.bound s hs) ENNReal.ofReal_lt_top
    have hEb : ∀ x, ‖fieldOf I h s (x + ξ)‖ ≤ Cm * Bp := fun x =>
      (hfb h s Bp hBp0 (measurable_slice_of hh.meas s) (hh.periodic s)
        ((hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (x + ξ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hBp0)
    have hLip : ∀ x, ‖fieldOf I h s (x + ξ) - fieldOf I h s x‖
        ≤ Cm * (normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z)).toReal := fun x =>
      (hfs h ξ s (measurable_slice_of hh.meas s) (hh.periodic s) hfinb x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)
    have hE1m : Measurable (fun x : Pos => fieldOf I h s (x + ξ)) :=
      (measurable_slice_pos (measurable_fieldOf_joint I hh.meas) s).comp (measurable_id.add_const ξ)
    have hE2m : Measurable (fieldOf I h s) := measurable_slice_pos (measurable_fieldOf_joint I hh.meas) s
    have hm1 : Measurable (fun w : Phase => h s (w.1 + ξ, w.2)) :=
      (measurable_slice_of hh.meas s).comp ((measurable_fst.add_const ξ).prodMk measurable_snd)
    exact prod_normB_le I.geom (h1 := fun w : Phase => h s (w.1 + ξ, w.2)) (h2 := h s)
      (E1 := fun x : Pos => fieldOf I h s (x + ξ)) (E2 := fieldOf I h s) (CN := Cm) (Bd1 := Bp)
      (Bd2 := Bp) hm1 (measurable_slice_of hh.meas s) hE1m hE2m hCm0 hBp0 hBp0
      ((hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hEb hLip (hbfin s hs)
  have hFm : Measurable fun p : ℝ × Phase => (fun s w => h s w • fieldOf I h s w.1) p.1 p.2 :=
    hh.meas.smul (measurable_field_fst (measurable_fieldOf_joint I hh.meas))
  have hFper : ∀ s, ∀ y ∈ I.geom.periods, ∀ z : Phase,
      (fun w => h s w • fieldOf I h s w.1) (z.1 + y, z.2) = (fun w => h s w • fieldOf I h s w.1) z :=
    fun s y hy z => field_periodic I.geom (fun t => fieldOf_periodic I h t) hh.periodic s y hy z
  have hFK : ∀ s ∈ Icc (0 : ℝ) t, normB I.geom (fun w : Phase => h s w • fieldOf I h s w.1)
      ≤ ENNReal.ofReal K := fun s hs => hKb s ⟨hs.1, hs.2.trans htT.2⟩
  have hFfin : ∀ s ∈ Icc (0 : ℝ) t, normB I.geom (fun w : Phase => h s w • fieldOf I h s w.1) < ⊤ :=
    fun s hs => lt_of_le_of_lt (hFK s hs) ENNReal.ofReal_lt_top
  have hF'fin : ∀ s ∈ Icc (0 : ℝ) t, normB I.geom
      (fun w : Phase => (fun w' : Phase => h s w' • fieldOf I h s w'.1) (w.1 + ξ, w.2)) < ⊤ :=
    fun s hs => lt_of_le_of_lt (hK'b s ⟨hs.1, hs.2.trans htT.2⟩) ENNReal.ofReal_lt_top
  have hE4 : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (g : Phase → Pos) (ξ' : Pos), Measurable g →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB I.geom (fun z => SdivV I.σ τ g (z.1 + ξ', z.2) - SdivV I.σ τ g z)
        ≤ ENNReal.ofReal (CS * ‖ξ'‖ * τ ^ (-(2 : ℝ))) * normB I.geom g :=
    fun τ hτ g ξ' hg hpg => (hSE τ hτ).2.2.2 g ξ' hg hpg
  have hE2 : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB I.geom (SdivV I.σ τ g) ≤ ENNReal.ofReal (CS * τ ^ (-(1 / 2 : ℝ))) * normB I.geom g :=
    fun τ hτ g hg hpg => (hSE τ hτ).2.1 g hg hpg
  have hnear := near_piece I.geom I.σ hCS0 hK0 hE4 ht1 (ξ := ξ) (F := fun s w => h s w • fieldOf I h s w.1)
    hFm hFper hFK
  have hfar := far_piece I.geom I.σ I.σ_pos hCS0 hE2 ht1 (ξ := ξ) (F := fun s w => h s w • fieldOf I h s w.1)
    hFm hFper hFfin hF'fin (Cg := Cm * (Bp + Bp)) (mul_nonneg hCm0 (by linarith))
    (B := fun s => normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z))
    (fun s hs => hgb s ⟨hs.1, hs.2.trans htT.2⟩)
  obtain ⟨hI1, hI2⟩ := shift_integrable_ae I hT hh ξ htT
  have hae := duhamel_shift_ae I hT hfm hper hh hdu ξ htT
  have hsplit : (fun z : Phase => ∫ s in (0 : ℝ)..t,
      (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
        - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z))
      =ᵐ[volume.restrict I.geom.domain] (fun z : Phase =>
        (∫ s in (0 : ℝ)..(t / 2), (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
          - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z))
        + ∫ s in (t / 2)..t, (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
          - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z)) := by
    filter_upwards [hI1, hI2] with z h1 h2
    have hD : IntervalIntegrable (fun s => SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
        - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z) volume 0 t :=
      h2.sub h1
    have hsub1 : Set.uIcc (0 : ℝ) (t / 2) ⊆ Set.uIcc 0 t :=
      Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
        (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
    have hsub2 : Set.uIcc (t / 2) t ⊆ Set.uIcc 0 t :=
      Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
        (by rw [Set.mem_uIcc]; left; constructor <;> linarith)
    exact (intervalIntegral.integral_add_adjacent_intervals (hD.mono_set hsub1)
      (hD.mono_set hsub2)).symm
  have hsplitN : normB I.geom (fun z : Phase => ∫ s in (0 : ℝ)..t,
      (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
        - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z))
      ≤ normB I.geom (fun z : Phase => ∫ s in (0 : ℝ)..(t / 2), (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
          - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z))
        + normB I.geom (fun z : Phase => ∫ s in (t / 2)..t, (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
          - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z)) := by
    rw [normB_congr_ae I.geom hsplit]
    exact normB_add_le' I.geom _ _
  have hfirst : normB I.geom (fun z : Phase => h t (z.1 + ξ, z.2) - h t z)
      ≤ normB I.geom (fun z : Phase => (Sfree I.σ t fIn (z.1 + ξ, z.2) - Sfree I.σ t fIn z))
        + normB I.geom (fun z : Phase => ∫ s in (0 : ℝ)..t,
          (SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) (z.1 + ξ, z.2)
            - SdivV I.σ (t - s) (fun w => h s w • fieldOf I h s w.1) z)) := by
    rw [normB_congr_ae I.geom hae]
    exact normB_sub_le I.geom _ _
  have hE3 := hSt.2.2.1 fIn ξ hfm hper
  refine hfirst.trans ((add_le_add hE3 hsplitN).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add hnear hfar)

/-- Translation estimate for the solution (R1): `‖h_t(· + ξ) − h_t‖_B ≤ C |ξ| t^{-3/2}` for
`t ∈ (0, T]` and all `ξ`, with `C` independent of `t` and `ξ`. The weighted Gronwall inequality is
applied to `u(t) = t^{3/2} ‖h_t(· + ξ) − h_t‖_B` at fixed `ξ`. -/
theorem translation_bound (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ} {Bd : ℝ}
    {h : ℝ → Phase → ℝ} (hh : BSolution I.geom T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain), h t z = duhamel I.σ fIn (fieldOf I h) h t z)
    (hfm : Measurable fIn) (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    (hfin : normB I.geom fIn < ⊤) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) T, ∀ ξ : Pos,
  normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) ≤ ENNReal.ofReal (C * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨CS, K, Cg, hCS0, hK0, hCg0, hkey⟩ := translate_key_ineq I hT hfm hper hh hdu
  obtain ⟨Cgr, hgr⟩ := weighted_gronwall (Real.toNNReal (CS * Cg * (2 : ℝ) ^ (3 / 2 : ℝ)))
  obtain ⟨M, hM0, hP⟩ : ∃ M : ℝ, 0 ≤ M ∧ normB I.geom fIn = ENNReal.ofReal M :=
    ⟨(normB I.geom fIn).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin.ne).symm⟩
  have hD0 : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hBp0 : 0 ≤ max Bd 0 := le_max_right _ _
  refine ⟨(Cgr : ℝ) * (CS * M + 2 * CS * K), mul_nonneg (NNReal.coe_nonneg _)
    (add_nonneg (mul_nonneg hCS0 hM0) (mul_nonneg (mul_nonneg (by norm_num) hCS0) hK0)), ?_⟩
  intro t ht ξ
  have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ≥0∞, ∀ s, u s = ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
      normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) := ⟨_, fun s => rfl⟩
  have hshift : Measurable fun p : ℝ × Phase => h p.1 (p.2.1 + ξ, p.2.2) :=
    hh.meas.comp (measurable_fst.prodMk (((measurable_fst.comp measurable_snd).add_const ξ).prodMk
      (measurable_snd.comp measurable_snd)))
  have hδm : Measurable fun p : ℝ × Phase => h p.1 (p.2.1 + ξ, p.2.2) - h p.1 p.2 :=
    hshift.sub hh.meas
  have hBm : Measurable fun s : ℝ => normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) :=
    measurable_normB_time I.geom hδm
  have hum : Measurable u := by
    have hu_eq : u = fun s : ℝ => ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
        normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) := funext hu
    rw [hu_eq]
    exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul hBm
  have hbd : ∀ s ∈ Icc (0 : ℝ) T,
      normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) ≤ ENNReal.ofReal (max Bd 0 + max Bd 0) := by
    intro s hs
    have hb1 : normB I.geom (h s) ≤ ENNReal.ofReal (max Bd 0) :=
      (hh.bound s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    refine (normB_sub_le I.geom (fun z : Phase => h s (z.1 + ξ, z.2)) (fun z : Phase => h s z)).trans ?_
    rw [normB_shift I.geom (measurable_slice_of hh.meas s) (hh.periodic s) ξ]
    calc normB I.geom (h s) + normB I.geom (h s)
        ≤ ENNReal.ofReal (max Bd 0) + ENNReal.ofReal (max Bd 0) := add_le_add hb1 hb1
      _ = ENNReal.ofReal (max Bd 0 + max Bd 0) := (ENNReal.ofReal_add hBp0 hBp0).symm
  have hbdK : ∃ K' : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) T, u s ≤ K' :=
    ⟨Real.toNNReal (max Bd 0 + max Bd 0), fun s hs => by
      rw [hu s]
      calc ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z)
          ≤ 1 * normB I.geom (fun z => h s (z.1 + ξ, z.2) - h s z) :=
            mul_le_mul_of_nonneg_right ((ENNReal.ofReal_le_ofReal
              (Real.rpow_le_one hs.1 (hs.2.trans hT.2) (by norm_num))).trans ENNReal.ofReal_one.le) zero_le
        _ ≤ ENNReal.ofReal (max Bd 0 + max Bd 0) := by rw [one_mul]; exact hbd s hs⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, A = ENNReal.ofReal (CS * ‖ξ‖) * normB I.geom fIn +
      ENNReal.ofReal (2 * CS * K * ‖ξ‖) := ⟨_, rfl⟩
  have hstep : ∀ s ∈ Icc (0 : ℝ) T, u s ≤ A + ENNReal.ofReal (CS * Cg * (2 : ℝ) ^ (3 / 2 : ℝ)) *
      ∫⁻ r in Ioc 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · rw [← h0, hu 0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    · have hsT : s ≤ 1 := hs.2.trans hT.2
      have hs32 : 0 < s ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hid : s ^ (3 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) = 1 := by
        rw [Real.rpow_neg hpos.le, mul_inv_cancel₀ hs32.ne']
      have hle1 : s ^ (3 / 2 : ℝ) * s⁻¹ ≤ 1 := by
        have h32 : s ^ (3 / 2 : ℝ) = s * s ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
        rw [h32, mul_assoc, mul_comm (s ^ (1 / 2 : ℝ)) s⁻¹, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        exact Real.rpow_le_one hpos.le hsT (by norm_num)
      have hc0 : 0 ≤ 2 * CS * K * ‖ξ‖ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCS0) hK0) hξ0
      have e1 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * ENNReal.ofReal (CS * ‖ξ‖ * s ^ (-(3 / 2 : ℝ)))
          = ENNReal.ofReal (CS * ‖ξ‖) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
        congr 1
        linear_combination (CS * ‖ξ‖) * hid
      have T1 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
          (ENNReal.ofReal (CS * ‖ξ‖ * s ^ (-(3 / 2 : ℝ))) * normB I.geom fIn)
          ≤ ENNReal.ofReal (CS * ‖ξ‖) * normB I.geom fIn :=
        le_of_eq (by rw [← mul_assoc, e1])
      have T2 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * ENNReal.ofReal (2 * CS * K * ‖ξ‖ * s⁻¹)
          ≤ ENNReal.ofReal (2 * CS * K * ‖ξ‖) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc s ^ (3 / 2 : ℝ) * (2 * CS * K * ‖ξ‖ * s⁻¹)
            = (2 * CS * K * ‖ξ‖) * (s ^ (3 / 2 : ℝ) * s⁻¹) := by ring
          _ ≤ (2 * CS * K * ‖ξ‖) * 1 := mul_le_mul_of_nonneg_left hle1 hc0
          _ = 2 * CS * K * ‖ξ‖ := mul_one _
      have hpt : ∀ r ∈ Set.Ioc (s / 2) s,
          ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
            normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) := by
        intro r hr
        have hr0 : 0 < r := by linarith [hr.1]
        have hle : s ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := by
          calc s ^ (3 / 2 : ℝ) ≤ (2 * r) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow hpos.le (by linarith [hr.1]) (by norm_num)
            _ = (2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hr0.le
        have key2 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * u r := by
          calc ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z)
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) *
                  normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z) :=
                mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le
            _ = ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * u r := by
                rw [hu r, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ))]; ring
        calc ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
              normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z))
            = ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
                normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z)) := by ring
          _ ≤ ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * u r) :=
                mul_le_mul_of_nonneg_left key2 zero_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) := by
                ring
      have T3 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal (CS * Cg) *
            ∫⁻ r in Set.Ioc (s / 2) s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
              normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z))
          ≤ ENNReal.ofReal (CS * Cg * (2 : ℝ) ^ (3 / 2 : ℝ)) *
              ∫⁻ r in Set.Ioc 0 s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r := by
        calc ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal (CS * Cg) *
              ∫⁻ r in Set.Ioc (s / 2) s, ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
                normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z))
            = ENNReal.ofReal (CS * Cg) * ∫⁻ r in Set.Ioc (s / 2) s,
                ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) *
                  normB I.geom (fun z => h r (z.1 + ξ, z.2) - h r z)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
          _ ≤ ENNReal.ofReal (CS * Cg) * ∫⁻ r in Set.Ioc (s / 2) s,
                ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * (ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r) :=
              mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc (fun r hr => hpt r hr)) zero_le
          _ = ENNReal.ofReal (CS * Cg) * ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * ∫⁻ r in Set.Ioc (s / 2) s,
                ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
          _ ≤ ENNReal.ofReal (CS * Cg) * ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ)) * ∫⁻ r in Set.Ioc 0 s,
                ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set (Set.Ioc_subset_Ioc_left (by linarith))) zero_le
          _ = ENNReal.ofReal (CS * Cg * (2 : ℝ) ^ (3 / 2 : ℝ)) * ∫⁻ r in Set.Ioc 0 s,
                ENNReal.ofReal ((s - r) ^ (-(1 / 2 : ℝ))) * u r := by
              rw [ENNReal.ofReal_mul (mul_nonneg hCS0 hCg0)]
      have hsx := hkey s ⟨hpos, hs.2⟩ ξ
      have hmain := mul_le_mul_of_nonneg_left hsx (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (s ^ (3 / 2 : ℝ)))
      rw [mul_add, mul_add] at hmain
      rw [hu s, hA]
      exact hmain.trans (add_le_add (add_le_add T1 T2) T3)
  have hgron := hgr T hT u A hum hbdK hstep t ⟨ht.1.le, ht.2⟩
  have hpa : 0 ≤ CS * ‖ξ‖ := mul_nonneg hCS0 hξ0
  have hqa : 0 ≤ 2 * CS * K * ‖ξ‖ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCS0) hK0) hξ0
  have hA' : A = ENNReal.ofReal ((CS * M + 2 * CS * K) * ‖ξ‖) := by
    rw [hA, hP, ← ENNReal.ofReal_mul hpa, ← ENNReal.ofReal_add (mul_nonneg hpa hM0) hqa]
    congr 1; ring
  have hinv : ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (t ^ (3 / 2 : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), Real.rpow_neg ht.1.le,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos ht.1 _).ne', ENNReal.ofReal_one]
  have hCgr : (Cgr : ℝ≥0∞) = ENNReal.ofReal (Cgr : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  calc normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z)
      = (ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (t ^ (3 / 2 : ℝ))) *
          normB I.geom (fun z => h t (z.1 + ξ, z.2) - h t z) := by rw [hinv, one_mul]
    _ = ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * u t := by rw [hu t]; ring
    _ ≤ ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * ((Cgr : ℝ≥0∞) * A) :=
        mul_le_mul_of_nonneg_left hgron zero_le
    _ = ENNReal.ofReal ((Cgr : ℝ) * (CS * M + 2 * CS * K) * ‖ξ‖ * t ^ (-(3 / 2 : ℝ))) := by
        rw [hA', hCgr, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
        congr 1; ring

end VPFPChaos
