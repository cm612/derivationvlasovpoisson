module

public import VPFPChaos.Limit.Estimates
public import VPFPChaos.Limit.Gronwall
public import VPFPChaos.Limit.Minkowski
public import VPFPChaos.Limit.Translate
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Group D, part 1: the Duhamel map and its estimates (blueprint `LIMIT.md`, D0-D1, Section 6)

The Duhamel map `duhamel σ fIn E h t = S_t f_in - ∫_0^t S_{t-s} ∇_v·(E_s h_s) ds`, the class
`BSolution` of families bounded in `B` (no continuity in time, Section 6 of the blueprint), and the
singular Volterra estimate `duhamel_estimate` (D1), with its corollary for `h_s E_s`.

Main declarations: `duhamel`, `BSolution`, `duhamel_measurable`, `duhamel_periodic`,
`duhamel_estimate`, `duhamel_sub_ae`, `duhamel_estimate_smul`, `measurable_normB_time`,
`normB_sub_le`, `normB_smul_le`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The Duhamel map for a bounded Borel field `E` (paper L240): `S_t f_in - ∫_0^t S_{t-s} ∇_v·(E_s h_s) ds`. -/
noncomputable def duhamel (σ : ℝ) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos) (h : ℝ → Phase → ℝ)
    (t : ℝ) (z : Phase) : ℝ :=
  Sfree σ t fIn z - ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z

/-- A family bounded in `B`: jointly measurable, periodic, bounded in `B` on `[0,T]`. No continuity in time is required. -/
structure BSolution (G : Geometry) (T : ℝ) (h : ℝ → Phase → ℝ) (Bd : ℝ) : Prop where
  meas : Measurable fun p : ℝ × Phase => h p.1 p.2
  periodic : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z
  bound : ∀ t ∈ Icc (0 : ℝ) T, normB G (h t) ≤ ENNReal.ofReal Bd

/-! ## Measurability -/

/-- Joint measurability of the Gaussian kernel in `(τ, q)`. -/
theorem measurable_gam_joint (σ : ℝ) :
    Measurable (fun p : ℝ × (Pos × Pos) => gam σ p.1 p.2) := by
  unfold gam
  fun_prop

/-- Joint measurability of the kernel `Γ_τ` of `S_τ ∇_v ·` in `(τ, q)`. -/
theorem measurable_gamD_joint (σ : ℝ) :
    Measurable (fun p : ℝ × (Pos × Pos) => gamD σ p.1 p.2) := by
  unfold gamD
  exact ((measurable_gam_joint σ).neg).smul (by fun_prop)

/-- Joint measurability of the shear map in `(τ, q, z)`. -/
theorem measurable_shearPt_joint :
    Measurable (fun x : ℝ × (Pos × Pos) × Phase => shearPt x.1 x.2.1 x.2.2) := by
  unfold shearPt
  fun_prop

/-- Joint measurability of the free semigroup in `(τ, z)`. -/
theorem measurable_Sfree (σ : ℝ) {fIn : Phase → ℝ} (hf : Measurable fIn) :
    Measurable (fun p : ℝ × Phase => Sfree σ p.1 fIn p.2) := by
  have hint : StronglyMeasurable (fun x : (ℝ × Phase) × (Pos × Pos) =>
      gam σ x.1.1 x.2 * fIn (shearPt x.1.1 x.2 x.1.2)) := by
    apply Measurable.stronglyMeasurable
    have m1 : Measurable (fun x : (ℝ × Phase) × (Pos × Pos) => (x.1.1, x.2)) := by fun_prop
    have m2 : Measurable (fun x : (ℝ × Phase) × (Pos × Pos) => (x.1.1, x.2, x.1.2)) := by fun_prop
    have h1 : Measurable (fun x : (ℝ × Phase) × (Pos × Pos) => gam σ x.1.1 x.2) :=
      (measurable_gam_joint σ).comp m1
    have h2 : Measurable (fun x : (ℝ × Phase) × (Pos × Pos) => fIn (shearPt x.1.1 x.2 x.1.2)) :=
      hf.comp (measurable_shearPt_joint.comp m2)
    exact h1.mul h2
  have h1 : Measurable (fun p : ℝ × Phase =>
      ∫ q : Pos × Pos, gam σ p.1 q * fIn (shearPt p.1 q p.2)) :=
    hint.integral_prod_right'.measurable
  have e0 : ∀ p : ℝ × Phase, Sfree σ p.1 fIn p.2 =
      if 0 < p.1 then ∫ q : Pos × Pos, gam σ p.1 q * fIn (shearPt p.1 q p.2) else fIn p.2 := by
    intro p
    unfold Sfree shearOp
    split_ifs <;> rfl
  have e : (fun p : ℝ × Phase => Sfree σ p.1 fIn p.2) = fun p : ℝ × Phase =>
      if 0 < p.1 then ∫ q : Pos × Pos, gam σ p.1 q * fIn (shearPt p.1 q p.2) else fIn p.2 :=
    funext e0
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) h1 (hf.comp measurable_snd)

/-- Joint measurability of the integrand `(τ, q, z) ↦ ⟨Γ_τ(q), g_s(shearPt τ q z)⟩`, with `τ = t - s`. -/
theorem measurable_sdivv_integrand {σ : ℝ} {F : ℝ → Phase → Pos}
    (hF : Measurable (fun p : ℝ × Phase => F p.1 p.2)) :
    Measurable (fun x : (ℝ × ℝ × Phase) × (Pos × Pos) =>
      inner ℝ (gamD σ (x.1.1 - x.1.2.1) x.2) (F x.1.2.1 (shearPt (x.1.1 - x.1.2.1) x.2 x.1.2.2))) := by
  have m1 : Measurable (fun x : (ℝ × ℝ × Phase) × (Pos × Pos) => (x.1.1 - x.1.2.1, x.2)) := by
    fun_prop
  have m2 : Measurable (fun x : (ℝ × ℝ × Phase) × (Pos × Pos) =>
      (x.1.1 - x.1.2.1, x.2, x.1.2.2)) := by fun_prop
  have hsS : Measurable (fun x : (ℝ × ℝ × Phase) × (Pos × Pos) => shearPt (x.1.1 - x.1.2.1) x.2 x.1.2.2) := by
    unfold shearPt
    fun_prop
  have hs1 : Measurable (fun x : (ℝ × ℝ × Phase) × (Pos × Pos) => x.1.2.1) := by fun_prop
  have m3 : Measurable (fun x : (ℝ × ℝ × Phase) × (Pos × Pos) =>
      (x.1.2.1, shearPt (x.1.1 - x.1.2.1) x.2 x.1.2.2)) := hs1.prodMk hsS
  have h1 : Measurable (fun x : (ℝ × ℝ × Phase) × (Pos × Pos) => gamD σ (x.1.1 - x.1.2.1) x.2) :=
    Measurable.comp (g := fun p : ℝ × (Pos × Pos) => gamD σ p.1 p.2)
      (f := fun x : (ℝ × ℝ × Phase) × (Pos × Pos) => (x.1.1 - x.1.2.1, x.2)) (measurable_gamD_joint σ) m1
  have h2 : Measurable (fun x : (ℝ × ℝ × Phase) × (Pos × Pos) =>
      F x.1.2.1 (shearPt (x.1.1 - x.1.2.1) x.2 x.1.2.2)) :=
    Measurable.comp (g := fun p : ℝ × Phase => F p.1 p.2)
      (f := fun x : (ℝ × ℝ × Phase) × (Pos × Pos) => (x.1.2.1, shearPt (x.1.1 - x.1.2.1) x.2 x.1.2.2))
      hF m3
  exact Measurable.inner (f := fun x : (ℝ × ℝ × Phase) × (Pos × Pos) => gamD σ (x.1.1 - x.1.2.1) x.2)
    (g := fun x : (ℝ × ℝ × Phase) × (Pos × Pos) => F x.1.2.1 (shearPt (x.1.1 - x.1.2.1) x.2 x.1.2.2)) h1 h2

/-- Joint measurability of the time-parametrised `S_{t-s} ∇_v ·` integrand. -/
theorem measurable_SdivV_param (σ : ℝ) {F : ℝ → Phase → Pos}
    (hF : Measurable (fun p : ℝ × Phase => F p.1 p.2)) :
    Measurable (fun x : ℝ × ℝ × Phase => SdivV σ (x.1 - x.2.1) (F x.2.1) x.2.2) := by
  have hint := (measurable_sdivv_integrand (σ := σ) hF).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Pos × Pos)))
  exact hint.measurable

/-- Measurability of a parametric interval integral `(t, z) ↦ ∫_0^t Ψ(t, s, z) ds`. -/
theorem measurable_interval_param {Ψ : ℝ × ℝ × Phase → ℝ} (hΨ : Measurable Ψ) :
    Measurable (fun p : ℝ × Phase => ∫ s in (0 : ℝ)..p.1, Ψ (p.1, s, p.2)) := by
  set g : (ℝ × Phase) × ℝ → ℝ := fun x => Ψ (x.1.1, x.2, x.1.2) with hg_def
  have hm : Measurable (fun x : (ℝ × Phase) × ℝ => (x.1.1, x.2, x.1.2)) := by fun_prop
  have hg : Measurable g := hΨ.comp hm
  have hS1 : MeasurableSet {x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc (0 : ℝ) x.1.1} := by
    have e : {x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc (0 : ℝ) x.1.1}
        = {x : (ℝ × Phase) × ℝ | 0 < x.2} ∩ {x : (ℝ × Phase) × ℝ | x.2 ≤ x.1.1} := by
      ext x; simp [Set.mem_Ioc]
    rw [e]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hS2 : MeasurableSet {x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc x.1.1 (0 : ℝ)} := by
    have e : {x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc x.1.1 (0 : ℝ)}
        = {x : (ℝ × Phase) × ℝ | x.1.1 < x.2} ∩ {x : (ℝ × Phase) × ℝ | x.2 ≤ 0} := by
      ext x; simp [Set.mem_Ioc]
    rw [e]
    exact (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hm1 := hg.indicator hS1
  have hm2 := hg.indicator hS2
  have key : ∀ p : ℝ × Phase, ∫ s in (0 : ℝ)..p.1, Ψ (p.1, s, p.2)
      = (∫ s, ({x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc (0 : ℝ) x.1.1}.indicator g) (p, s))
        - ∫ s, ({x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc x.1.1 (0 : ℝ)}.indicator g) (p, s) := by
    intro p
    have i1 : ∀ s : ℝ, ({x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc (0 : ℝ) x.1.1}.indicator g) (p, s)
        = (Ioc (0 : ℝ) p.1).indicator (fun s => Ψ (p.1, s, p.2)) s := by
      intro s
      by_cases hs : s ∈ Ioc (0 : ℝ) p.1
      · rw [Set.indicator_of_mem (show (p, s) ∈ {x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc (0 : ℝ) x.1.1} from hs),
          Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem (show (p, s) ∉ {x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc (0 : ℝ) x.1.1} from hs),
          Set.indicator_of_notMem hs]
    have i2 : ∀ s : ℝ, ({x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc x.1.1 (0 : ℝ)}.indicator g) (p, s)
        = (Ioc p.1 (0 : ℝ)).indicator (fun s => Ψ (p.1, s, p.2)) s := by
      intro s
      by_cases hs : s ∈ Ioc p.1 (0 : ℝ)
      · rw [Set.indicator_of_mem (show (p, s) ∈ {x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc x.1.1 (0 : ℝ)} from hs),
          Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem (show (p, s) ∉ {x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc x.1.1 (0 : ℝ)} from hs),
          Set.indicator_of_notMem hs]
    simp only [i1, i2]
    rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
    unfold intervalIntegral
    rfl
  have e2 : (fun p : ℝ × Phase => ∫ s in (0 : ℝ)..p.1, Ψ (p.1, s, p.2))
      = fun p : ℝ × Phase => (∫ s, ({x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc (0 : ℝ) x.1.1}.indicator g) (p, s))
        - ∫ s, ({x : (ℝ × Phase) × ℝ | x.2 ∈ Ioc x.1.1 (0 : ℝ)}.indicator g) (p, s) := funext key
  rw [e2]
  exact (hm1.stronglyMeasurable.integral_prod_right'.measurable).sub
    (hm2.stronglyMeasurable.integral_prod_right'.measurable)

/-- **Measurability of the Duhamel map** (jointly in `(t, z)`). -/
theorem duhamel_measurable (σ : ℝ) {fIn : Phase → ℝ} (hf : Measurable fIn) {E : ℝ → Pos → Pos}
    (hE : Measurable fun p : ℝ × Pos => E p.1 p.2) {h : ℝ → Phase → ℝ}
    (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) :
    Measurable fun p : ℝ × Phase => duhamel σ fIn E h p.1 p.2 := by
  have hEj : Measurable (fun p : ℝ × Phase => E p.1 p.2.1) :=
    hE.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hFj : Measurable (fun p : ℝ × Phase => h p.1 p.2 • E p.1 p.2.1) := hh.smul hEj
  have hI := measurable_interval_param (measurable_SdivV_param σ (F := fun s w => h s w • E s w.1) hFj)
  have e : (fun p : ℝ × Phase => duhamel σ fIn E h p.1 p.2)
      = fun p : ℝ × Phase => Sfree σ p.1 fIn p.2
        - ∫ s in (0 : ℝ)..p.1, SdivV σ (p.1 - s) (fun w => h s w • E s w.1) p.2 := rfl
  rw [e]
  exact (measurable_Sfree σ hf).sub hI

/-! ## Periodicity -/

/-- The shear map commutes with translations of the position variable of the end point. -/
theorem shearPt_add_period (τ : ℝ) (q : Pos × Pos) (y : Pos) (z : Phase) :
    shearPt τ q (z.1 + y, z.2) = ((shearPt τ q z).1 + y, (shearPt τ q z).2) := by
  unfold shearPt
  refine Prod.ext ?_ rfl
  show z.1 + y - q.1 - τ • (z.2 - q.2) = z.1 - q.1 - τ • (z.2 - q.2) + y
  abel

/-- The free semigroup preserves periodicity in the position variable. -/
theorem Sfree_periodic (G : Geometry) (σ τ : ℝ) {h : Phase → ℝ}
    (hh : ∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) :
    ∀ y ∈ G.periods, ∀ z : Phase, Sfree σ τ h (z.1 + y, z.2) = Sfree σ τ h z := by
  intro y hy z
  unfold Sfree
  split_ifs
  · unfold shearOp
    congr 1
    funext q
    rw [shearPt_add_period, hh y hy]
  · exact hh y hy z

/-- `S_τ ∇_v ·` preserves periodicity of the vector field in the position variable. -/
theorem SdivV_periodic (G : Geometry) (σ τ : ℝ) {g : Phase → Pos}
    (hg : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∀ y ∈ G.periods, ∀ z : Phase, SdivV σ τ g (z.1 + y, z.2) = SdivV σ τ g z := by
  intro y hy z
  rw [SdivV_eq, SdivV_eq]
  congr 1
  funext q
  rw [shearPt_add_period, hg y hy]

/-- **Periodicity of the Duhamel map** in the position variable (for periodic data and field). -/
theorem duhamel_periodic (G : Geometry) (σ : ℝ) {fIn : Phase → ℝ}
    (hf : ∀ y ∈ G.periods, ∀ z : Phase, fIn (z.1 + y, z.2) = fIn z)
    {E : ℝ → Pos → Pos} (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x)
    {h : ℝ → Phase → ℝ} (hh : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z)
    (t : ℝ) : ∀ y ∈ G.periods, ∀ z : Phase, duhamel σ fIn E h t (z.1 + y, z.2) = duhamel σ fIn E h t z := by
  intro y hy z
  unfold duhamel
  rw [Sfree_periodic G σ t hf y hy z]
  congr 1
  congr 1
  funext s
  have hg : ∀ y ∈ G.periods, ∀ w : Phase,
      (fun w : Phase => h s w • E s w.1) (w.1 + y, w.2) = (fun w : Phase => h s w • E s w.1) w := by
    intro y hy w
    show h s (w.1 + y, w.2) • E s (w.1 + y) = h s w • E s w.1
    rw [hh s y hy w, hEper s y hy w.1]
  exact SdivV_periodic G σ (t - s) hg y hy z

/-! ## Norm lemmas -/

/-- Triangle inequality for the difference in `B`. -/
theorem normB_sub_le (G : Geometry) (f g : Phase → ℝ) :
    normB G (fun z => f z - g z) ≤ normB G f + normB G g := by
  unfold normB
  have hA : eLpNorm (fun z => f z - g z) 1 (volume.restrict G.domain)
      ≤ eLpNorm f 1 (volume.restrict G.domain) + eLpNorm g 1 (volume.restrict G.domain) :=
    eLpNorm_sub_le (by norm_num)
  have hB : eLpNorm (fun z => jb z.2 ^ 4 • (f z - g z)) 256 (volume.restrict G.domain)
      ≤ eLpNorm (fun z => jb z.2 ^ 4 • f z) 256 (volume.restrict G.domain)
        + eLpNorm (fun z => jb z.2 ^ 4 • g z) 256 (volume.restrict G.domain) := by
    have e : (fun z : Phase => jb z.2 ^ 4 • (f z - g z))
        = (fun z : Phase => jb z.2 ^ 4 • f z) - (fun z : Phase => jb z.2 ^ 4 • g z) := by
      funext z
      simp only [Pi.sub_apply, smul_sub]
    rw [e]
    exact eLpNorm_sub_le (by norm_num)
  exact (add_le_add hA hB).trans (le_of_eq (by ring))

/-- `normB` is invariant under sign change. -/
theorem normB_neg_eq (G : Geometry) (f : Phase → ℝ) :
    normB G (fun z => -f z) = normB G f := by
  unfold normB
  have h1 : eLpNorm (fun z : Phase => -f z) 1 (volume.restrict G.domain)
      = eLpNorm f 1 (volume.restrict G.domain) := eLpNorm_neg f 1 _
  have h2 : eLpNorm (fun z : Phase => jb z.2 ^ 4 • -f z) 256 (volume.restrict G.domain)
      = eLpNorm (fun z : Phase => jb z.2 ^ 4 • f z) 256 (volume.restrict G.domain) := by
    have e : (fun z : Phase => jb z.2 ^ 4 • -f z) = -(fun z : Phase => jb z.2 ^ 4 • f z) := by
      funext z
      simp only [Pi.neg_apply, smul_neg]
    rw [e, eLpNorm_neg]
  rw [h1, h2]

/-- `eLpNorm` of `M ‖f‖` for a constant `M ≥ 0`. -/
theorem eLpNorm_const_mul_norm {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {f : α → F} (hf : AEStronglyMeasurable f μ) {M : ℝ} (hM : 0 ≤ M)
    (p : ℝ≥0∞) :
    eLpNorm (fun x => M * ‖f x‖) p μ = ENNReal.ofReal M * eLpNorm f p μ := by
  have h := eLpNorm_const_smul (μ := μ) (p := p) M (fun x => ‖f x‖)
  rw [eLpNorm_norm f hf] at h
  have e : (M • fun x => ‖f x‖) = fun x => M * ‖f x‖ := by
    funext x
    simp [smul_eq_mul]
  rw [e, Real.eNorm_of_nonneg hM] at h
  exact h

/-- Scaling bound: `‖h E‖_B ≤ M ‖h‖_B` if `‖E‖ ≤ M` pointwise. -/
theorem normB_smul_le (G : Geometry) {h : Phase → ℝ} (hh : Measurable h) {c : Phase → Pos}
    (hc : Measurable c) {M : ℝ} (hM : 0 ≤ M) (hcM : ∀ z, ‖c z‖ ≤ M) :
    normB G (fun z => h z • c z) ≤ ENNReal.ofReal M * normB G h := by
  have hjb : Measurable (fun z : Phase => jb z.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  have hjbn : ∀ z : Phase, 0 ≤ jb z.2 ^ 4 := fun z => pow_nonneg (jb_pos z.2).le 4
  have hmeas : Measurable (fun z => h z • c z) := hh.smul hc
  have hmeas2 : Measurable (fun z => jb z.2 ^ 4 • h z) := hjb.smul hh
  have hL1 : eLpNorm (fun z => h z • c z) 1 (volume.restrict G.domain)
      ≤ eLpNorm (fun z => M * ‖h z‖) 1 (volume.restrict G.domain) := by
    refine eLpNorm_mono_real hmeas.aestronglyMeasurable (fun z => ?_)
    show ‖h z • c z‖ ≤ M * ‖h z‖
    rw [norm_smul]
    calc ‖h z‖ * ‖c z‖ ≤ ‖h z‖ * M := mul_le_mul_of_nonneg_left (hcM z) (norm_nonneg _)
      _ = M * ‖h z‖ := mul_comm _ _
  have hL2 : eLpNorm (fun z => jb z.2 ^ 4 • (h z • c z)) 256 (volume.restrict G.domain)
      ≤ eLpNorm (fun z => M * ‖jb z.2 ^ 4 • h z‖) 256 (volume.restrict G.domain) := by
    refine eLpNorm_mono_real (hjb.smul hmeas).aestronglyMeasurable (fun z => ?_)
    show ‖jb z.2 ^ 4 • (h z • c z)‖ ≤ M * ‖jb z.2 ^ 4 • h z‖
    have e1 : ‖jb z.2 ^ 4 • (h z • c z)‖ = jb z.2 ^ 4 * (‖h z‖ * ‖c z‖) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hjbn z)]
    have e2 : ‖jb z.2 ^ 4 • h z‖ = jb z.2 ^ 4 * ‖h z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hjbn z)]
    rw [e1, e2]
    have h1 : ‖c z‖ ≤ M := hcM z
    have h2 : 0 ≤ ‖h z‖ := norm_nonneg _
    have h3 : 0 ≤ jb z.2 ^ 4 := hjbn z
    calc jb z.2 ^ 4 * (‖h z‖ * ‖c z‖) ≤ jb z.2 ^ 4 * (‖h z‖ * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) h3
      _ = M * (jb z.2 ^ 4 * ‖h z‖) := by ring
  have hR1 : eLpNorm (fun z => M * ‖h z‖) 1 (volume.restrict G.domain)
      = ENNReal.ofReal M * eLpNorm h 1 (volume.restrict G.domain) :=
    eLpNorm_const_mul_norm hh.aestronglyMeasurable hM 1
  have hR2 : eLpNorm (fun z => M * ‖jb z.2 ^ 4 • h z‖) 256 (volume.restrict G.domain)
      = ENNReal.ofReal M * eLpNorm (fun z => jb z.2 ^ 4 • h z) 256 (volume.restrict G.domain) :=
    eLpNorm_const_mul_norm hmeas2.aestronglyMeasurable hM 256
  calc normB G (fun z => h z • c z)
      = eLpNorm (fun z => h z • c z) 1 (volume.restrict G.domain)
        + eLpNorm (fun z => jb z.2 ^ 4 • (h z • c z)) 256 (volume.restrict G.domain) := rfl
    _ ≤ eLpNorm (fun z => M * ‖h z‖) 1 (volume.restrict G.domain)
        + eLpNorm (fun z => M * ‖jb z.2 ^ 4 • h z‖) 256 (volume.restrict G.domain) := add_le_add hL1 hL2
    _ = ENNReal.ofReal M * normB G h := by rw [hR1, hR2, normB, mul_add]

/-- The `B`-norm of a jointly measurable family is measurable in time. -/
theorem measurable_normB_time (G : Geometry) {h : ℝ → Phase → ℝ}
    (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) : Measurable (fun t => normB G (h t)) := by
  have hjb : Measurable (fun p : ℝ × Phase => jb p.2.2 ^ 4) :=
    (measurable_jb.comp (measurable_snd.comp measurable_snd)).pow_const 4
  have hm_t : ∀ t, Measurable (h t) := fun t =>
    Measurable.comp (g := fun p : ℝ × Phase => h p.1 p.2) (f := fun z : Phase => (t, z)) hh
      (measurable_const.prodMk measurable_id)
  have e : ∀ t, normB G (h t) = (∫⁻ z in G.domain, ‖h t z‖ₑ)
      + (∫⁻ z in G.domain, ‖jb z.2 ^ 4 • h t z‖ₑ ^ (256 : ℝ)) ^ (1 / (256 : ℝ)) := by
    intro t
    unfold normB
    have hjbz : Measurable (fun z : Phase => jb z.2 ^ 4) :=
      (measurable_jb.comp measurable_snd).pow_const 4
    rw [eLpNorm_one_eq_lintegral_eNorm (hm_t t).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 256) (by norm_num) (by norm_num)
        (f := fun z => jb z.2 ^ 4 • h t z) (hjbz.smul (hm_t t)).aestronglyMeasurable]
    simp
  have m1 : Measurable (fun t => ∫⁻ z in G.domain, ‖h t z‖ₑ) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict G.domain)
      (f := fun p : ℝ × Phase => ‖h p.1 p.2‖ₑ) hh.eNorm
  have m2 : Measurable (fun t => ∫⁻ z in G.domain, ‖jb z.2 ^ 4 • h t z‖ₑ ^ (256 : ℝ)) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict G.domain)
      (f := fun p : ℝ × Phase => ‖jb p.2.2 ^ 4 • h p.1 p.2‖ₑ ^ (256 : ℝ))
      ((hjb.smul hh).eNorm.pow_const _)
  have : (fun t => normB G (h t)) = fun t => (∫⁻ z in G.domain, ‖h t z‖ₑ)
      + (∫⁻ z in G.domain, ‖jb z.2 ^ 4 • h t z‖ₑ ^ (256 : ℝ)) ^ (1 / (256 : ℝ)) := funext e
  rw [this]
  exact m1.add (m2.pow_const _)

/-- The `L¹` part of `normB` is bounded by `normB`. -/
theorem lintegral_enorm_le_normB (G : Geometry) {h : Phase → ℝ} (hh : Measurable h) :
    ∫⁻ z in G.domain, ‖h z‖ₑ ≤ normB G h := by
  unfold normB
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
  exact le_self_add

/-! ## Kernel facts -/

/-- The singular kernel `(t-s)^{-1/2}` is integrable on `(0,t]`, `t ∈ [0,1]`. -/
theorem lintegral_kernel_lt_top {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) < ⊤ := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hc := hi.comp_sub_left t
  have hc' : IntervalIntegrable (fun x : ℝ => (t - x) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    simp only [sub_zero, sub_self] at hc
    exact hc.symm
  have hint : IntegrableOn (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 hc'
  exact hint.lintegral_lt_top

/-- `SdivV` at time `0` vanishes (the kernel `gamD σ 0` is `0`). -/
theorem SdivV_zero_time (σ : ℝ) (g : Phase → Pos) (z : Phase) : SdivV σ 0 g z = 0 := by
  rw [SdivV_eq]
  have : ∀ q : Pos × Pos, gamD σ 0 q = 0 := fun q => by simp [gamD]
  simp [this]

/-- The bound `(E2)` on all of `[0,1]`: at `τ = 0` both sides vanish. -/
theorem normB_SdivV_le' (G : Geometry) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ g : Phase → Pos, Measurable g →
      (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (C * τ ^ (-(1 / 2 : ℝ))) * normB G g := by
  obtain ⟨C, hC0, hC⟩ := SdivV_normB_le G σ hσ
  refine ⟨C, hC0, fun τ hτ g hg hper => ?_⟩
  rcases hτ.1.eq_or_lt with h0 | hpos
  · subst h0
    have hz : SdivV σ 0 g = fun _ => 0 := funext (SdivV_zero_time σ g)
    rw [hz]
    have : normB G (fun _ : Phase => (0 : ℝ)) = 0 := by
      unfold normB
      simp
    rw [this]
    exact zero_le
  · exact hC τ ⟨hpos, hτ.2⟩ g hg hper

/-- `eLpNorm` in `L^256` as an explicit lintegral. -/
theorem eLpNorm256_eq {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 256 μ = (∫⁻ x, ‖f x‖ₑ ^ (256 : ℝ) ∂μ) ^ (1 / (256 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  norm_num

/-- **(D1) Duhamel estimate** (general field). For a jointly measurable, periodic field `F` bounded
in `B` on `[0,T]`, `T ∈ (0,1]`, the time integral `∫_0^t S_{t-s} ∇_v·F_s ds` is a.e. absolutely
convergent in `z` and bounded in `B` by the singular Volterra kernel `(t-s)^{-1/2}` applied to
`‖F_s‖_B`. -/
theorem duhamel_estimate (G : Geometry) (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ), T ∈ Ioc (0 : ℝ) 1 →
    ∀ (F : ℝ → Phase → Pos), Measurable (fun p : ℝ × Phase => F p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ z : Phase, F t (z.1 + y, z.2) = F t z) →
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (F t) ≤ K) →
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ᵐ z ∂(volume.restrict G.domain), IntervalIntegrable (fun s => SdivV σ (t - s) (F s) z) volume 0 t) ∧
        normB G (fun z => ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F s) z)
          ≤ ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s) := by
  obtain ⟨C, hC0, hC⟩ := normB_SdivV_le' G σ hσ
  refine ⟨C, hC0, fun T hT F hF hper hK t ht => ?_⟩
  obtain ⟨K, hKb⟩ := hK
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT.2⟩
  have hFs : ∀ s, Measurable (F s) := fun s => hF.comp (measurable_const.prodMk measurable_id)
  -- joint measurability of `(s, z) ↦ S_{t-s} ∇_v·F_s (z)` for fixed `t`
  have hA : Measurable (fun p : ℝ × Phase => SdivV σ (t - p.1) (F p.1) p.2) :=
    Measurable.comp (g := fun x : ℝ × ℝ × Phase => SdivV σ (x.1 - x.2.1) (F x.2.1) x.2.2)
      (f := fun p : ℝ × Phase => (t, p)) (measurable_SdivV_param σ hF)
      (measurable_const.prodMk measurable_id)
  have hAs : ∀ s, Measurable (fun z => SdivV σ (t - s) (F s) z) := fun s =>
    Measurable.comp (g := fun p : ℝ × Phase => SdivV σ (t - p.1) (F p.1) p.2)
      (f := fun z : Phase => (s, z)) hA (measurable_const.prodMk measurable_id)
  have hmeasA' : Measurable (fun q : Phase × ℝ => ‖SdivV σ (t - q.2) (F q.2) q.1‖ₑ) :=
    Measurable.eNorm (Measurable.comp (g := fun p : ℝ × Phase => SdivV σ (t - p.1) (F p.1) p.2)
      (f := fun q : Phase × ℝ => (q.2, q.1)) hA measurable_swap)
  -- the pointwise bound on each `s`
  have hbd : ∀ s ∈ Ioc (0 : ℝ) t, normB G (fun z => SdivV σ (t - s) (F s) z)
      ≤ ENNReal.ofReal (C * (t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s) := by
    intro s hs
    exact hC (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht1.2]⟩ (F s) (hFs s) (hper s)
  obtain ⟨W, hW⟩ : ∃ W : Phase → ℝ, W = fun z => ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (F s) z := ⟨_, rfl⟩
  rw [← hW]
  have hWm : Measurable W := by
    rw [hW]
    exact Measurable.comp (g := fun p : ℝ × Phase => ∫ s in (0 : ℝ)..p.1, SdivV σ (p.1 - s) (F s) p.2)
      (f := fun z : Phase => (t, z))
      (measurable_interval_param (Ψ := fun x : ℝ × ℝ × Phase => SdivV σ (x.1 - x.2.1) (F x.2.1) x.2.2)
        (measurable_SdivV_param σ hF)) (measurable_const.prodMk measurable_id)
  have hWpt : ∀ z, ‖W z‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) t, ‖SdivV σ (t - s) (F s) z‖ₑ := by
    intro z
    rw [hW]
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1]
    exact eNorm_integral_le_lintegral_eNorm _
  -- Tonelli
  have hswap : ∫⁻ z in G.domain, ∫⁻ s in Ioc (0 : ℝ) t, ‖SdivV σ (t - s) (F s) z‖ₑ
      = ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ z in G.domain, ‖SdivV σ (t - s) (F s) z‖ₑ :=
    lintegral_lintegral_swap (f := fun z s => ‖SdivV σ (t - s) (F s) z‖ₑ) hmeasA'.aemeasurable
  -- the `L¹` part
  have hL1 : ∫⁻ z in G.domain, ‖W z‖ₑ
      ≤ ∫⁻ s in Ioc (0 : ℝ) t, eLpNorm (fun z => SdivV σ (t - s) (F s) z) 1 (volume.restrict G.domain) := by
    calc ∫⁻ z in G.domain, ‖W z‖ₑ
        ≤ ∫⁻ z in G.domain, ∫⁻ s in Ioc (0 : ℝ) t, ‖SdivV σ (t - s) (F s) z‖ₑ := lintegral_mono hWpt
      _ = ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ z in G.domain, ‖SdivV σ (t - s) (F s) z‖ₑ := hswap
      _ = ∫⁻ s in Ioc (0 : ℝ) t, eLpNorm (fun z => SdivV σ (t - s) (F s) z) 1 (volume.restrict G.domain) := by
        refine lintegral_congr fun s => ?_
        rw [eLpNorm_one_eq_lintegral_eNorm (hAs s).aestronglyMeasurable]
  -- the `L^256` part, by Minkowski's integral inequality
  have hjbz : Measurable (fun z : Phase => jb z.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  have hnorm : ∀ (s : ℝ) (z : Phase), ENNReal.ofReal (jb z.2 ^ 4) * ‖SdivV σ (t - s) (F s) z‖ₑ
      = ‖jb z.2 ^ 4 • SdivV σ (t - s) (F s) z‖ₑ := by
    intro s z
    rw [eNorm_smul, Real.eNorm_of_nonneg (pow_nonneg (jb_pos z.2).le 4)]
  have hpt : ∀ z, ‖jb z.2 ^ 4 • W z‖ₑ
      ≤ ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (jb z.2 ^ 4) * ‖SdivV σ (t - s) (F s) z‖ₑ := by
    intro z
    have hj : 0 ≤ jb z.2 ^ 4 := pow_nonneg (jb_pos z.2).le 4
    rw [eNorm_smul, Real.eNorm_of_nonneg hj, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left (hWpt z) zero_le
  have hF2m : Measurable (fun p : ℝ × Phase =>
      ENNReal.ofReal (jb p.2.2 ^ 4) * ‖SdivV σ (t - p.1) (F p.1) p.2‖ₑ) :=
    (ENNReal.measurable_ofReal.comp ((measurable_jb.comp (measurable_snd.comp measurable_snd)).pow_const 4)).mul
      hA.eNorm
  have hmink := minkowski_integral (μ := volume.restrict G.domain) (ν := volume.restrict (Ioc (0 : ℝ) t))
    (F := fun s z => ENNReal.ofReal (jb z.2 ^ 4) * ‖SdivV σ (t - s) (F s) z‖ₑ) hF2m (p := (256 : ℝ))
    (by norm_num)
  have hL2 : eLpNorm (fun z => jb z.2 ^ 4 • W z) 256 (volume.restrict G.domain)
      ≤ ∫⁻ s in Ioc (0 : ℝ) t, eLpNorm (fun z => jb z.2 ^ 4 • SdivV σ (t - s) (F s) z) 256
          (volume.restrict G.domain) := by
    calc eLpNorm (fun z => jb z.2 ^ 4 • W z) 256 (volume.restrict G.domain)
        = (∫⁻ z in G.domain, ‖jb z.2 ^ 4 • W z‖ₑ ^ (256 : ℝ)) ^ (1 / (256 : ℝ)) :=
          eLpNorm256_eq (hjbz.smul hWm).aestronglyMeasurable
      _ ≤ (∫⁻ z in G.domain, (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (jb z.2 ^ 4) * ‖SdivV σ (t - s) (F s) z‖ₑ)
            ^ (256 : ℝ)) ^ (1 / (256 : ℝ)) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun z => ENNReal.rpow_le_rpow (hpt z) (by norm_num))
            (by norm_num)
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, (∫⁻ z in G.domain, (ENNReal.ofReal (jb z.2 ^ 4)
            * ‖SdivV σ (t - s) (F s) z‖ₑ) ^ (256 : ℝ)) ^ (1 / (256 : ℝ)) := hmink
      _ = ∫⁻ s in Ioc (0 : ℝ) t, eLpNorm (fun z => jb z.2 ^ 4 • SdivV σ (t - s) (F s) z) 256
          (volume.restrict G.domain) := by
        refine lintegral_congr fun s => ?_
        rw [eLpNorm256_eq (f := fun z => jb z.2 ^ 4 • SdivV σ (t - s) (F s) z)
          (hjbz.smul (hAs s)).aestronglyMeasurable]
        simp only [hnorm]
  -- the norm bound
  have hmain : normB G W ≤ ∫⁻ s in Ioc (0 : ℝ) t, normB G (fun z => SdivV σ (t - s) (F s) z) := by
    calc normB G W
        = (∫⁻ z in G.domain, ‖W z‖ₑ) + eLpNorm (fun z => jb z.2 ^ 4 • W z) 256 (volume.restrict G.domain) := by
          unfold normB
          rw [eLpNorm_one_eq_lintegral_eNorm hWm.aestronglyMeasurable]
      _ ≤ (∫⁻ s in Ioc (0 : ℝ) t, eLpNorm (fun z => SdivV σ (t - s) (F s) z) 1 (volume.restrict G.domain))
          + ∫⁻ s in Ioc (0 : ℝ) t, eLpNorm (fun z => jb z.2 ^ 4 • SdivV σ (t - s) (F s) z) 256
            (volume.restrict G.domain) := add_le_add hL1 hL2
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, (eLpNorm (fun z => SdivV σ (t - s) (F s) z) 1 (volume.restrict G.domain)
          + eLpNorm (fun z => jb z.2 ^ 4 • SdivV σ (t - s) (F s) z) 256 (volume.restrict G.domain)) :=
          le_lintegral_add _ _
      _ = ∫⁻ s in Ioc (0 : ℝ) t, normB G (fun z => SdivV σ (t - s) (F s) z) := rfl
  have hchain : ∫⁻ s in Ioc (0 : ℝ) t, normB G (fun z => SdivV σ (t - s) (F s) z)
      ≤ ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s) := by
    calc ∫⁻ s in Ioc (0 : ℝ) t, normB G (fun z => SdivV σ (t - s) (F s) z)
        ≤ ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (C * (t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s) :=
          setLIntegral_mono' measurableSet_Ioc (fun s hs => hbd s hs)
      _ = ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal C * (ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s)) := by
          refine lintegral_congr fun s => ?_
          rw [ENNReal.ofReal_mul hC0, mul_assoc]
      _ = ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine ⟨?_, hmain.trans hchain⟩
  -- finiteness of the kernel integral against `normB (F s)`
  have hQ : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s) < ⊤ := by
    have hle : ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (F s)
        ≤ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * (K : ℝ≥0∞) := by
      refine setLIntegral_mono' measurableSet_Ioc (fun s hs => ?_)
      exact mul_le_mul_of_nonneg_left (hKb s ⟨hs.1.le, hs.2.trans ht.2⟩) zero_le
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top (lintegral_kernel_lt_top ht1) ENNReal.coe_lt_top
  have hfin : ∫⁻ s in Ioc (0 : ℝ) t, normB G (fun z => SdivV σ (t - s) (F s) z) < ⊤ :=
    lt_of_le_of_lt hchain (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ)
  have hIfin : ∫⁻ z in G.domain, ∫⁻ s in Ioc (0 : ℝ) t, ‖SdivV σ (t - s) (F s) z‖ₑ < ⊤ := by
    rw [hswap]
    exact lt_of_le_of_lt (lintegral_mono fun s => lintegral_enorm_le_normB G (hAs s)) hfin
  have hIm : Measurable (fun z => ∫⁻ s in Ioc (0 : ℝ) t, ‖SdivV σ (t - s) (F s) z‖ₑ) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))
      (f := fun q : Phase × ℝ => ‖SdivV σ (t - q.2) (F q.2) q.1‖ₑ) hmeasA'
  have hae : ∀ᵐ z ∂(volume.restrict G.domain), ∫⁻ s in Ioc (0 : ℝ) t, ‖SdivV σ (t - s) (F s) z‖ₑ < ⊤ :=
    ae_lt_top hIm hIfin.ne
  filter_upwards [hae] with z hz
  have hmz : Measurable (fun s => SdivV σ (t - s) (F s) z) :=
    Measurable.comp (g := fun p : ℝ × Phase => SdivV σ (t - p.1) (F p.1) p.2)
      (f := fun s : ℝ => (s, z)) hA (measurable_id.prodMk measurable_const)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 ⟨hmz.aestronglyMeasurable, hz⟩

/-! ## Linearity of `SdivV` in the field -/

/-- For `τ ∈ (0,1]` and an integrable-in-`B` field `g`, the velocity integral defining `SdivV` is
integrable in `q` for a.e. `z`. -/
theorem SdivV_integrable_ae (G : Geometry) (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    {g : Phase → Pos} (hg : Measurable g)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z)
    (hgfin : ∫⁻ z in G.domain, ‖g z‖ₑ < ⊤) :
    ∀ᵐ z ∂(volume.restrict G.domain),
      Integrable (fun q : Pos × Pos => inner ℝ (gamD σ τ q) (g (shearPt τ q z))) := by
  have m0 : Measurable (fun q : Pos × Pos => ((τ, q) : ℝ × (Pos × Pos))) :=
    measurable_const.prodMk measurable_id
  have hgq : Measurable (fun q : Pos × Pos => gamD σ τ q) :=
    Measurable.comp (g := fun p : ℝ × (Pos × Pos) => gamD σ p.1 p.2)
      (f := fun q : Pos × Pos => ((τ, q) : ℝ × (Pos × Pos))) (measurable_gamD_joint σ) m0
  have hki : ∫⁻ q, ENNReal.ofReal (‖gamD σ τ q‖) < ⊤ :=
    lintegral_ofReal_lt_top_of_jb (k := fun q => ‖gamD σ τ q‖) (fun q => norm_nonneg _)
      (integrable_gamD_jb σ hσ hτ)
  have m1 : Measurable (fun x : Phase × (Pos × Pos) => ((τ, (x.2, x.1)) : ℝ × ((Pos × Pos) × Phase))) :=
    measurable_const.prodMk (measurable_snd.prodMk measurable_fst)
  have hsh : Measurable (fun x : Phase × (Pos × Pos) => shearPt τ x.2 x.1) :=
    Measurable.comp (g := fun p : ℝ × (Pos × Pos) × Phase => shearPt p.1 p.2.1 p.2.2)
      (f := fun x : Phase × (Pos × Pos) => ((τ, (x.2, x.1)) : ℝ × ((Pos × Pos) × Phase)))
      measurable_shearPt_joint m1
  have hΨm : Measurable (fun x : Phase × (Pos × Pos) =>
      inner ℝ (gamD σ τ x.2) (g (shearPt τ x.2 x.1))) :=
    Measurable.inner (hgq.comp measurable_snd) (hg.comp hsh)
  exact ae_integrable_shear G τ (k := fun q => ‖gamD σ τ q‖) hgq.norm hki
    (Ψ := fun q z => inner ℝ (gamD σ τ q) (g (shearPt τ q z))) hΨm (g := g) hg.eNorm hper hgfin
    (fun q z => enorm_inner_le _ _)

/-- Linearity of `SdivV` in the field, for a.e. `z`. -/
theorem SdivV_sub_ae (G : Geometry) (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    {g1 g2 : Phase → Pos} (hg1 : Measurable g1) (hg2 : Measurable g2)
    (hp1 : ∀ y ∈ G.periods, ∀ z : Phase, g1 (z.1 + y, z.2) = g1 z)
    (hp2 : ∀ y ∈ G.periods, ∀ z : Phase, g2 (z.1 + y, z.2) = g2 z)
    (hf1 : ∫⁻ z in G.domain, ‖g1 z‖ₑ < ⊤) (hf2 : ∫⁻ z in G.domain, ‖g2 z‖ₑ < ⊤) :
    ∀ᵐ z ∂(volume.restrict G.domain),
      SdivV σ τ (fun w => g1 w - g2 w) z = SdivV σ τ g1 z - SdivV σ τ g2 z := by
  filter_upwards [SdivV_integrable_ae G σ hσ hτ hg1 hp1 hf1,
    SdivV_integrable_ae G σ hσ hτ hg2 hp2 hf2] with z h1 h2
  unfold SdivV shearOpD
  rw [← integral_sub h1 h2]
  congr 1
  funext q
  simp only [inner_sub_right]

/-! ## Helpers for the difference identity -/

theorem measurable_field_fst {E : ℝ → Pos → Pos} (hE : Measurable fun p : ℝ × Pos => E p.1 p.2) :
    Measurable fun p : ℝ × Phase => E p.1 p.2.1 :=
  hE.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

theorem measurable_slice_of {X : Type*} [MeasurableSpace X] {f : ℝ × Phase → X} (hf : Measurable f)
    (s : ℝ) : Measurable (fun w : Phase => f (s, w)) :=
  Measurable.comp (g := f) (f := fun w : Phase => ((s, w) : ℝ × Phase)) hf
    (measurable_const.prodMk measurable_id)

theorem measurable_SdivV_t (σ t : ℝ) {F : ℝ → Phase → Pos}
    (hF : Measurable fun p : ℝ × Phase => F p.1 p.2) :
    Measurable fun p : ℝ × Phase => SdivV σ (t - p.1) (F p.1) p.2 :=
  Measurable.comp (g := fun x : ℝ × ℝ × Phase => SdivV σ (x.1 - x.2.1) (F x.2.1) x.2.2)
    (f := fun p : ℝ × Phase => (t, p)) (measurable_SdivV_param σ hF)
    (measurable_const.prodMk measurable_id)

/-- Periodicity of the field `s ↦ h_s · E_s`. -/
theorem field_periodic (G : Geometry) {E : ℝ → Pos → Pos}
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x)
    {h : ℝ → Phase → ℝ} (hper : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z)
    (t : ℝ) : ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) • E t (z.1 + y) = h t z • E t z.1 := by
  intro y hy z
  rw [hper t y hy z, hEper t y hy z.1]

/-- The `B`-norm of `h_t · E_t` is bounded by `M` times the `B`-norm of `h_t`. -/
theorem field_normB_le (G : Geometry) {E : ℝ → Pos → Pos} (hE : Measurable fun p : ℝ × Pos => E p.1 p.2)
    {M : ℝ} (hM : 0 ≤ M) (hEM : ∀ t x, ‖E t x‖ ≤ M)
    {h : ℝ → Phase → ℝ} (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) (t : ℝ) :
    normB G (fun w => h t w • E t w.1) ≤ ENNReal.ofReal M * normB G (h t) :=
  normB_smul_le G (measurable_slice_of hh t)
    (measurable_slice_of (f := fun p : ℝ × Phase => E p.1 p.2.1) (measurable_field_fst hE) t)
    hM (fun z => hEM t z.1)

/-- Uniform `B`-bound for `h_t · E_t` on `[0,T]`, from one for `h`. -/
theorem field_bounded (G : Geometry) {E : ℝ → Pos → Pos} (hE : Measurable fun p : ℝ × Pos => E p.1 p.2)
    {M : ℝ} (hM : 0 ≤ M) (hEM : ∀ t x, ‖E t x‖ ≤ M) {T : ℝ}
    {h : ℝ → Phase → ℝ} (hh : Measurable fun p : ℝ × Phase => h p.1 p.2)
    (hK : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h t) ≤ K) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (fun w => h t w • E t w.1) ≤ K := by
  obtain ⟨K, hK⟩ := hK
  refine ⟨Real.toNNReal M * K, fun t ht => ?_⟩
  calc normB G (fun w => h t w • E t w.1) ≤ ENNReal.ofReal M * normB G (h t) :=
        field_normB_le G hE hM hEM hh t
    _ ≤ ENNReal.ofReal M * K := mul_le_mul_of_nonneg_left (hK t ht) zero_le
    _ = ((Real.toNNReal M * K : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul]; rfl

/-- Swapping an a.e. quantifier over `s ∈ (0,t]` with an a.e. quantifier over `z`. -/
theorem ae_swap_Ioc_phase {P : ℝ → Phase → Prop} (G : Geometry) (t : ℝ)
    (hms : MeasurableSet {x : ℝ × Phase | P x.1 x.2})
    (hs : ∀ s ∈ Ioc (0 : ℝ) t, ∀ᵐ z ∂(volume.restrict G.domain), P s z) :
    ∀ᵐ z ∂(volume.restrict G.domain), ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)), P s z := by
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)), ∀ᵐ z ∂(volume.restrict G.domain), P s z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    exact hs s hs'
  exact (Measure.ae_ae_comm (p := P) hms).mp h1

/-! ## The difference identity for two Duhamel maps -/

/-- **Difference identity.** For `t ∈ [0,T]`, for a.e. `z`,
`duhamel h_t - duhamel h'_t = -∫_0^t S_{t-s} ∇_v·((h_s - h'_s) E_s) ds`. -/
theorem duhamel_sub_ae (G : Geometry) (σ : ℝ) (hσ : 0 < σ) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {fIn : Phase → ℝ} {E : ℝ → Pos → Pos}
    (hE : Measurable fun p : ℝ × Pos => E p.1 p.2)
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x)
    {M : ℝ} (hM : 0 ≤ M) (hEM : ∀ t x, ‖E t x‖ ≤ M)
    {h h' : ℝ → Phase → ℝ}
    (hh : Measurable fun p : ℝ × Phase => h p.1 p.2) (hh' : Measurable fun p : ℝ × Phase => h' p.1 p.2)
    (hper : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z)
    (hper' : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h' t (z.1 + y, z.2) = h' t z)
    (hbd : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h t) ≤ K)
    (hbd' : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h' t) ≤ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ᵐ z ∂(volume.restrict G.domain),
      duhamel σ fIn E h t z - duhamel σ fIn E h' t z
        = -∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => (h s w - h' s w) • E s w.1) z := by
  obtain ⟨C, -, hCest⟩ := duhamel_estimate G σ hσ
  have hEj := measurable_field_fst hE
  have hFm : Measurable fun p : ℝ × Phase => h p.1 p.2 • E p.1 p.2.1 := hh.smul hEj
  have hFm' : Measurable fun p : ℝ × Phase => h' p.1 p.2 • E p.1 p.2.1 := hh'.smul hEj
  have hG1m : Measurable fun p : ℝ × Phase => (h p.1 p.2 - h' p.1 p.2) • E p.1 p.2.1 :=
    (hh.sub hh').smul hEj
  have hT1 : T ≤ 1 := hT.2
  have ht0 : 0 ≤ t := ht.1
  -- integrability in `s` for a.e. `z`
  have hI1 := (hCest T hT (fun s w => h s w • E s w.1) hFm
    (fun t y hy z => field_periodic G hEper hper t y hy z)
    (field_bounded G hE hM hEM hh hbd) t ht).1
  have hI2 := (hCest T hT (fun s w => h' s w • E s w.1) hFm'
    (fun t y hy z => field_periodic G hEper hper' t y hy z)
    (field_bounded G hE hM hEM hh' hbd') t ht).1
  -- pointwise identity in `z` for each `s`
  have hpt : ∀ s ∈ Ioc (0 : ℝ) t, ∀ᵐ z ∂(volume.restrict G.domain),
      SdivV σ (t - s) (fun w => (h s w - h' s w) • E s w.1) z
        = SdivV σ (t - s) (fun w => h s w • E s w.1) z
          - SdivV σ (t - s) (fun w => h' s w • E s w.1) z := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with hst | hlt
    · refine ae_of_all _ (fun z => ?_)
      simp [hst, SdivV_zero_time]
    · obtain ⟨K1, hK1⟩ := field_bounded G hE hM hEM hh hbd
      obtain ⟨K2, hK2⟩ := field_bounded G hE hM hEM hh' hbd'
      have hτ : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.1, ht.2, hT1]⟩
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
      have hm1 : Measurable (fun w : Phase => h s w • E s w.1) :=
        measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2 • E p.1 p.2.1) hFm s
      have hm2 : Measurable (fun w : Phase => h' s w • E s w.1) :=
        measurable_slice_of (f := fun p : ℝ × Phase => h' p.1 p.2 • E p.1 p.2.1) hFm' s
      have hf1 : ∫⁻ z in G.domain, ‖(fun w : Phase => h s w • E s w.1) z‖ₑ < ⊤ :=
        lintegral_lt_top_of_normB_vec G hm1
          (lt_of_le_of_lt (hK1 s hsT) ENNReal.coe_lt_top)
      have hf2 : ∫⁻ z in G.domain, ‖(fun w : Phase => h' s w • E s w.1) z‖ₑ < ⊤ :=
        lintegral_lt_top_of_normB_vec G hm2
          (lt_of_le_of_lt (hK2 s hsT) ENNReal.coe_lt_top)
      have hp1 : ∀ y ∈ G.periods, ∀ z : Phase,
          (fun w : Phase => h s w • E s w.1) (z.1 + y, z.2) = (fun w : Phase => h s w • E s w.1) z :=
        fun y hy z => field_periodic G hEper hper s y hy z
      have hp2 : ∀ y ∈ G.periods, ∀ z : Phase,
          (fun w : Phase => h' s w • E s w.1) (z.1 + y, z.2) = (fun w : Phase => h' s w • E s w.1) z :=
        fun y hy z => field_periodic G hEper hper' s y hy z
      have hfun : (fun w => (h s w - h' s w) • E s w.1)
          = fun w => h s w • E s w.1 - h' s w • E s w.1 := funext fun w => sub_smul _ _ _
      filter_upwards [SdivV_sub_ae G σ hσ hτ hm1 hm2 hp1 hp2 hf1 hf2] with z hz
      rw [hfun]
      exact hz
  -- the a.e. swap in `(s,z)`
  have hms : MeasurableSet {x : ℝ × Phase |
      SdivV σ (t - x.1) (fun w => (h x.1 w - h' x.1 w) • E x.1 w.1) x.2
        = SdivV σ (t - x.1) (fun w => h x.1 w • E x.1 w.1) x.2
          - SdivV σ (t - x.1) (fun w => h' x.1 w • E x.1 w.1) x.2} := by
    apply measurableSet_eq_fun
    · exact measurable_SdivV_t σ t (F := fun s w => (h s w - h' s w) • E s w.1) hG1m
    · exact (measurable_SdivV_t σ t (F := fun s w => h s w • E s w.1) hFm).sub
        (measurable_SdivV_t σ t (F := fun s w => h' s w • E s w.1) hFm')
  have hswap := ae_swap_Ioc_phase (P := fun s z =>
      SdivV σ (t - s) (fun w => (h s w - h' s w) • E s w.1) z
        = SdivV σ (t - s) (fun w => h s w • E s w.1) z
          - SdivV σ (t - s) (fun w => h' s w • E s w.1) z) G t hms hpt
  filter_upwards [hI1, hI2, hswap] with z hz1 hz2 hz3
  have hsplit : ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => (h s w - h' s w) • E s w.1) z
      = (∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z)
        - ∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h' s w • E s w.1) z := by
    rw [← intervalIntegral.integral_sub hz1 hz2, intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_of_le ht0]
    exact MeasureTheory.integral_congr_ae (by filter_upwards [hz3] with s hs; exact hs)
  unfold duhamel
  rw [hsplit]
  ring

/-- The `B`-norm depends only on the a.e. class on the domain. -/
theorem normB_congr_ae (G : Geometry) {f g : Phase → ℝ} (hfg : f =ᵐ[volume.restrict G.domain] g) :
    normB G f = normB G g := by
  unfold normB
  congr 1
  · exact eLpNorm_congr_ae hfg
  · refine eLpNorm_congr_ae ?_
    filter_upwards [hfg] with z hz
    simp only [hz]

/-- Scalar bookkeeping for the Volterra kernel bound. -/
theorem kernel_scalar_bound {C M : ℝ} (hC0 : 0 ≤ C) (t : ℝ)
    {X Y : ℝ → ℝ≥0∞} (hXY : ∀ s ∈ Ioc (0 : ℝ) t, X s ≤ ENNReal.ofReal M * Y s) :
    ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * X s
      ≤ ENNReal.ofReal (C * M) * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s := by
  calc ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * X s
      ≤ ENNReal.ofReal C * ∫⁻ s in Set.Ioc 0 t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal M * Y s) :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc
          fun s hs => mul_le_mul_of_nonneg_left (hXY s hs) zero_le) zero_le
    _ = ENNReal.ofReal C * (ENNReal.ofReal M * ∫⁻ s in Set.Ioc 0 t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s) := by
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun s => by ring
    _ = ENNReal.ofReal (C * M) * ∫⁻ s in Set.Ioc 0 t,
          ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * Y s := by
        rw [ENNReal.ofReal_mul hC0, mul_assoc]

/-- **Corollary (D1 for `duhamel − Sfree`).** For a bounded periodic field `E` with `‖E‖ ≤ M`
and a jointly measurable periodic `h` bounded in `B` on `[0,T]`,
`‖duhamel − S_t f_in‖_B ≤ C M ∫_0^t (t-s)^{-1/2} ‖h_s‖_B ds`. -/
theorem duhamel_minus_Sfree_bound (G : Geometry) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 0 ≤ M → ∀ (T : ℝ), T ∈ Ioc (0 : ℝ) 1 →
      ∀ (fIn : Phase → ℝ) (E : ℝ → Pos → Pos),
      Measurable (fun p : ℝ × Pos => E p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) →
      (∀ t x, ‖E t x‖ ≤ M) →
      ∀ h : ℝ → Phase → ℝ, Measurable (fun p : ℝ × Phase => h p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z) →
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h t) ≤ K) →
      ∀ t ∈ Icc (0 : ℝ) T,
        normB G (fun z => duhamel σ fIn E h t z - Sfree σ t fIn z)
          ≤ ENNReal.ofReal (C * M) * ∫⁻ s in Set.Ioc 0 t,
              ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (h s) := by
  obtain ⟨C, hC0, hCest⟩ := duhamel_estimate G σ hσ
  refine ⟨C, hC0, fun M hM T hT fIn E hE hEper hEM h hh hper hbd t ht => ?_⟩
  have heq : (fun z => duhamel σ fIn E h t z - Sfree σ t fIn z)
      = fun z => -∫ s in (0 : ℝ)..t, SdivV σ (t - s) (fun w => h s w • E s w.1) z := by
    funext z
    unfold duhamel
    ring
  rw [heq, normB_neg_eq]
  refine (hCest T hT (fun s w => h s w • E s w.1) (hh.smul (measurable_field_fst hE))
    (fun t y hy z => field_periodic G hEper hper t y hy z)
    (field_bounded G hE hM hEM hh hbd) t ht).2.trans ?_
  exact kernel_scalar_bound hC0 t (fun s hs => field_normB_le G hE hM hEM hh s)

/-- **Corollary (D1 for differences).** For two such families `h, h'`,
`‖duhamel h_t - duhamel h'_t‖_B ≤ C M ∫_0^t (t-s)^{-1/2} ‖h_s - h'_s‖_B ds`. -/
theorem duhamel_sub_bound (G : Geometry) (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 0 ≤ M → ∀ (T : ℝ), T ∈ Ioc (0 : ℝ) 1 →
      ∀ (fIn : Phase → ℝ) (E : ℝ → Pos → Pos),
      Measurable (fun p : ℝ × Pos => E p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) →
      (∀ t x, ‖E t x‖ ≤ M) →
      ∀ h h' : ℝ → Phase → ℝ,
      Measurable (fun p : ℝ × Phase => h p.1 p.2) →
      Measurable (fun p : ℝ × Phase => h' p.1 p.2) →
      (∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h t (z.1 + y, z.2) = h t z) →
      (∀ t, ∀ y ∈ G.periods, ∀ z : Phase, h' t (z.1 + y, z.2) = h' t z) →
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h t) ≤ K) →
      (∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (h' t) ≤ K) →
      ∀ t ∈ Icc (0 : ℝ) T,
        normB G (fun z => duhamel σ fIn E h t z - duhamel σ fIn E h' t z)
          ≤ ENNReal.ofReal (C * M) * ∫⁻ s in Set.Ioc 0 t,
              ENNReal.ofReal ((t - s) ^ (-(1 / 2 : ℝ))) * normB G (fun w => h s w - h' s w) := by
  obtain ⟨C, hC0, hCest⟩ := duhamel_estimate G σ hσ
  refine ⟨C, hC0, fun M hM T hT fIn E hE hEper hEM h h' hh hh' hper hper' hbd hbd' t ht => ?_⟩
  have hmeasD : Measurable fun p : ℝ × Phase => h p.1 p.2 - h' p.1 p.2 := hh.sub hh'
  have hperD : ∀ t, ∀ y ∈ G.periods, ∀ z : Phase,
      (fun w => h t w - h' t w) (z.1 + y, z.2) = (fun w => h t w - h' t w) z := by
    intro t y hy z
    show h t (z.1 + y, z.2) - h' t (z.1 + y, z.2) = h t z - h' t z
    rw [hper t y hy z, hper' t y hy z]
  have hbdD : ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, normB G (fun w => h t w - h' t w) ≤ K := by
    obtain ⟨K1, hK1⟩ := hbd
    obtain ⟨K2, hK2⟩ := hbd'
    refine ⟨K1 + K2, fun t ht => (normB_sub_le G (h t) (h' t)).trans ?_⟩
    rw [ENNReal.coe_add]
    exact add_le_add (hK1 t ht) (hK2 t ht)
  have hI := (hCest T hT (fun s w => (h s w - h' s w) • E s w.1) (hmeasD.smul (measurable_field_fst hE))
    (fun t y hy z => field_periodic G hEper (h := fun t w => h t w - h' t w) hperD t y hy z)
    (field_bounded G hE hM hEM (h := fun s w => h s w - h' s w) hmeasD hbdD) t ht).2
  have hae := duhamel_sub_ae G σ hσ hT (fIn := fIn) hE hEper hM hEM hh hh' hper hper' hbd hbd' ht
  have heq := normB_congr_ae G hae
  rw [heq, normB_neg_eq]
  refine hI.trans ?_
  exact kernel_scalar_bound hC0 t
    (fun s hs => field_normB_le G hE hM hEM (h := fun s w => h s w - h' s w) hmeasD s)

end VPFPChaos
