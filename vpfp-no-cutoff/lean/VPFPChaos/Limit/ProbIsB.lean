module

public import VPFPChaos.Limit.LinSol
public import VPFPChaos.Limit.Linear
public import VPFPChaos.Limit.Gronwall
public import VPFPChaos.Limit.ProbIsBDual
public import VPFPChaos.Limit.DualDuhamelBorel

/-!
# A probability solution of the linear equation is a B-solution (blueprint `Limit.lean`, M2)

Given a linear solution `f` with a probability initial datum, we construct the B-solution `h` of
the Duhamel equation with the periodised initial datum, and show `f t = h_t dz` on the domain with
`h_t ≥ 0`.

The proof has three parts. (1) The dual Duhamel identities for `f` (`dual_duhamel`) and for `h`
(`dual_h_borel`) give `Q_t G = ∫_0^t Q_s (phiT · s)` for the defect `Q_t G = ∫ G df_t - ∫_Ω h_t G`,
with the time kernel `phiT` bounded by `c (t-s)^{-1/2}` on the test functions. (2) A weighted
supremum over admissible tests and the Gronwall estimate with weight `e^{-λ s}` give `Q ≡ 0` on
`[0,T]`. (3) Indicators of periodic Borel sets identify `f_t` with `h_t dz` on the domain, and
positivity of `h_t` follows from the non-negativity of `f_t`.

Main declaration: `prob_solution_is_B`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ### Basic facts on the periodised solution and the gradient formula -/

theorem perExt_measurable (G : Geometry) {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (perExt G f) :=
  hf.comp (((measurable_wrap_geom G).comp measurable_fst).prodMk measurable_snd)

theorem perExt_periodic (G : Geometry) (f : Phase → ℝ) :
    ∀ y ∈ G.periods, ∀ z : Phase, perExt G f (z.1 + y, z.2) = perExt G f z := by
  intro y hy z
  unfold perExt
  rw [wrap_add_period G hy z.1]

theorem perExt_eq_of_mem_domain (G : Geometry) (f : Phase → ℝ) {z : Phase} (hz : z ∈ G.domain) :
    perExt G f z = f z := by
  have hc : G.wrap z.1 = z.1 := wrap_eq_of_mem_cell_geom G hz.1
  unfold perExt
  rw [hc]

theorem Pfree_periodic_meas (σ τ : ℝ) {G : Geometry} {g : Phase → ℝ}
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    ∀ y ∈ G.periods, ∀ z : Phase, Pfree σ τ g (z.1 + y, z.2) = Pfree σ τ g z := by
  intro y hy z
  unfold Pfree
  split_ifs with hτ
  · refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have hq := hper y hy (z.1 + τ • z.2 + q.1, z.2 + q.2)
    simp only at hq
    show gam σ τ q * g (z.1 + y + τ • z.2 + q.1, z.2 + q.2)
      = gam σ τ q * g (z.1 + τ • z.2 + q.1, z.2 + q.2)
    rw [show z.1 + y + τ • z.2 + q.1 = z.1 + τ • z.2 + q.1 + y by abel, hq]
  · exact hper y hy z

/-- The explicit gradient formula of `Pfree` in the velocity variable (`Pfree_hasGradientAt`). -/
noncomputable def Gr (σ τ : ℝ) (g : Phase → ℝ) (z : Phase) : Pos :=
  -∫ q : Pos × Pos, g (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD σ τ q

theorem gradient_eq_Gr {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {g : Phase → ℝ} (hg : Measurable g)
    {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0) (z : Phase) :
    gradient (fun v => Pfree σ τ g (z.1, v)) z.2 = Gr σ τ g z :=
  (Pfree_hasGradientAt σ τ hσ hτ hg hC0 z.1 z.2).gradient

/-- Joint measurability of a parametric integral (generic form, avoids heavy unfolding). -/
theorem measurable_integral_prod_gen {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure β) [SFinite μ]
    {F : α × β → E} (hF : Measurable F) : Measurable (fun a => ∫ b, F (a, b) ∂μ) :=
  (MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := μ) hF.stronglyMeasurable).measurable

/-- Measurability of a real-scalar multiple (generic form). -/
theorem measurable_smul_gen {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : α → ℝ} {v : α → E} (hf : Measurable f) (hv : Measurable v) :
    Measurable (fun a => f a • v a) :=
  hf.smul hv

theorem measurable_Gr (σ : ℝ) {g : Phase → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × Phase => Gr σ p.1 g p.2) := by
  have m1 : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) => w.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have m2 : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) => w.1.1) :=
    measurable_fst.comp measurable_fst
  have m3 : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) => w.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have m4 : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) => w.2.1) :=
    measurable_fst.comp measurable_snd
  have m5 : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) => w.2.2) :=
    measurable_snd.comp measurable_snd
  have hA : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) =>
      (w.1.2.1 + w.1.1 • w.1.2.2 + w.2.1, w.1.2.2 + w.2.2)) :=
    ((m1.add (m2.smul m3)).add m4).prodMk (m3.add m5)
  have hm : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) => (w.1.1, w.2)) :=
    m2.prodMk measurable_snd
  have hc : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) => gamD σ w.1.1 w.2) := by
    have hc0 := (measurable_gamD_joint σ).comp hm
    exact hc0
  have hF : Measurable (fun w : (ℝ × Phase) × (Pos × Pos) =>
      g (w.1.2.1 + w.1.1 • w.1.2.2 + w.2.1, w.1.2.2 + w.2.2) • gamD σ w.1.1 w.2) :=
    measurable_smul_gen (hg.comp hA) hc
  have key := (measurable_integral_prod_gen (α := ℝ × Phase) (β := Pos × Pos) volume hF).neg
  unfold Gr
  exact key

/-- The time integrand of the dual formula, `⟨E_s(x), ∇_v P_{t-s} g⟩`. -/
noncomputable def phiT (σ : ℝ) (E : ℝ → Pos → Pos) (g : Phase → ℝ) (t s : ℝ) (z : Phase) : ℝ :=
  inner ℝ (E s z.1) (gradient (fun v => Pfree σ (t - s) g (z.1, v)) z.2)

theorem phiT_periodic {σ : ℝ} {G : Geometry} {E : ℝ → Pos → Pos}
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x) {g : Phase → ℝ}
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) (t s : ℝ) :
    ∀ y ∈ G.periods, ∀ z : Phase, phiT σ E g t s (z.1 + y, z.2) = phiT σ E g t s z := by
  intro y hy z
  have hfun : (fun v => Pfree σ (t - s) g (z.1 + y, v)) = fun v => Pfree σ (t - s) g (z.1, v) :=
    funext fun v => Pfree_periodic_meas σ (t - s) hper y hy (z.1, v)
  show inner ℝ (E s (z.1 + y)) (gradient (fun v => Pfree σ (t - s) g (z.1 + y, v)) z.2)
      = inner ℝ (E s z.1) (gradient (fun v => Pfree σ (t - s) g (z.1, v)) z.2)
  rw [hEper s y hy z.1, hfun]

/-- Pointwise bound of the time integrand by the gradient bound of `Pfree`. -/
theorem abs_phiT_le {σ : ℝ} {C : ℝ}
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    {E : ℝ → Pos → Pos} {M t s : ℝ} (hM : ∀ x : Pos, ‖E s x‖ ≤ M)
    (hτ : t - s ∈ Ioc (0 : ℝ) 1) {g : Phase → ℝ} (hg : Measurable g) (hgb : ∀ z, |g z| ≤ 1)
    (z : Phase) :
    |phiT σ E g t s z| ≤ M * (C * (t - s) ^ (-(1 / 2 : ℝ)) * 1) := by
  obtain ⟨g', hg', hn⟩ := hC (t - s) hτ g 1 hg hgb z
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  unfold phiT
  rw [hg'.gradient]
  calc |inner ℝ (E s z.1) g'| ≤ ‖E s z.1‖ * ‖g'‖ := abs_real_inner_le_norm _ _
    _ ≤ M * (C * (t - s) ^ (-(1 / 2 : ℝ)) * 1) := mul_le_mul (hM z.1) hn (norm_nonneg _) hM0

/-! ### The defect functional and the admissible-test supremum -/

/-- Admissible test functions: Borel, bounded by one, periodic. -/
def AdmTest (G : Geometry) (F : Phase → ℝ) : Prop :=
  Measurable F ∧ (∀ z : Phase, |F z| ≤ 1) ∧ ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z

/-- The defect `∫ F df - ∫_Ω h F` of a measure `f` against the density `h`. -/
noncomputable def defect (f : Measure Phase) (h : Phase → ℝ) (G : Geometry) (F : Phase → ℝ) : ℝ :=
  ∫ z, F z ∂f - ∫ z in G.domain, h z * F z

theorem defect_smul (f : Measure Phase) (h : Phase → ℝ) (G : Geometry) (c : ℝ) (F : Phase → ℝ) :
    defect f h G (fun z => c * F z) = c * defect f h G F := by
  unfold defect
  rw [integral_const_mul]
  have : (fun z => h z * (c * F z)) = fun z => c * (h z * F z) := funext fun z => by ring
  rw [this, integral_const_mul]
  ring

theorem abs_defect_le (G : Geometry) {f : Measure Phase} (hprob : IsProbabilityMeasure f)
    {h F : Phase → ℝ} {B : ℝ} (hh : Measurable h) (hhB : normB G h ≤ ENNReal.ofReal B)
    (hF : AdmTest G F) : |defect f h G F| ≤ 1 + max B 0 := by
  obtain ⟨hFm, hF1, -⟩ := hF
  haveI := hprob
  have h1 : |∫ z, F z ∂f| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := f) (f := F) (C := 1)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hF1 z)
    simpa [Real.norm_eq_abs] using this
  have hhi : Integrable h (volume.restrict G.domain) :=
    integrable_of_normB_lt G hh (lt_of_le_of_lt hhB ENNReal.ofReal_lt_top)
  have h2 : |∫ z in G.domain, h z * F z| ≤ max B 0 := by
    have hn := integral_norm_le_of_normB G hh hhB
    have h3 : ‖∫ z in G.domain, h z * F z‖ ≤ ∫ z in G.domain, ‖h z‖ :=
      norm_integral_le_of_norm_le hhi.norm (ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hF1 z))
    rw [Real.norm_eq_abs] at h3
    exact h3.trans hn
  unfold defect
  calc |∫ z, F z ∂f - ∫ z in G.domain, h z * F z|
      ≤ |∫ z, F z ∂f| + |∫ z in G.domain, h z * F z| := abs_sub _ _
    _ ≤ 1 + max B 0 := add_le_add h1 h2

/-- The supremum of `|defect|` over admissible tests (a real number). -/
noncomputable def supDefect (f : Measure Phase) (h : Phase → ℝ) (G : Geometry) : ℝ :=
  sSup {x : ℝ | ∃ F : Phase → ℝ, AdmTest G F ∧ x = |defect f h G F|}

theorem admTest_zero (G : Geometry) : AdmTest G (fun _ => 0) :=
  ⟨measurable_const, fun _ => by simp, fun _ _ _ => rfl⟩

theorem supDefect_bdd (G : Geometry) {f : Measure Phase} (hprob : IsProbabilityMeasure f)
    {h : Phase → ℝ} {B : ℝ} (hh : Measurable h) (hhB : normB G h ≤ ENNReal.ofReal B) :
    BddAbove {x : ℝ | ∃ F : Phase → ℝ, AdmTest G F ∧ x = |defect f h G F|} := by
  refine ⟨1 + max B 0, ?_⟩
  rintro x ⟨F, hF, rfl⟩
  exact abs_defect_le G hprob hh hhB hF

theorem le_supDefect (G : Geometry) {f : Measure Phase} (hprob : IsProbabilityMeasure f)
    {h : Phase → ℝ} {B : ℝ} (hh : Measurable h) (hhB : normB G h ≤ ENNReal.ofReal B)
    {F : Phase → ℝ} (hF : AdmTest G F) : |defect f h G F| ≤ supDefect f h G :=
  le_csSup (supDefect_bdd G hprob hh hhB) ⟨F, hF, rfl⟩

theorem supDefect_nonneg (G : Geometry) {f : Measure Phase} (hprob : IsProbabilityMeasure f)
    {h : Phase → ℝ} {B : ℝ} (hh : Measurable h) (hhB : normB G h ≤ ENNReal.ofReal B) :
    0 ≤ supDefect f h G :=
  le_trans (abs_nonneg _) (le_supDefect G hprob hh hhB (admTest_zero G))

theorem supDefect_le (G : Geometry) {f : Measure Phase} (hprob : IsProbabilityMeasure f)
    {h : Phase → ℝ} {B : ℝ} (hh : Measurable h) (hhB : normB G h ≤ ENNReal.ofReal B)
    {b : ℝ} (hb : ∀ F : Phase → ℝ, AdmTest G F → |defect f h G F| ≤ b) :
    supDefect f h G ≤ b :=
  csSup_le ⟨_, fun _ => (0 : ℝ), admTest_zero G, rfl⟩ fun x ⟨F, hF, hx⟩ => hx ▸ hb F hF

/-! ### Real analysis: the weighted singular kernel -/

/-- The weight `r ↦ r^{-1/2} e^{-λ r}` restated, with the exponential moved out. -/
theorem kernel_exp_bound {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in (0 : ℝ)..s, (s - r) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * r)
      ≤ Real.exp (lam * s) * ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) := by
  have hpt : ∀ r ∈ Ioc (0 : ℝ) s, (s - r) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * r)
      = Real.exp (lam * s) * gronWeight lam (s - r) := by
    intro r _
    unfold gronWeight
    have he : Real.exp (lam * r) = Real.exp (lam * s) * Real.exp (-(lam * (s - r))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  rw [intervalIntegral.integral_of_le hs]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul]
  have hint : ∫ r in Ioc (0 : ℝ) s, gronWeight lam (s - r)
      ≤ (1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    have hmeas : Measurable fun r : ℝ => gronWeight lam (s - r) := by
      unfold gronWeight
      fun_prop
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) s)] fun r => gronWeight lam (s - r) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
        unfold gronWeight
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 hr.2) _) (Real.exp_pos _).le
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact lintegral_gronWeight_le hlam s
  exact mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le

/-! ### Time integrand: measurability and integrability -/

theorem abs_clamp_le {n x : ℝ} (hn : 0 ≤ n) : |max (-n) (min n x)| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_le]
    constructor
    · exact le_max_of_le_right (le_min (by linarith) (by linarith))
    · exact max_le (by linarith) (min_le_right _ _)
  · rw [abs_of_nonpos hx, abs_le]
    constructor
    · rw [neg_neg]
      exact le_max_of_le_right (le_min (by linarith) le_rfl)
    · exact max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))

/-- Truncation of a real number to `[-n, n]`. -/
noncomputable def clampH (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

theorem measurable_clampH (n : ℕ) {α : Type*} [MeasurableSpace α] {H : α → ℝ}
    (hH : Measurable H) : Measurable (fun a => clampH n (H a)) :=
  measurable_const.max (measurable_const.min hH)

theorem abs_clampH_le_abs (n : ℕ) (x : ℝ) : |clampH n x| ≤ |x| :=
  abs_clamp_le (Nat.cast_nonneg n)

theorem abs_clampH_le_nat (n : ℕ) (x : ℝ) : |clampH n x| ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold clampH
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem tendsto_clampH (x : ℝ) : Tendsto (fun n : ℕ => clampH n x) atTop (𝓝 x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnx : |x| ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  show x = clampH n x
  unfold clampH
  rw [min_eq_right ((le_abs_self x).trans hnx), max_eq_right ((neg_le_neg hnx).trans (neg_abs_le x))]

theorem phiT_eq_H {σ : ℝ} (hσ : 0 < σ) {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ}
    (hC0 : ∀ z, |g z| ≤ C0) {s t : ℝ} (hτ : 0 < t - s) (E : ℝ → Pos → Pos) (z : Phase) :
    phiT σ E g t s z = inner ℝ (E s z.1) (Gr σ (t - s) g z) := by
  unfold phiT
  rw [gradient_eq_Gr hσ hτ hg hC0 z]

/-- Measurability of an inner product (generic form). -/
theorem measurable_inner_gen {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a b : α → E} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => inner ℝ (a x) (b x)) :=
  ha.inner hb

theorem measurable_Hfun (σ : ℝ) {g : Phase → ℝ} (hg : Measurable g) {E : ℝ → Pos → Pos}
    (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2)) (t : ℝ) :
    Measurable (fun p : ℝ × Phase => inner ℝ (E p.1 p.2.1) (Gr σ (t - p.1) g p.2)) := by
  have h1 : Measurable (fun p : ℝ × Phase => E p.1 p.2.1) :=
    hE.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm : Measurable (fun p : ℝ × Phase => (t - p.1, p.2)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hGr : Measurable (fun q : ℝ × Phase => Gr σ q.1 g q.2) := measurable_Gr σ hg
  have h2 := hGr.comp hm
  exact measurable_inner_gen h1 h2

theorem abs_phiT_le_gen {σ : ℝ} {C : ℝ}
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    {E : ℝ → Pos → Pos} {M s t : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : Pos, ‖E s x‖ ≤ M)
    (hτ : t - s ∈ Ioc (0 : ℝ) 1) {g : Phase → ℝ} (hg : Measurable g) {C0 : ℝ}
    (hgb : ∀ z, |g z| ≤ C0) (z : Phase) :
    |phiT σ E g t s z| ≤ M * (C * (t - s) ^ (-(1 / 2 : ℝ)) * C0) := by
  obtain ⟨g', hg', hn⟩ := hC (t - s) hτ g C0 hg hgb z
  unfold phiT
  rw [hg'.gradient]
  calc |inner ℝ (E s z.1) g'| ≤ ‖E s z.1‖ * ‖g'‖ := abs_real_inner_le_norm _ _
    _ ≤ M * (C * (t - s) ^ (-(1 / 2 : ℝ)) * C0) := mul_le_mul (hM z.1) hn (norm_nonneg _) hM0

/-- Measurability in `s` of `∫ H(s,z) df_s` for a jointly measurable `H` bounded on `(0,t) × Phase`. -/
theorem aesm_time_integral (I : Interaction) {T : ℝ} (hT0 : 0 ≤ T) {fIn : Phase → ℝ}
    {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos} (hf : IsLinSol I T.toNNReal fIn f E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {H : ℝ × Phase → ℝ} (hH : Measurable H) {B : ℝ → ℝ}
    (hHB : ∀ s ∈ Ioo (0 : ℝ) t, ∀ z : Phase, |H (s, z)| ≤ B s) :
    AEStronglyMeasurable (fun s => ∫ z, H (s, z) ∂(f s)) (volume.restrict (Ioo (0 : ℝ) t)) := by
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)
  have hF : ∀ n : ℕ, AEStronglyMeasurable (fun s => ∫ z, clampH n (H (s, z)) ∂(f s))
      (volume.restrict (Ioo (0 : ℝ) t)) := by
    intro n
    have hn := narrow_kernel I hf (H := fun p => clampH n (H p))
      (measurable_clampH n hH) (C0 := (n : ℝ)) (fun p => abs_clampH_le_nat n (H p))
    rw [Real.coe_toNNReal T hT0] at hn
    exact hn.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => hF n) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
  haveI : IsProbabilityMeasure (f s) := hf.prob s (by
    rw [Real.coe_toNNReal T hT0]; exact ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  refine tendsto_integral_of_dominated_convergence (fun _ => B s) (fun n => ?_) (integrable_const _)
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => tendsto_clampH _)
  · exact ((measurable_clampH n hH).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact (abs_clampH_le_abs n _).trans (hHB s hs z)

/-- The power kernel is integrable on `(0,t)` after the change `s ↦ t - s`. -/
theorem intervalIntegrable_sub_rpow (t : ℝ) (ht0 : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  have h2 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
    (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t
  rw [sub_self, sub_zero] at h2
  exact ⟨h2.2, h2.1⟩

/-! ### Domain, initial measure, and the time identity for the defect -/

theorem measurableSet_cell_geom (G : Geometry) : MeasurableSet G.cell := by
  cases G with
  | whole => exact MeasurableSet.univ
  | torus =>
    show MeasurableSet {z : Pos | ∀ i, 0 ≤ z i ∧ z i < 1}
    have e : {z : Pos | ∀ i, 0 ≤ z i ∧ z i < 1} = ⋂ i, (fun z : Pos => z i) ⁻¹' Set.Ico 0 1 := by
      ext z; simp
    rw [e]
    exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun z : Pos => z i) measurableSet_Ico

theorem measurableSet_domain_geom (G : Geometry) : MeasurableSet G.domain :=
  (measurableSet_cell_geom G).prod MeasurableSet.univ

theorem icc_toNNReal {T : ℝ} (hT0 : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    s ∈ Icc (0 : ℝ) (T.toNNReal : ℝ) := by
  rw [Real.coe_toNNReal T hT0]; exact hs

/-- The initial measure integrates a periodic-free test against `fIn` on the domain. -/
theorem integral_initialMeasure_eq_dom (G : Geometry) {fIn : Phase → ℝ} (hnn : ∀ z, 0 ≤ fIn z)
    (hfm : Measurable fIn) (hcar : initialMeasure fIn G.domainᶜ = 0) (φ : Phase → ℝ) :
    ∫ z, φ z ∂(initialMeasure fIn) = ∫ z in G.domain, fIn z * φ z := by
  have hdc : MeasurableSet G.domainᶜ := (measurableSet_domain_geom G).compl
  have hzero : ∀ᵐ z ∂(volume : Measure Phase), z ∈ G.domainᶜ → fIn z = 0 := by
    have h1 := hcar
    unfold initialMeasure at h1
    rw [withDensity_apply _ hdc] at h1
    have h2 := (setLIntegral_eq_zero_iff hdc (ENNReal.measurable_ofReal.comp hfm)).1 h1
    filter_upwards [h2] with z hz hzc
    have h4 : fIn z ≤ 0 := ENNReal.ofReal_eq_zero.1 (hz hzc)
    exact le_antisymm h4 (hnn z)
  have hint : ∫ z, fIn z * φ z ∂(volume : Measure Phase) = ∫ z in G.domain, fIn z * φ z := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [hzero] with z hz hzc
    rw [hz hzc, zero_mul]
  rw [← hint]
  unfold initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hnn z)]
  · exact ENNReal.measurable_ofReal.comp hfm |>.aemeasurable
  · exact ae_of_all _ fun z => ENNReal.ofReal_lt_top

/-- Integrability in time of the dual time integrand (uses the bound `|phiT| ≤ c (t-s)^{-1/2}`). -/
theorem time_integrable (I : Interaction) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    {fIn : Phase → ℝ} {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos}
    (hf : IsLinSol I T.toNNReal fIn f E) {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E s x‖ ≤ M) {C : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree I.σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    {G : Phase → ℝ} (hG : Measurable G) {C0 : ℝ} (hC0 : ∀ z, |G z| ≤ C0) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) T) :
    IntervalIntegrable (fun s => ∫ z, phiT I.σ E G t s z ∂(f s)) volume 0 t := by
  have ht0 : 0 ≤ t := ht.1.le
  have htT : t ≤ T := ht.2
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT0⟩ 0)
  have hpow := intervalIntegrable_sub_rpow t ht0
  have hbd : IntegrableOn (fun s : ℝ => (M * C * C0) * (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0).1 hpow).const_mul _
  have hphiB : ∀ s ∈ Ioo (0 : ℝ) t, ∀ z : Phase,
      |phiT I.σ E G t s z| ≤ (M * C * C0) * (t - s) ^ (-(1 / 2 : ℝ)) := by
    intro s hs z
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, by linarith [hs.2]⟩
    have hτ : t - s ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact (abs_phiT_le_gen hC hM0 (hM s hsT) hτ hG hC0 z).trans (le_of_eq (by ring))
  have hHm := measurable_Hfun I.σ hG hf.borel t
  have hHB : ∀ s ∈ Ioo (0 : ℝ) t, ∀ z : Phase,
      |(fun p : ℝ × Phase => inner ℝ (E p.1 p.2.1) (Gr I.σ (t - p.1) G p.2)) (s, z)|
        ≤ (M * C * C0) * (t - s) ^ (-(1 / 2 : ℝ)) := by
    intro s hs z
    have hτ : (0 : ℝ) < t - s := by linarith [hs.2]
    show |inner ℝ (E s z.1) (Gr I.σ (t - s) G z)| ≤ _
    rw [← phiT_eq_H I.σ_pos hG hC0 hτ E z]
    exact hphiB s hs z
  have haesm := aesm_time_integral I hT0 hf ⟨ht0, htT⟩ hHm hHB
  have heq : ∀ s ∈ Ioo (0 : ℝ) t, (∫ z, (fun p : ℝ × Phase => inner ℝ (E p.1 p.2.1)
      (Gr I.σ (t - p.1) G p.2)) (s, z) ∂(f s)) = ∫ z, phiT I.σ E G t s z ∂(f s) := by
    intro s hs
    exact integral_congr_ae (ae_of_all _ fun z => (phiT_eq_H I.σ_pos hG hC0
      (by linarith [hs.2] : (0 : ℝ) < t - s) E z).symm)
  have hmeas : AEStronglyMeasurable (fun s => ∫ z, phiT I.σ E G t s z ∂(f s))
      (volume.restrict (Ioo (0 : ℝ) t)) :=
    haesm.congr (ae_restrict_of_forall_mem measurableSet_Ioo heq)
  have hint : IntegrableOn (fun s => ∫ z, phiT I.σ E G t s z ∂(f s)) (Ioo (0 : ℝ) t) := by
    refine Integrable.mono' hbd hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    haveI : IsProbabilityMeasure (f s) := hf.prob s (icc_toNNReal hT0 ⟨hs.1.le, by linarith [hs.2]⟩)
    have hb : ∀ z : Phase, ‖phiT I.σ E G t s z‖ ≤ (M * C * C0) * (t - s) ^ (-(1 / 2 : ℝ)) :=
      fun z => by rw [Real.norm_eq_abs]; exact hphiB s hs z
    have := norm_integral_le_of_norm_le_const (μ := f s) (f := fun z => phiT I.σ E G t s z)
      (ae_of_all _ hb)
    simpa using this
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0).2 hint
/-! ### The defect identity -/

/-- Duality for the defect: `Q_t G = ∫_0^t Q_s (phiT · s)` (initial terms cancel). -/
theorem defect_time_identity (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {fIn : Phase → ℝ} {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos}
    (hf : IsLinSol I T.toNNReal fIn f E) (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z)
    (hfin : normB I.geom (perExt I.geom fIn) < ⊤) {h : ℝ → Phase → ℝ} {Bd : ℝ}
    (hh : BSolution I.geom T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ (perExt I.geom fIn) E h t z)
    {G : Phase → ℝ} (hG : Measurable G) {C0 : ℝ} (hC0 : ∀ z, |G z| ≤ C0)
    (hGper : ∀ y ∈ I.geom.periods, ∀ z : Phase, G (z.1 + y, z.2) = G z) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) T) :
    defect (f t) (h t) I.geom G
      = ∫ s in (0 : ℝ)..t, defect (f s) (h s) I.geom (phiT I.σ E G t s) := by
  have hT0 : 0 < T := hT.1
  have hT1 : T ≤ 1 := hT.2
  have hT0' : 0 ≤ T := hT0.le
  have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  obtain ⟨M, hM0'⟩ := hf.bdd
  have hM : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E s x‖ ≤ M :=
    fun s hs x => hM0' s (icc_toNNReal hT0' hs) x
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT0'⟩ 0)
  obtain ⟨C, hCnn, hC⟩ := Pfree_gradv_bound I.σ I.σ_pos
  obtain ⟨Cs, hCsnn, hCs⟩ := normB_SdivV_le' I.geom I.σ I.σ_pos
  have hdh := dual_h_borel I.geom I.σ_pos hT hf.borel hf.periodic hM
    (perExt_measurable I.geom hfm) (perExt_periodic I.geom fIn) hfin hh hdu hG hC0 hGper
    hCnn hC hCsnn hCs ht
  have hdf := dual_duhamel I hT hf hG hC0 hGper t ht
  have hcar0 : initialMeasure fIn I.geom.domainᶜ = 0 := by
    rw [← hf.initial]
    exact hf.carried 0 (icc_toNNReal hT0' ⟨le_rfl, hT0'⟩)
  have hinit := integral_initialMeasure_eq_dom I.geom hnn hfm hcar0 (Pfree I.σ t G)
  have hfeq : ∫ z in I.geom.domain, fIn z * Pfree I.σ t G z
      = ∫ z in I.geom.domain, perExt I.geom fIn z * Pfree I.σ t G z :=
    setIntegral_congr_fun (measurableSet_domain_geom I.geom)
      (fun z hz => by rw [perExt_eq_of_mem_domain I.geom fIn hz])
  have hFm : Measurable fun p : ℝ × Phase => (fun s w => h s w • E s w.1) p.1 p.2 :=
    hh.meas.smul (measurable_field_fst hf.borel)
  have hFper : ∀ s, ∀ y ∈ I.geom.periods, ∀ z : Phase,
      (fun w => h s w • E s w.1) (z.1 + y, z.2) = (fun w => h s w • E s w.1) z := by
    intro s y hy z
    show h s (z.1 + y, z.2) • E s (z.1 + y) = h s z • E s z.1
    rw [hh.periodic s y hy z, hf.periodic s y hy z.1]
  have hFB : ∀ s ∈ Icc (0 : ℝ) T, normB I.geom (fun w => h s w • E s w.1)
      ≤ ENNReal.ofReal (M * Bd) := by
    intro s hs
    have hhs : Measurable (h s) := measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas s
    have hcM : ∀ w : Phase, ‖E s w.1‖ ≤ M := fun w => hM s hs w.1
    have hb := hh.bound s hs
    refine (normB_smul_le I.geom hhs (measurable_E_slice hf.borel s) hM0 hcM).trans ?_
    rw [ENNReal.ofReal_mul hM0]
    gcongr
  have hPsi := Psi_interval_integrable I.geom I.σ_pos hCnn hC hG hC0 hGper hFm hFper hT1 hFB htI
  have hTI := time_integrable I hT0' hT1 hf hM hCnn hC hG hC0 ht
  have hpsi_eq : ∀ s : ℝ, Psi I.geom I.σ G (fun w => h s w • E s w.1) (t - s)
      = ∫ z in I.geom.domain, h s z * phiT I.σ E G t s z := by
    intro s
    simp only [Psi, phiT, real_inner_smul_left]
  have hPsiInt : ∫ s in (0 : ℝ)..t, Psi I.geom I.σ G (fun w => h s w • E s w.1) (t - s)
      = ∫ s in (0 : ℝ)..t, ∫ z in I.geom.domain, h s z * phiT I.σ E G t s z :=
    intervalIntegral.integral_congr (fun s _ => hpsi_eq s)
  have hPsi' : IntervalIntegrable (fun s => ∫ z in I.geom.domain, h s z * phiT I.σ E G t s z)
      volume 0 t := by
    have hfun : (fun s => Psi I.geom I.σ G (fun w => h s w • E s w.1) (t - s))
        = fun s => ∫ z in I.geom.domain, h s z * phiT I.σ E G t s z := funext hpsi_eq
    rw [← hfun]
    exact hPsi
  have hsplit : ∫ s in (0 : ℝ)..t, defect (f s) (h s) I.geom (phiT I.σ E G t s)
      = (∫ s in (0 : ℝ)..t, ∫ z, phiT I.σ E G t s z ∂(f s))
        - ∫ s in (0 : ℝ)..t, ∫ z in I.geom.domain, h s z * phiT I.σ E G t s z := by
    rw [← intervalIntegral.integral_sub hTI hPsi']
    exact intervalIntegral.integral_congr (fun s _ => rfl)
  have key : ∫ z, G z ∂(f t) = (∫ z, Pfree I.σ t G z ∂(initialMeasure fIn))
      + ∫ s in (0 : ℝ)..t, ∫ z, phiT I.σ E G t s z ∂(f s) := hdf
  rw [hsplit]
  unfold defect
  rw [key, hdh, hinit, hfeq, hPsiInt]
  ring
/-! ### Gronwall argument for the supremum of the defect -/

theorem kernel_const_le {c lam : ℝ} (hc : 0 < c) (hlam : lam = 4 * c ^ 2 * Real.pi + 1) :
    c * ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) ≤ 1 / 2 := by
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  rw [← Real.sqrt_eq_rpow]
  have hx2 : Real.sqrt (1 / lam) ^ 2 = 1 / lam := Real.sq_sqrt (by positivity)
  have hy2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hx0 : 0 ≤ Real.sqrt (1 / lam) := Real.sqrt_nonneg _
  have hy0 : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have hkey : (c * (Real.sqrt (1 / lam) * Real.sqrt Real.pi)) ^ 2 ≤ 1 / 4 := by
    have e : (c * (Real.sqrt (1 / lam) * Real.sqrt Real.pi)) ^ 2 = c ^ 2 * Real.pi / lam := by
      rw [mul_pow, mul_pow, hx2, hy2]; ring
    rw [e, div_le_iff₀ hlam0, hlam]
    nlinarith [Real.pi_pos, sq_nonneg c]
  have hnn : 0 ≤ c * (Real.sqrt (1 / lam) * Real.sqrt Real.pi) :=
    mul_nonneg hc.le (mul_nonneg hx0 hy0)
  nlinarith [hkey, hnn]

/-- Pointwise bound of the defect of the scaled time kernel `phiT`. -/
theorem defect_phiT_le {σ : ℝ} (hσ : 0 < σ) {C M : ℝ} (hM0 : 0 ≤ M) (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0)
    (G : Geometry) {E : ℝ → Pos → Pos} (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hEper : ∀ t, ∀ y ∈ G.periods, ∀ x : Pos, E t (x + y) = E t x)
    {f : Measure Phase} (hprob : IsProbabilityMeasure f) {h : Phase → ℝ} (hhm : Measurable h)
    {B : ℝ} (hhB : normB G h ≤ ENNReal.ofReal B) {s t : ℝ}
    (hEs : ∀ x : Pos, ‖E s x‖ ≤ M) (hτ : t - s ∈ Ioc (0 : ℝ) 1)
    {Gt : Phase → ℝ} (hGm : Measurable Gt) (hGb : ∀ z, |Gt z| ≤ 1)
    (hGp : ∀ y ∈ G.periods, ∀ z : Phase, Gt (z.1 + y, z.2) = Gt z) :
    |defect f h G (phiT σ E Gt t s)|
      ≤ (M * C + 1) * (t - s) ^ (-(1 / 2 : ℝ)) * supDefect f h G := by
  have hτ0 : 0 < t - s := hτ.1
  have hpow : 0 < (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ0 _
  have hcpos : 0 < M * C + 1 := by nlinarith [mul_nonneg hM0 hCnn]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (M * C + 1) * (t - s) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; exact mul_pos hcpos hpow
  have hphi : Measurable (fun z : Phase => phiT σ E Gt t s z) := by
    have hfun : (fun z : Phase => phiT σ E Gt t s z)
        = fun z : Phase => inner ℝ (E s z.1) (Gr σ (t - s) Gt z) :=
      funext fun z => phiT_eq_H hσ hGm hGb hτ0 E z
    rw [hfun]
    have hcomp : Measurable (fun z : Phase => (t - s, z)) := measurable_const.prodMk measurable_id
    have hGr := (measurable_Gr σ hGm).comp hcomp
    exact measurable_inner_gen (measurable_E_slice hE s) hGr
  have hbd : ∀ z : Phase, |phiT σ E Gt t s z| ≤ K := by
    intro z
    refine (abs_phiT_le_gen hC hM0 hEs hτ hGm hGb z).trans ?_
    rw [hKdef]
    nlinarith [mul_nonneg hM0 hCnn, hpow]
  have hadm : AdmTest G (fun z => K⁻¹ * phiT σ E Gt t s z) := by
    refine ⟨measurable_const.mul hphi, fun z => ?_, fun y hy z => ?_⟩
    · show |K⁻¹ * phiT σ E Gt t s z| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.2 hK)]
      calc K⁻¹ * |phiT σ E Gt t s z| ≤ K⁻¹ * K :=
            mul_le_mul_of_nonneg_left (hbd z) (inv_nonneg.2 hK.le)
        _ = 1 := inv_mul_cancel₀ hK.ne'
    · show K⁻¹ * phiT σ E Gt t s (z.1 + y, z.2) = K⁻¹ * phiT σ E Gt t s z
      rw [phiT_periodic hEper hGp t s y hy z]
  have hfun : (fun z : Phase => K * (K⁻¹ * phiT σ E Gt t s z)) = phiT σ E Gt t s :=
    funext fun z => mul_inv_cancel_left₀ hK.ne' _
  have hsc := defect_smul f h G K (fun z => K⁻¹ * phiT σ E Gt t s z)
  beta_reduce at hsc
  rw [hfun] at hsc
  rw [hsc, abs_mul, abs_of_pos hK]
  calc K * |defect f h G (fun z => K⁻¹ * phiT σ E Gt t s z)|
      ≤ K * supDefect f h G :=
        mul_le_mul_of_nonneg_left (le_supDefect G hprob hhm hhB hadm) hK.le
    _ = (M * C + 1) * (t - s) ^ (-(1 / 2 : ℝ)) * supDefect f h G := by rw [hKdef]

/-- The defect of the solution at time zero vanishes against every test. -/
theorem defect_zero_time (I : Interaction) {T : ℝ} (hT0 : 0 ≤ T) {fIn : Phase → ℝ}
    {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos} (hf : IsLinSol I T.toNNReal fIn f E)
    (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z) {h : ℝ → Phase → ℝ}
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ (perExt I.geom fIn) E h t z) (F : Phase → ℝ) :
    defect (f 0) (h 0) I.geom F = 0 := by
  have hcar0 : initialMeasure fIn I.geom.domainᶜ = 0 := by
    rw [← hf.initial]
    exact hf.carried 0 (icc_toNNReal hT0 ⟨le_rfl, hT0⟩)
  have hd0 : ∀ z, duhamel I.σ (perExt I.geom fIn) E h 0 z = perExt I.geom fIn z := fun z => by
    simp [duhamel, Sfree]
  have h1 : ∫ z in I.geom.domain, h 0 z * F z
      = ∫ z in I.geom.domain, perExt I.geom fIn z * F z := by
    refine integral_congr_ae ?_
    filter_upwards [hdu 0 ⟨le_rfl, hT0⟩] with z hz
    rw [hz, hd0 z]
  have h2 : ∫ z in I.geom.domain, perExt I.geom fIn z * F z
      = ∫ z in I.geom.domain, fIn z * F z :=
    setIntegral_congr_fun (measurableSet_domain_geom I.geom)
      (fun z hz => by rw [perExt_eq_of_mem_domain I.geom fIn hz])
  unfold defect
  rw [hf.initial, integral_initialMeasure_eq_dom I.geom hnn hfm hcar0 F, h1, h2, sub_self]

/-- The defect of the solution vanishes against every admissible test (Gronwall argument). -/
theorem defect_vanish (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {fIn : Phase → ℝ} {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos}
    (hf : IsLinSol I T.toNNReal fIn f E) (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z)
    (hfin : normB I.geom (perExt I.geom fIn) < ⊤) {h : ℝ → Phase → ℝ} {Bd : ℝ}
    (hh : BSolution I.geom T h Bd)
    (hdu : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
      h t z = duhamel I.σ (perExt I.geom fIn) E h t z)
    {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E s x‖ ≤ M)
    {C : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ (φ : Phase → ℝ) (C0 : ℝ), Measurable φ → (∀ z, |φ z| ≤ C0) →
      ∀ z : Phase, ∃ g' : Pos, HasGradientAt (fun v => Pfree I.σ τ φ (z.1, v)) g' z.2 ∧
        ‖g'‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * C0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ F : Phase → ℝ, AdmTest I.geom F → defect (f t) (h t) I.geom F = 0 := by
  have hT0 : 0 < T := hT.1
  have hT1 : T ≤ 1 := hT.2
  have hT0' : 0 ≤ T := hT0.le
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT0'⟩ 0)
  have hprob : ∀ s ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (f s) :=
    fun s hs => hf.prob s (icc_toNNReal hT0' hs)
  have hhm : ∀ s : ℝ, Measurable (h s) :=
    fun s => measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas s
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ → ℝ, U = fun s => supDefect (f s) (h s) I.geom := ⟨_, rfl⟩
  have hU : ∀ s, U s = supDefect (f s) (h s) I.geom := fun s => by rw [hUdef]
  have hUnn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ U s := fun s hs => by
    rw [hU]; exact supDefect_nonneg I.geom (hprob s hs) (hhm s) (hh.bound s hs)
  have hUb : ∀ s ∈ Icc (0 : ℝ) T, U s ≤ 1 + max Bd 0 := fun s hs => by
    rw [hU]
    exact supDefect_le I.geom (hprob s hs) (hhm s) (hh.bound s hs)
      (fun F hF => abs_defect_le I.geom (hprob s hs) (hhm s) (hh.bound s hs) hF)
  have hU0 : U 0 ≤ 0 := by
    rw [hU]
    exact supDefect_le I.geom (hprob 0 ⟨le_rfl, hT0'⟩) (hhm 0) (hh.bound 0 ⟨le_rfl, hT0'⟩)
      (fun F _ => by rw [defect_zero_time I hT0' hf hfm hnn hdu F]; simp)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 4 * (M * C + 1) ^ 2 * Real.pi + 1 := ⟨_, rfl⟩
  have hcpos : 0 < M * C + 1 := by nlinarith [mul_nonneg hM0 hCnn]
  have hl : 0 < lam := by rw [hlam]; positivity
  have hkc := kernel_const_le hcpos hlam
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {x : ℝ | ∃ r ∈ Icc (0 : ℝ) T,
      x = Real.exp (-(lam * r)) * U r} := ⟨_, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨1 + max Bd 0, ?_⟩
    rw [hSdef]
    rintro x ⟨r, hr, rfl⟩
    have he1 : Real.exp (-(lam * r)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hl.le hr.1])
    calc Real.exp (-(lam * r)) * U r ≤ 1 * U r :=
          mul_le_mul_of_nonneg_right he1 (hUnn r hr)
      _ ≤ 1 + max Bd 0 := by linarith [hUb r hr]
  have hSne : S.Nonempty := by
    refine ⟨Real.exp (-(lam * 0)) * U 0, ?_⟩
    rw [hSdef]
    exact ⟨0, ⟨le_rfl, hT0'⟩, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = sSup S := ⟨_, rfl⟩
  have hNle : ∀ r ∈ Icc (0 : ℝ) T, Real.exp (-(lam * r)) * U r ≤ N := fun r hr => by
    rw [hNdef]
    exact le_csSup hSbdd (by rw [hSdef]; exact ⟨r, hr, rfl⟩)
  have hN0 : 0 ≤ N :=
    le_trans (mul_nonneg (Real.exp_pos _).le (hUnn 0 ⟨le_rfl, hT0'⟩)) (hNle 0 ⟨le_rfl, hT0'⟩)
  have hUN : ∀ s ∈ Icc (0 : ℝ) T, U s ≤ Real.exp (lam * s) * N := by
    intro s hs
    have he : Real.exp (lam * s) * Real.exp (-(lam * s)) = 1 := by
      rw [← Real.exp_add]; simp
    calc U s = Real.exp (lam * s) * (Real.exp (-(lam * s)) * U s) := by
          rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (lam * s) * N := mul_le_mul_of_nonneg_left (hNle s hs) (Real.exp_pos _).le
  -- the time bound: U t ≤ e^{lam t} N / 2 for t in (0, T]
  have hTime : ∀ t ∈ Ioc (0 : ℝ) T, U t ≤ Real.exp (lam * t) * N / 2 := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have ht1 : t ≤ 1 := le_trans ht.2 hT1
    have hkey : ∀ F : Phase → ℝ, AdmTest I.geom F →
        |defect (f t) (h t) I.geom F| ≤ Real.exp (lam * t) * N / 2 := by
      intro F hF
      obtain ⟨hFm, hFb, hFp⟩ := hF
      rw [defect_time_identity I hT hf hfm hnn hfin hh hdu hFm (C0 := 1) hFb hFp ht]
      have hbound : ∀ s ∈ Ioo (0 : ℝ) t, ‖defect (f s) (h s) I.geom (phiT I.σ E F t s)‖
          ≤ ((M * C + 1) * N) * ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s)) := by
        intro s hs
        have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
        have hτ : t - s ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.2 hs.2, by linarith [hs.1, ht1]⟩
        have hD := defect_phiT_le I.σ_pos hM0 hCnn hC I.geom hf.borel hf.periodic (hprob s hsI)
          (hhm s) (hh.bound s hsI) (hM s hsI) hτ hFm hFb hFp
        rw [Real.norm_eq_abs]
        calc |defect (f s) (h s) I.geom (phiT I.σ E F t s)|
            ≤ (M * C + 1) * (t - s) ^ (-(1 / 2 : ℝ)) * supDefect (f s) (h s) I.geom := hD
          _ = (M * C + 1) * (t - s) ^ (-(1 / 2 : ℝ)) * U s := by rw [hU s]
          _ ≤ (M * C + 1) * (t - s) ^ (-(1 / 2 : ℝ)) * (Real.exp (lam * s) * N) :=
              mul_le_mul_of_nonneg_left (hUN s hsI)
                (mul_nonneg hcpos.le (Real.rpow_nonneg hτ.1.le _))
          _ = ((M * C + 1) * N) * ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s)) := by ring
      have hcont : Continuous (fun s : ℝ => Real.exp (lam * s)) := by fun_prop
      have hgi : IntervalIntegrable (fun s : ℝ => ((M * C + 1) * N) *
          ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s))) volume 0 t :=
        (((intervalIntegrable_sub_rpow t ht.1.le).mul_continuousOn
          hcont.continuousOn).const_mul _)
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
        rw [ae_iff]; simp
      have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) t →
          ‖defect (f s) (h s) I.geom (phiT I.σ E F t s)‖
            ≤ ((M * C + 1) * N) * ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s)) := by
        filter_upwards [hne] with s hsne hs
        exact hbound s ⟨hs.1, lt_of_le_of_ne hs.2 hsne⟩
      have hle := intervalIntegral.norm_integral_le_of_norm_le ht.1.le hae hgi
      rw [← Real.norm_eq_abs]
      refine hle.trans ?_
      rw [intervalIntegral.integral_const_mul]
      have hk := kernel_exp_bound hl ht.1.le
      have hcN : 0 ≤ (M * C + 1) * N := mul_nonneg hcpos.le hN0
      calc ((M * C + 1) * N) * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (lam * s)
          ≤ ((M * C + 1) * N) * (Real.exp (lam * t) * ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi)) :=
            mul_le_mul_of_nonneg_left hk hcN
        _ = (Real.exp (lam * t) * N) * ((M * C + 1) * ((1 / lam) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi)) := by
            ring
        _ ≤ (Real.exp (lam * t) * N) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hkc (mul_nonneg (Real.exp_pos _).le hN0)
        _ = Real.exp (lam * t) * N / 2 := by ring
    have hUt := supDefect_le I.geom (hprob t htI) (hhm t) (hh.bound t htI)
      (fun F hF => hkey F hF)
    rw [← hU t] at hUt
    exact hUt
  -- N is zero
  have hN2 : N ≤ N / 2 := by
    have hle' : ∀ x ∈ S, x ≤ N / 2 := by
      rw [hSdef]
      rintro x ⟨r, hr, rfl⟩
      rcases hr.1.eq_or_lt with h0 | h0
      · subst h0
        simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]
        linarith [hU0, hN0]
      · have hτ := hTime r ⟨h0, hr.2⟩
        have he2 : Real.exp (-(lam * r)) * Real.exp (lam * r) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (-(lam * r)) * U r ≤ Real.exp (-(lam * r)) * (Real.exp (lam * r) * N / 2) :=
              mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le
          _ = (Real.exp (-(lam * r)) * Real.exp (lam * r)) * N / 2 := by ring
          _ = N / 2 := by rw [he2, one_mul]
    calc N = sSup S := hNdef
      _ ≤ N / 2 := csSup_le hSne hle'
  have hNz : N = 0 := le_antisymm (by linarith) hN0
  intro t ht F hF
  have htI : t ∈ Icc (0 : ℝ) T := ht
  have hsup := le_supDefect I.geom (hprob t htI) (hhm t) (hh.bound t htI) hF
  rw [← hU t] at hsup
  have hUt0 : U t ≤ 0 := by
    have := hUN t htI
    rw [hNz, mul_zero] at this
    exact this
  exact abs_nonpos_iff.1 (le_trans hsup hUt0)

/-! ### Identification of the measure and the final statement -/

theorem wrap_pair_of_mem (G : Geometry) {z : Phase} (hz : z ∈ G.domain) :
    (G.wrap z.1, z.2) = z := by
  rw [wrap_eq_of_mem_cell_geom G hz.1]

theorem defect_zero_bdd (I : Interaction) {f : Measure Phase} {h : Phase → ℝ}
    (hvan : ∀ F : Phase → ℝ, AdmTest I.geom F → defect f h I.geom F = 0)
    {G : Phase → ℝ} (hG : Measurable G)
    (hGp : ∀ y ∈ I.geom.periods, ∀ z : Phase, G (z.1 + y, z.2) = G z)
    {C0 : ℝ} (hC0 : ∀ z, |G z| ≤ C0) : defect f h I.geom G = 0 := by
  have hC0nn : 0 ≤ C0 := (abs_nonneg _).trans (hC0 0)
  have hpos : (0 : ℝ) < C0 + 1 := by linarith
  have hF : AdmTest I.geom (fun z => (C0 + 1)⁻¹ * G z) := by
    refine ⟨measurable_const.mul hG, fun z => ?_, fun y hy z => ?_⟩
    · show |(C0 + 1)⁻¹ * G z| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
      calc (C0 + 1)⁻¹ * |G z| ≤ (C0 + 1)⁻¹ * (C0 + 1) :=
            mul_le_mul_of_nonneg_left (le_trans (hC0 z) (by linarith)) (inv_nonneg.2 hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    · show (C0 + 1)⁻¹ * G (z.1 + y, z.2) = (C0 + 1)⁻¹ * G z
      rw [hGp y hy z]
  have hsc := defect_smul f h I.geom (C0 + 1) (fun z => (C0 + 1)⁻¹ * G z)
  have hfun : (fun z => (C0 + 1) * ((C0 + 1)⁻¹ * G z)) = G :=
    funext fun z => mul_inv_cancel_left₀ hpos.ne' _
  beta_reduce at hsc
  rw [hfun] at hsc
  rw [hsc, hvan _ hF, mul_zero]

theorem real_eq_inter_dom (G : Geometry) {μ : Measure Phase} (hμ : μ G.domainᶜ = 0)
    {S : Set Phase} (hS : MeasurableSet S) : μ.real S = μ.real (S ∩ G.domain) := by
  have hdom := measurableSet_domain_geom G
  have h0 : μ (S \ G.domain) = 0 := measure_mono_null (fun z hz => hz.2) hμ
  have h1 : μ (S ∩ G.domain) = μ S := by
    have : μ (S ∩ G.domain) + μ (S \ G.domain) = μ S := measure_inter_add_sdiff S hdom
    rw [h0, add_zero] at this
    exact this
  rw [Measure.real, Measure.real, h1]

/-- The set formula `f_t(S) = ∫_{dom ∩ S} h_t` for measurable `S`. -/
theorem real_set_formula (I : Interaction) {f : Measure Phase} {h : Phase → ℝ}
    (hhm : Measurable h) (hcar : f I.geom.domainᶜ = 0)
    (hvan : ∀ G : Phase → ℝ, Measurable G →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, G (z.1 + y, z.2) = G z) →
      ∀ C0 : ℝ, (∀ z, |G z| ≤ C0) → defect f h I.geom G = 0)
    {S : Set Phase} (hS : MeasurableSet S) :
    f.real S = ∫ z in I.geom.domain ∩ S, h z := by
  have hdom := measurableSet_domain_geom I.geom
  have hm : Measurable (fun z : Phase => (I.geom.wrap z.1, z.2)) :=
    ((measurable_wrap_geom I.geom).comp measurable_fst).prodMk measurable_snd
  obtain ⟨A, hAdef⟩ : ∃ A : Set Phase, A = (fun z : Phase => (I.geom.wrap z.1, z.2)) ⁻¹' S :=
    ⟨_, rfl⟩
  have hA : MeasurableSet A := by rw [hAdef]; exact hm hS
  have hAset : I.geom.domain ∩ A = I.geom.domain ∩ S := by
    ext z
    constructor
    · rintro ⟨hz, hzA⟩
      refine ⟨hz, ?_⟩
      rw [hAdef, Set.mem_preimage, wrap_pair_of_mem I.geom hz] at hzA
      exact hzA
    · rintro ⟨hz, hzS⟩
      refine ⟨hz, ?_⟩
      rw [hAdef, Set.mem_preimage, wrap_pair_of_mem I.geom hz]
      exact hzS
  have hG : Measurable (A.indicator (1 : Phase → ℝ)) := measurable_one.indicator hA
  have hGp : ∀ y ∈ I.geom.periods, ∀ z : Phase,
      A.indicator (1 : Phase → ℝ) (z.1 + y, z.2) = A.indicator (1 : Phase → ℝ) z := by
    intro y hy z
    have key : (z.1 + y, z.2) ∈ A ↔ z ∈ A := by
      rw [hAdef]
      simp only [Set.mem_preimage]
      rw [wrap_add_period I.geom hy]
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (key.2 hz)]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h' => hz (key.1 h'))]
  have hGb : ∀ z, |A.indicator (1 : Phase → ℝ) z| ≤ 1 := by
    intro z
    unfold Set.indicator
    split_ifs <;> simp
  have hz0 := hvan (A.indicator (1 : Phase → ℝ)) hG hGp 1 hGb
  unfold defect at hz0
  rw [integral_indicator_one hA] at hz0
  have hint : ∫ z in I.geom.domain, h z * A.indicator (1 : Phase → ℝ) z
      = ∫ z in I.geom.domain ∩ A, h z := by
    have hfun : (fun z => h z * A.indicator (1 : Phase → ℝ) z) = A.indicator h := by
      funext z
      by_cases hz : z ∈ A <;> simp [hz]
    rw [hfun, setIntegral_indicator hA]
  rw [hint, hAset] at hz0
  have hreal : f.real A = f.real S := by
    rw [real_eq_inter_dom I.geom hcar hA, real_eq_inter_dom I.geom hcar hS,
      Set.inter_comm A, Set.inter_comm S, hAset]
  linarith [hz0, hreal]

/-- Positivity and the measure identity at a fixed time. -/
theorem measure_identify_at (I : Interaction) {f : Measure Phase} [IsProbabilityMeasure f]
    {h : Phase → ℝ} (hhm : Measurable h) (hcar : f I.geom.domainᶜ = 0)
    (hint : Integrable h (volume.restrict I.geom.domain))
    (hvan : ∀ G : Phase → ℝ, Measurable G →
      (∀ y ∈ I.geom.periods, ∀ z : Phase, G (z.1 + y, z.2) = G z) →
      ∀ C0 : ℝ, (∀ z, |G z| ≤ C0) → defect f h I.geom G = 0) :
    f = (volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h z)) ∧
      ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h z := by
  have hdom := measurableSet_domain_geom I.geom
  have hS0 : MeasurableSet {z : Phase | h z < 0} := measurableSet_lt hhm measurable_const
  have hformula := real_set_formula I hhm hcar hvan hS0
  have hsub_int : Integrable h (volume.restrict (I.geom.domain ∩ {z : Phase | h z < 0})) :=
    hint.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hnonpos : ∫ z in I.geom.domain ∩ {z : Phase | h z < 0}, h z ≤ 0 :=
    setIntegral_nonpos (hdom.inter hS0) (fun z hz => le_of_lt hz.2)
  have hnonneg : 0 ≤ ∫ z in I.geom.domain ∩ {z : Phase | h z < 0}, h z := by
    rw [← hformula]; exact ENNReal.toReal_nonneg
  have hzero : ∫ z in I.geom.domain ∩ {z : Phase | h z < 0}, h z = 0 :=
    le_antisymm hnonpos hnonneg
  have hbad : volume (I.geom.domain ∩ {z : Phase | h z < 0}) = 0 := by
    have hf0 : 0 ≤ᵐ[volume.restrict (I.geom.domain ∩ {z : Phase | h z < 0})] (fun z => -h z) :=
      ae_restrict_of_forall_mem (hdom.inter hS0) (fun z hz => by
        have h2 : h z < 0 := hz.2
        show 0 ≤ -h z
        linarith)
    have hfi : IntegrableOn (fun z => -h z) (I.geom.domain ∩ {z : Phase | h z < 0}) volume :=
      hsub_int.neg
    have hI0 : ∫ z in I.geom.domain ∩ {z : Phase | h z < 0}, -h z = 0 := by
      rw [integral_neg, hzero, neg_zero]
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hf0 hfi).1 hI0
    have hae' : ∀ᵐ z ∂(volume : Measure Phase),
        z ∈ I.geom.domain ∩ {z : Phase | h z < 0} → -h z = 0 :=
      (ae_restrict_iff' (hdom.inter hS0)).1 hae
    have hnot : ∀ᵐ z ∂(volume : Measure Phase), z ∉ I.geom.domain ∩ {z : Phase | h z < 0} := by
      filter_upwards [hae'] with z hz hzS
      have h3 := hz hzS
      have h2 : h z < 0 := hzS.2
      linarith
    have hset : {a : Phase | ¬ (a ∉ I.geom.domain ∩ {z : Phase | h z < 0})}
        = I.geom.domain ∩ {z : Phase | h z < 0} := by
      ext a; simp
    have := ae_iff.1 hnot
    rw [hset] at this
    exact this
  have hpos : ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h z := by
    rw [ae_restrict_iff' hdom]
    have hset : {a : Phase | ¬ (a ∉ I.geom.domain ∩ {z : Phase | h z < 0})}
        = I.geom.domain ∩ {z : Phase | h z < 0} := by
      ext a; simp
    have hae0 : ∀ᵐ z ∂(volume : Measure Phase), z ∉ I.geom.domain ∩ {z : Phase | h z < 0} :=
      ae_iff.2 (by rw [hset]; exact hbad)
    filter_upwards [hae0] with z hz hzd
    by_contra hneg
    exact hz ⟨hzd, not_le.1 hneg⟩
  refine ⟨?_, hpos⟩
  refine Measure.ext fun S hS => ?_
  rw [withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hfS : f S = ENNReal.ofReal (f.real S) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top f S)]
  rw [hfS, real_set_formula I hhm hcar hvan hS, Set.inter_comm S]
  have hint' : Integrable h (volume.restrict (I.geom.domain ∩ S)) :=
    hint.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hnn' : 0 ≤ᵐ[volume.restrict (I.geom.domain ∩ S)] h :=
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hpos
  exact ofReal_integral_eq_lintegral_ofReal hint' hnn'

/-- **Blueprint statement.** Positive B-solution for a probability linear solution. -/
theorem prob_solution_is_B (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1)
    {fIn : Phase → ℝ} {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos}
    (hf : IsLinSol I (T.toNNReal) fIn f E) (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z)
    (hfin : normB I.geom (perExt I.geom fIn) < ⊤) :
    ∃ (Bd : ℝ) (h : ℝ → Phase → ℝ), BSolution I.geom T h Bd ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ z ∂(volume.restrict I.geom.domain),
        h t z = duhamel I.σ (perExt I.geom fIn) E h t z) ∧
      (∀ t ∈ Icc (0 : ℝ) T, f t = (volume.restrict I.geom.domain).withDensity
          (fun z => ENNReal.ofReal (h t z)) ∧
        ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h t z) := by
  have hT0 : 0 < T := hT.1
  have hT1 : T ≤ 1 := hT.2
  have hT0' : 0 ≤ T := hT0.le
  obtain ⟨M, hM0⟩ := hf.bdd
  have hM' : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E s x‖ ≤ M :=
    fun s hs x => hM0 s (icc_toNNReal hT0' hs) x
  obtain ⟨C, hCnn, hC⟩ := Pfree_gradv_bound I.σ I.σ_pos
  obtain ⟨Bd, h, hh, hdu, -⟩ := linear_exists_unique I.geom I.σ I.σ_pos T hT E hf.borel
    hf.periodic M hM' (perExt I.geom fIn) (perExt_measurable I.geom hfm)
    (perExt_periodic I.geom fIn) hfin
  refine ⟨Bd, h, hh, hdu, fun t ht => ?_⟩
  have htT : t ∈ Icc (0 : ℝ) T := ht
  have hvan := defect_vanish I hT hf hfm hnn hfin hh hdu hM' hCnn hC
  haveI : IsProbabilityMeasure (f t) := hf.prob t (icc_toNNReal hT0' htT)
  have hcar : f t I.geom.domainᶜ = 0 := hf.carried t (icc_toNNReal hT0' htT)
  have hhm : Measurable (h t) := measurable_slice_of (f := fun p : ℝ × Phase => h p.1 p.2) hh.meas t
  have hhfin : normB I.geom (h t) < ⊤ := lt_of_le_of_lt (hh.bound t htT) ENNReal.ofReal_lt_top
  have hint := integrable_of_normB_lt I.geom hhm hhfin
  exact measure_identify_at I hhm hcar hint
    (fun G hG hGp C0 hC0 => defect_zero_bdd I (hvan t htT) hG hGp hC0)

end VPFPChaos
