module

public import RieszChaos.Proofs.HSell
public import RieszChaos.Proofs.KernelHS
public import RieszChaos.Setting.Measures
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Hilbert–Schmidt norms of integral kernels in a Hilbert basis

Let `μ` be a probability measure on `Z`, and let `X`, `Y : L²(μ) →L L²(μ)` be represented by
bounded measurable kernels `k`, `l` (`RepresentsIntegralOperator`). For a Hilbert basis `e` of
`L²(μ)` with countable index set we prove, with `hlJ` from `RieszChaos/Proofs/HSell.lean`,

* `hk_inner`: `⟪hlJ e X, hlJ e Y⟫ = ∫ z, ∫ z', k z z' * l z z' ∂μ ∂μ`;
* `hk_norm_sq`: `‖hlJ e X‖² = ∫ z, ∫ z', k z z' ^ 2 ∂μ ∂μ`;
* `hk_continuousOn`: continuity of `s ↦ hlJ e (X s)` for a family of kernels that are
  uniformly bounded and continuous in the parameter.

The proofs use the a.e. Parseval identity `(X e_i) z = ⟪e_i, k(z,·)⟫` and the
dominated convergence theorem. Also proved: `hk_exists_countable_basis`, the existence of a
countable Hilbert basis of `L²(μ)` for the phase space `Phase`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.Proofs

/-! ### Countable Hilbert bases of separable spaces -/

/-- An orthonormal family in a separable real inner product space has countable index. -/
theorem hk_countable_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {ι : Type*} {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  classical
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense E
  have hclose : ∀ i, ∃ y ∈ D, dist y (v i) < 1 / 2 := by
    intro i
    have hx : v i ∈ closure D := by
      rw [hDdense.closure_eq]
      exact Set.mem_univ _
    rw [Metric.mem_closure_iff] at hx
    obtain ⟨y, hyD, hxy⟩ := hx (1 / 2) (by norm_num)
    exact ⟨y, hyD, by rw [dist_comm]; exact hxy⟩
  choose f hfD hfdist using hclose
  haveI : Countable D := hDcount.to_subtype
  have hinj : Function.Injective (fun i => (⟨f i, hfD i⟩ : D)) := by
    intro i j hij
    have hfij : f i = f j := congrArg Subtype.val hij
    by_contra hne
    have hinner : inner ℝ (v i) (v j) = 0 := hv.2 hne
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hinner, hv.1 i, hv.1 j]
      norm_num
    have hgt : (1 : ℝ) < dist (v i) (v j) := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (v i - v j)]
    have htri : dist (v i) (v j) ≤ dist (v i) (f i) + dist (f j) (v j) := by
      calc dist (v i) (v j) ≤ dist (v i) (f i) + dist (f i) (v j) := dist_triangle _ _ _
        _ = dist (v i) (f i) + dist (f j) (v j) := by rw [hfij]
    have h1 : dist (f i) (v i) < 1 / 2 := hfdist i
    have h2 : dist (f j) (v j) < 1 / 2 := hfdist j
    rw [dist_comm] at h1
    linarith
  exact hinj.countable

/-- The phase space `L²(μ)` of a probability measure `μ` has a Hilbert basis with countable
index set. -/
theorem hk_exists_countable_basis (μ : Measure RieszChaos.Phase) [IsProbabilityMeasure μ] :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)), Countable ι := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  haveI : IsSeparable μ := inferInstance
  haveI : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := inferInstance
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 μ)
  have hon : Orthonormal ℝ ((↑) : w → Lp ℝ 2 μ) := by
    rw [← hb]
    exact b.orthonormal
  haveI : Countable w := hk_countable_of_orthonormal hon
  exact ⟨w, b, inferInstance⟩

/-! ### Kernels on a probability space -/

section Kernel

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

/-- Sections of a bounded measurable kernel lie in `L²(μ)`. -/
theorem hk_memLp_section {k : Z → Z → ℝ} (hkm : Measurable (Function.uncurry k)) {C : ℝ}
    (hkb : ∀ z z', ‖k z z'‖ ≤ C) (z : Z) : MemLp (k z) 2 μ := by
  have hm : Measurable (k z) := hkm.comp measurable_prodMk_left
  exact MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun z' => hkb z z')

/-- A bounded measurable kernel is a Hilbert–Schmidt kernel on `μ × μ`. -/
theorem hk_isHilbertSchmidtKernel {k : Z → Z → ℝ} (hkm : Measurable (Function.uncurry k))
    {C : ℝ} (hkb : ∀ z z', ‖k z z'‖ ≤ C) : IsHilbertSchmidtKernel μ k :=
  MemLp.of_bound hkm.aestronglyMeasurable C (ae_of_all _ fun p => hkb p.1 p.2)

/-- An operator represented by a bounded measurable kernel is Hilbert–Schmidt. -/
theorem hk_isHS {k : Z → Z → ℝ} {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hkm : Measurable (Function.uncurry k)) {C : ℝ} (hkb : ∀ z z', ‖k z z'‖ ≤ C)
    (hT : RepresentsIntegralOperator k T) : IsHilbertSchmidt T :=
  isHilbertSchmidt_of_representsIntegralOperator_proof (hk_isHilbertSchmidtKernel hkm hkb) hT

/-- The integrand `z' ↦ k(z,z') f(z')` is integrable for a bounded kernel. -/
theorem hk_integrable_mul {k : Z → Z → ℝ} (hkm : Measurable (Function.uncurry k)) {C : ℝ}
    (hkb : ∀ z z', ‖k z z'‖ ≤ C) (z : Z) (f : Lp ℝ 2 μ) :
    Integrable (fun z' => k z z' * (f : Z → ℝ) z') μ := by
  have hf : Integrable (fun z' => (f : Z → ℝ) z') μ := (Lp.memLp f).integrable one_le_two
  have hm : Measurable (k z) := hkm.comp measurable_prodMk_left
  exact hf.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun z' => hkb z z')

/-- Differences of integral operators are represented by the differences of kernels. -/
theorem hk_represents_sub {k l : Z → Z → ℝ} {T S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hkm : Measurable (Function.uncurry k)) {C : ℝ} (hkb : ∀ z z', ‖k z z'‖ ≤ C)
    (hlm : Measurable (Function.uncurry l)) {D : ℝ} (hlb : ∀ z z', ‖l z z'‖ ≤ D)
    (hT : RepresentsIntegralOperator k T) (hS : RepresentsIntegralOperator l S) :
    RepresentsIntegralOperator (fun z z' => k z z' - l z z') (T - S) := by
  intro f
  filter_upwards [hT f, hS f, Lp.coeFn_sub (T f) (S f)] with x h1 h2 h3
  have h4 : ((T - S) f : Z → ℝ) x = (T f : Z → ℝ) x - (S f : Z → ℝ) x := h3
  rw [h4, h1, h2, ← integral_sub (hk_integrable_mul hkm hkb x f)
    (hk_integrable_mul hlm hlb x f)]
  congr 1
  funext y
  simp only [sub_mul]

/-! ### The section vectors `k(z, ·) ∈ L²(μ)` -/

/-- The element of `L²(μ)` given by the section `k z ·`. -/
noncomputable def hk_vec (k : Z → Z → ℝ) (hk : ∀ z, MemLp (k z) 2 μ) (z : Z) : Lp ℝ 2 μ :=
  (hk z).toLp (k z)

theorem hk_vec_coe (k : Z → Z → ℝ) (hk : ∀ z, MemLp (k z) 2 μ) (z : Z) :
    (hk_vec k hk z : Z → ℝ) =ᵐ[μ] k z :=
  MemLp.coeFn_toLp (hk z)

theorem hk_inner_vec (k : Z → Z → ℝ) (hk : ∀ z, MemLp (k z) 2 μ) (z : Z) (f : Lp ℝ 2 μ) :
    inner ℝ f (hk_vec k hk z) = ∫ z', k z z' * (f : Z → ℝ) z' ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hk_vec_coe k hk z] with z' hz'
  rw [hz']
  simp [mul_comm]

theorem hk_inner_vec2 (k l : Z → Z → ℝ) (hk : ∀ z, MemLp (k z) 2 μ)
    (hl : ∀ z, MemLp (l z) 2 μ) (z : Z) :
    inner ℝ (hk_vec k hk z) (hk_vec l hl z) = ∫ z', k z z' * l z z' ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hk_vec_coe k hk z, hk_vec_coe l hl z] with z' h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem hk_norm_L2 (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ z, (f : Z → ℝ) z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [sq]

theorem hk_inner_real (a b : ℝ) : inner ℝ a b = a * b := by
  simp [mul_comm]

/-! ### Inner products and norms in a Hilbert basis -/

/-- **Inner product formula.** For bounded measurable kernels `k`, `l` representing `T`, `S`:
`⟪hlJ e T, hlJ e S⟫ = ∫ z, ∫ z', k z z' * l z z'`. -/
theorem hk_inner {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    {k l : Z → Z → ℝ} (hkm : Measurable (Function.uncurry k)) {C : ℝ}
    (hkb : ∀ z z', ‖k z z'‖ ≤ C) (hlm : Measurable (Function.uncurry l)) {D : ℝ}
    (hlb : ∀ z z', ‖l z z'‖ ≤ D) {T S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator k T) (hS : RepresentsIntegralOperator l S) :
    inner ℝ (hlJ e T) (hlJ e S) = ∫ z, ∫ z', k z z' * l z z' ∂μ ∂μ := by
  have hTH := hk_isHS hkm hkb hT
  have hSH := hk_isHS hlm hlb hS
  have hk : ∀ z, MemLp (k z) 2 μ := hk_memLp_section hkm hkb
  have hl : ∀ z, MemLp (l z) 2 μ := hk_memLp_section hlm hlb
  set F : ι → Z → ℝ := fun i z => inner ℝ ((T (e i)) z) ((S (e i)) z) with hF
  have hF_int : ∀ i, Integrable (F i) μ := fun i => L2.integrable_inner (T (e i)) (S (e i))
  -- the pointwise Parseval identity, almost everywhere in `z`
  have hpt : ∀ᵐ z ∂μ, ∀ i, F i z =
      inner ℝ (hk_vec k hk z) (e i) * inner ℝ (e i) (hk_vec l hl z) := by
    filter_upwards [ae_all_iff.2 (fun i => hT (e i)), ae_all_iff.2 (fun i => hS (e i))]
      with z h1 h2 i
    simp only [hF]
    rw [h1 i, h2 i, ← hk_inner_vec k hk z (e i), ← hk_inner_vec l hl z (e i),
      hk_inner_real, real_inner_comm (e i) (hk_vec k hk z)]
  -- the integrand is dominated in `L¹` by summable terms (Cauchy–Schwarz via AM–GM)
  have hF_sum : Summable fun i => ∫ z, ‖F i z‖ ∂μ := by
    have hbound : Summable fun i => (‖(T (e i))‖ ^ 2 + ‖(S (e i))‖ ^ 2) / 2 :=
      ((hl_summable hTH e).add (hl_summable hSH e)).div_const 2
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun z => norm_nonneg _)
      (fun i => ?_) hbound
    have hsq1 : Integrable (fun z => (T (e i) : Z → ℝ) z ^ 2) μ :=
      (Lp.memLp (T (e i))).integrable_sq
    have hsq2 : Integrable (fun z => (S (e i) : Z → ℝ) z ^ 2) μ :=
      (Lp.memLp (S (e i))).integrable_sq
    calc ∫ z, ‖F i z‖ ∂μ
        ≤ ∫ z, ((T (e i) : Z → ℝ) z ^ 2 + (S (e i) : Z → ℝ) z ^ 2) / 2 ∂μ := by
          refine integral_mono (hF_int i).norm (((hsq1.add hsq2)).div_const 2) (fun z => ?_)
          simp only [F, hk_inner_real, Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|(T (e i) : Z → ℝ) z| - |(S (e i) : Z → ℝ) z|),
            sq_abs ((T (e i) : Z → ℝ) z), sq_abs ((S (e i) : Z → ℝ) z)]
      _ = (‖(T (e i))‖ ^ 2 + ‖(S (e i))‖ ^ 2) / 2 := by
          rw [integral_div, integral_add hsq1 hsq2, ← hk_norm_L2, ← hk_norm_L2]
  have hsum_eq : ∑' i, inner ℝ (T (e i)) (S (e i)) = ∫ z, ∑' i, F i z ∂μ := by
    rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq]
    exact tsum_congr fun i => (L2.inner_def _ _).symm
  rw [hl_inner_eq_tsum hTH hSH e, hsum_eq]
  refine integral_congr_ae ?_
  filter_upwards [hpt] with z hz
  rw [tsum_congr hz, HilbertBasis.tsum_inner_mul_inner, hk_inner_vec2 k l hk hl z]

/-- **Norm formula.** `‖hlJ e X‖² = ∫ z, ∫ z', k z z' ^ 2`. -/
theorem hk_norm_sq {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    {k : Z → Z → ℝ} (hkm : Measurable (Function.uncurry k)) {C : ℝ}
    (hkb : ∀ z z', ‖k z z'‖ ≤ C) {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator k T) :
    ‖hlJ e T‖ ^ 2 = ∫ z, ∫ z', k z z' ^ 2 ∂μ ∂μ := by
  rw [← real_inner_self_eq_norm_sq, hk_inner e hkm hkb hkm hkb hT hT]
  simp only [sq]

/-- The bound `‖(a - b)²‖ ≤ 4 C²` when `‖a‖, ‖b‖ ≤ C`. -/
theorem hk_sq_diff_le {a b C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖(a - b) ^ 2‖ ≤ 4 * C ^ 2 := by
  have ha' : |a| ≤ C := by simpa [Real.norm_eq_abs] using ha
  have hb' : |b| ≤ C := by simpa [Real.norm_eq_abs] using hb
  have hab : |a - b| ≤ 2 * C := (abs_sub a b).trans (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [abs_nonneg (a - b), sq_abs (a - b)]

/-! ### Continuity in a parameter -/

/-- **Continuity.** A family of uniformly bounded measurable kernels, continuous in the
parameter, gives continuity of `s ↦ hlJ e (X s)` on `S`. -/
theorem hk_continuousOn {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    {S : Set ℝ} {Top : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {kk : ℝ → Z → Z → ℝ} {C : ℝ}
    (hkm : ∀ s ∈ S, Measurable (Function.uncurry (kk s)))
    (hkb : ∀ s ∈ S, ∀ z z', ‖kk s z z'‖ ≤ C)
    (hT : ∀ s ∈ S, RepresentsIntegralOperator (kk s) (Top s))
    (hcont : ∀ z z', ContinuousOn (fun s => kk s z z') S) :
    ContinuousOn (fun s => hlJ e (Top s)) S := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  -- the squared distance is an iterated integral of the squared kernel difference
  have hformula : ∀ r ∈ S, ‖hlJ e (Top r) - hlJ e (Top s)‖ =
      √(∫ z, ∫ z', (kk r z z' - kk s z z') ^ 2 ∂μ ∂μ) := by
    intro r hr
    have hTr := hk_isHS (hkm r hr) (hkb r hr) (hT r hr)
    have hTs := hk_isHS (hkm s hs) (hkb s hs) (hT s hs)
    have hdiff := hk_represents_sub (hkm r hr) (hkb r hr) (hkm s hs) (hkb s hs) (hT r hr) (hT s hs)
    have hmr : Measurable (Function.uncurry fun z z' => kk r z z' - kk s z z') :=
      (hkm r hr).sub (hkm s hs)
    have hbdd : ∀ z z', ‖kk r z z' - kk s z z'‖ ≤ C + C := fun z z' =>
      (norm_sub_le _ _).trans (add_le_add (hkb r hr z z') (hkb s hs z z'))
    rw [← hl_sub hTr hTs e, ← Real.sqrt_sq (norm_nonneg (hlJ e (Top r - Top s))),
      hk_norm_sq e hmr hbdd hdiff]

  -- dominated convergence, first in the inner variable, then in the outer one
  have hbd : ∀ r ∈ S, ∀ z z', ‖(kk r z z' - kk s z z') ^ 2‖ ≤ 4 * C ^ 2 :=
    fun r hr z z' => hk_sq_diff_le (hkb r hr z z') (hkb s hs z z')
  have hinner : ∀ z, Tendsto (fun r => ∫ z', (kk r z z' - kk s z z') ^ 2 ∂μ) (𝓝[S] s)
      (𝓝 0) := by
    intro z
    have hmeas : ∀ r ∈ S, Measurable (fun z' => (kk r z z' - kk s z z') ^ 2) := by
      intro r hr
      exact ((((hkm r hr).sub (hkm s hs)).pow_const 2)).comp measurable_prodMk_left
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[S] s)
      (F := fun r z' => (kk r z z' - kk s z z') ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => 4 * C ^ 2)
      (eventually_nhdsWithin_of_forall fun r hr => (hmeas r hr).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun r hr => ae_of_all _ fun z' => hbd r hr z z')
      (integrable_const _)
      (ae_of_all _ fun z' => by
        have hc : Tendsto (fun r => kk r z z') (𝓝[S] s) (𝓝 (kk s z z')) :=
          (hcont z z' s hs).tendsto
        have h2 := ((hc.sub_const (kk s z z')).pow 2)
        simpa using h2)
    simpa using h
  have hI : Tendsto (fun r => ∫ z, ∫ z', (kk r z z' - kk s z z') ^ 2 ∂μ ∂μ) (𝓝[S] s) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[S] s)
      (F := fun r z => ∫ z', (kk r z z' - kk s z z') ^ 2 ∂μ) (f := fun _ => (0 : ℝ))
      (fun _ => 4 * C ^ 2)
      (eventually_nhdsWithin_of_forall fun r hr => by
        have hm : Measurable (Function.uncurry fun z z' => (kk r z z' - kk s z z') ^ 2) :=
          ((hkm r hr).sub (hkm s hs)).pow_const 2
        exact (StronglyMeasurable.integral_prod_right' (ν := μ)
          (f := Function.uncurry fun z z' => (kk r z z' - kk s z z') ^ 2)
          hm.stronglyMeasurable).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun r hr => ae_of_all _ fun z => by
        have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z' =>
          (kk r z z' - kk s z z') ^ 2) (C := 4 * C ^ 2)
          (ae_of_all _ fun z' => hbd r hr z z')
        simpa [probReal_univ] using hb)
      (integrable_const _)
      (ae_of_all _ fun z => hinner z)
    simpa using h
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hI
  rw [Real.sqrt_zero] at h2
  exact h2.congr' (eventually_nhdsWithin_of_forall fun r hr => (hformula r hr).symm)

end Kernel

end RieszChaos.Proofs
