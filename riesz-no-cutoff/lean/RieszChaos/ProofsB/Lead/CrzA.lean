module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.E3.RowBound
public import RieszChaos.ProofsB.SoftShellBound
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.ProofsB.SoftVisitBounds

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

lemma crz_prob {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    IsProbabilityMeasure (vlasovMeasure f 0) :=
  svb_soft_isProbabilityMeasure_vlasovMeasure_zero hb hT0.le

/-- Uniform in `d` bound on the centring part. -/
lemma crz_centring_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) :
    ∃ E0 : ℝ, 0 ≤ E0 ∧ ∀ d : ℝ, 0 < d → ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      |regCentringPulledBackKernel χ d f Φ t z z'| ≤ E0 := by
  obtain ⟨B, hB0, hBb⟩ := ecm1_score_bound hb
  obtain ⟨Cρ0, hCρ00, hCρ⟩ := soft_spatialDensity_bound hb.regularity
  obtain ⟨CE, hE⟩ : ∃ CE : ℝ, ∀ R : ℝ, 0 < R → ∀ s ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ R f s x‖ ≤ CE :=
    ⟨_, fun R hR s hs x => m14_regField_bound_unif hb hΦ hT0 hCρ00 hCρ hχ hR hs x⟩
  refine ⟨B * |CE|, mul_nonneg hB0 (abs_nonneg _), fun d hd t ht z z' => ?_⟩
  exact abs_regCentring_le hB0 (abs_nonneg _) (fun w => hBb t ht (Φ t 0 w))
    (fun x => (hE d hd t ht x).trans (le_abs_self _)) z z'

/-- The symmetrised kernel `bSourceKernel` equals `crsSym` plus the centring terms. -/
lemma crz_decomp (d t : ℝ) {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (z z' : Phase) :
    SoftGrad.bSourceKernel χ d f Φ t z z' = crsSym χ d f Φ t z z' +
      (regCentringPulledBackKernel χ d f Φ t z z' + regCentringPulledBackKernel χ d f Φ t z' z) := by
  unfold SoftGrad.bSourceKernel crsSym
  rw [regularisedPulledBackKernel_eq_regRaw_add_regCentring d t z z',
    regularisedPulledBackKernel_eq_regRaw_add_regCentring d t z' z]
  ring

lemma crz_s_meas {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => crsSym χ d f Φ t p.1 p.2) := by
  have h1 : Measurable (Function.uncurry (regRawPulledBackKernel χ d f Φ t)) :=
    regRaw_measurable_time hb hΦ hT0 hχ hd ht
  have h2 : Measurable (Function.uncurry (regRawPulledBackKernel χ d f Φ t) ∘ Prod.swap) :=
    h1.comp measurable_swap
  unfold crsSym
  exact Measurable.add h1 h2

lemma crz_D_meas {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase =>
      regCentringPulledBackKernel χ d f Φ t p.1 p.2 + regCentringPulledBackKernel χ d f Φ t p.2 p.1) := by
  have c1 : Measurable (Function.uncurry (regCentringPulledBackKernel χ d f Φ t)) :=
    regCentring_measurable_time hb hΦ hT0 hχ hd ht
  have c2 : Measurable (Function.uncurry (regCentringPulledBackKernel χ d f Φ t) ∘ Prod.swap) :=
    c1.comp measurable_swap
  exact Measurable.add c1 c2

lemma crz_b_meas {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => SoftGrad.bSourceKernel χ d f Φ t p.1 p.2) := by
  have e : (fun p : Phase × Phase => SoftGrad.bSourceKernel χ d f Φ t p.1 p.2) =
      fun p => crsSym χ d f Φ t p.1 p.2 + (regCentringPulledBackKernel χ d f Φ t p.1 p.2 +
        regCentringPulledBackKernel χ d f Φ t p.2 p.1) :=
    funext fun p => crz_decomp d t p.1 p.2
  rw [e]
  exact (crz_s_meas hb hΦ hT0 hχ hd ht).add (crz_D_meas hb hΦ hT0 hχ hd ht)

/-- Pointwise bound of the kernel for `d ≤ 1`. -/
lemma crz_b_bdd {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      |SoftGrad.bSourceKernel χ d f Φ t z z'| ≤ M / d ^ 2 := by
  obtain ⟨C₁, hC₁, hK⟩ := M6.m4_Kx_bound hb hΦ hT0 hχ
  refine ⟨2 * C₁, by positivity, fun d hd hd1 t ht z z' => ?_⟩
  unfold SoftGrad.bSourceKernel
  have h1 := hK d hd hd1 t ht z z'
  have h2 := hK d hd hd1 t ht z' z
  calc |regularisedPulledBackKernel 2 χ d f Φ t z z' + regularisedPulledBackKernel 2 χ d f Φ t z' z|
      ≤ |regularisedPulledBackKernel 2 χ d f Φ t z z'| + |regularisedPulledBackKernel 2 χ d f Φ t z' z| :=
        abs_add_le _ _
    _ ≤ C₁ / d ^ 2 + C₁ / d ^ 2 := add_le_add h1 h2
    _ = 2 * C₁ / d ^ 2 := by ring

/-- Lintegral form of a row bound on a probability space. -/
lemma crz_lint_row {μ : Measure Phase} [IsProbabilityMeasure μ] {G : Phase × Phase → ℝ}
    (hG : Measurable G) {CR : ℝ}
    (hrow : ∀ z : Phase, ∫⁻ z', ‖G (z, z')‖ₑ ∂μ ≤ ENNReal.ofReal CR) :
    ∫⁻ p, ‖G p‖ₑ ∂(μ.prod μ) ≤ ENNReal.ofReal CR := by
  rw [lintegral_prod _ hG.eNorm.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ‖G (x, y)‖ₑ ∂μ ∂μ ≤ ∫⁻ _x, ENNReal.ofReal CR ∂μ := lintegral_mono fun x => hrow x
    _ = ENNReal.ofReal CR := by simp

/-- Lintegral form of a column bound on a probability space, for the swapped argument. -/
lemma crz_lint_col {μ : Measure Phase} [IsProbabilityMeasure μ] {G : Phase × Phase → ℝ}
    (hG : Measurable G) {CR : ℝ}
    (hcol : ∀ z' : Phase, ∫⁻ z, ‖G (z, z')‖ₑ ∂μ ≤ ENNReal.ofReal CR) :
    ∫⁻ p, ‖G p.swap‖ₑ ∂(μ.prod μ) ≤ ENNReal.ofReal CR := by
  have hm : Measurable (fun p : Phase × Phase => ‖G p.swap‖ₑ) := (hG.comp measurable_swap).eNorm
  rw [lintegral_prod (fun p : Phase × Phase => ‖G p.swap‖ₑ) hm.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ‖G (x, y).swap‖ₑ ∂μ ∂μ = ∫⁻ x, ∫⁻ y, ‖G (y, x)‖ₑ ∂μ ∂μ := rfl
    _ ≤ ∫⁻ _x, ENNReal.ofReal CR ∂μ := lintegral_mono fun x => hcol x
    _ = ENNReal.ofReal CR := by simp

lemma crz_int_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) {N : ℝ} (hgb : ∀ x, |g x| ≤ N) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable N (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hgb x)

/-- Generic: `|∫ h g| ≤ M ∫ |g|` when `|h| ≤ M` and `g` is bounded measurable. -/
lemma crz_abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {h g : α → ℝ} (hh : Measurable h) (hg : Measurable g) {M N : ℝ} (hhM : ∀ x, |h x| ≤ M)
    (hgN : ∀ x, |g x| ≤ N) :
    |∫ x, h x * g x ∂μ| ≤ M * ∫ x, |g x| ∂μ := by
  have hgabs : Integrable (fun x => |g x|) μ :=
    crz_int_of_bdd hg.abs (N := N) (fun x => by rw [abs_abs]; exact hgN x)
  have hprod : Integrable (fun x => |h x * g x|) μ :=
    crz_int_of_bdd (hh.mul hg).abs (N := |M| * N) (fun x => by
      simp only [abs_abs, abs_mul]
      exact mul_le_mul ((hhM x).trans (le_abs_self _)) (hgN x) (abs_nonneg _) (abs_nonneg _))
  calc |∫ x, h x * g x ∂μ| ≤ ∫ x, |h x * g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |g x| ∂μ := by
        apply integral_mono hprod (hgabs.const_mul M)
        intro x
        show |h x * g x| ≤ M * |g x|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hhM x) (abs_nonneg _)
    _ = M * ∫ x, |g x| ∂μ := integral_const_mul M _

/-- Measurability of the regularised kernel. -/
lemma crz_reg_meas {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => regularisedPulledBackKernel 2 χ d f Φ t p.1 p.2) := by
  have h1 : Measurable (Function.uncurry (regRawPulledBackKernel χ d f Φ t)) :=
    regRaw_measurable_time hb hΦ hT0 hχ hd ht
  have c1 : Measurable (Function.uncurry (regCentringPulledBackKernel χ d f Φ t)) :=
    regCentring_measurable_time hb hΦ hT0 hχ hd ht
  have e : (fun p : Phase × Phase => regularisedPulledBackKernel 2 χ d f Φ t p.1 p.2) =
      fun p => Function.uncurry (regRawPulledBackKernel χ d f Φ t) p +
        Function.uncurry (regCentringPulledBackKernel χ d f Φ t) p :=
    funext fun p => regularisedPulledBackKernel_eq_regRaw_add_regCentring d t p.1 p.2
  rw [e]
  exact Measurable.add h1 c1

/-- Uniform `L¹` bound for `bSourceKernel` over `μ ⊗ μ`. -/
lemma crz_L1 {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) :
    ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ d : ℝ, 0 < d → ∀ t ∈ softTimeInterval T0,
      ∫ p : Phase × Phase, |SoftGrad.bSourceKernel χ d f Φ t p.1 p.2|
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ K1 := by
  obtain ⟨CR, hCR0, hrc⟩ := M6.m4_Kx_rowcol hb hΦ hT0 hχ
  refine ⟨2 * CR, by positivity, fun d hd t ht => ?_⟩
  haveI := crz_prob hb hT0
  obtain ⟨hrow, hcol⟩ := hrc d hd t ht
  have hG := crz_reg_meas hb hΦ hT0 hχ hd ht
  have hA : ∫⁻ p, ENNReal.ofReal |regularisedPulledBackKernel 2 χ d f Φ t p.1 p.2|
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ ENNReal.ofReal CR := by
    have := crz_lint_row hG hrow
    simpa only [Real.enorm_eq_ofReal_abs] using this
  have hB : ∫⁻ p, ENNReal.ofReal |regularisedPulledBackKernel 2 χ d f Φ t p.2 p.1|
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ ENNReal.ofReal CR := by
    have := crz_lint_col hG hcol
    simp only [Real.enorm_eq_ofReal_abs, Function.comp, Prod.fst_swap, Prod.snd_swap] at this
    exact this
  have hbm := crz_b_meas hb hΦ hT0 hχ hd ht
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => abs_nonneg _)
    (hbm.abs.aestronglyMeasurable)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ p, ENNReal.ofReal |SoftGrad.bSourceKernel χ d f Φ t p.1 p.2|
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ≤ ∫⁻ p, (ENNReal.ofReal |regularisedPulledBackKernel 2 χ d f Φ t p.1 p.2| +
          ENNReal.ofReal |regularisedPulledBackKernel 2 χ d f Φ t p.2 p.1|)
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
        apply lintegral_mono
        intro p
        show ENNReal.ofReal |regularisedPulledBackKernel 2 χ d f Φ t p.1 p.2 +
          regularisedPulledBackKernel 2 χ d f Φ t p.2 p.1| ≤ _
        dsimp only
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ∫⁻ p, ENNReal.ofReal |regularisedPulledBackKernel 2 χ d f Φ t p.1 p.2|
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) +
        ∫⁻ p, ENNReal.ofReal |regularisedPulledBackKernel 2 χ d f Φ t p.2 p.1|
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
        lintegral_add_left (hG.abs.ennreal_ofReal) _
    _ ≤ ENNReal.ofReal CR + ENNReal.ofReal CR := add_le_add hA hB
    _ = ENNReal.ofReal (2 * CR) := by
        rw [← ENNReal.ofReal_add hCR0 hCR0]; ring_nf

/-- Uniform in `d` bound on the `L²` norm of `bSourceKernel` (Tonelli and `rowL2`). -/
lemma crz_sq_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ d : ℝ, 0 < d → d < 1 → ∀ t ∈ softTimeInterval T0,
      ∫ p : Phase × Phase, (SoftGrad.bSourceKernel χ d f Φ t p.1 p.2) ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C2 / d := by
  obtain ⟨Cr, hCr0, hCr⟩ := SoftGrad.rowL2_bSource_fixed_le hb hΦ hT0 hχ
  refine ⟨Cr ^ 2, by positivity, fun d hd hd1 t ht => ?_⟩
  haveI := crz_prob hb hT0
  obtain ⟨M, hM0, hM⟩ := crz_b_bdd hb hΦ hT0 hχ
  have hbm := crz_b_meas hb hΦ hT0 hχ hd ht
  have hint : Integrable (fun p : Phase × Phase => (SoftGrad.bSourceKernel χ d f Φ t p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    crz_int_of_bdd (hbm.pow_const 2) (N := (M / d ^ 2) ^ 2) (fun p => by
      have h := hM d hd hd1.le t ht p.1 p.2
      calc |(SoftGrad.bSourceKernel χ d f Φ t p.1 p.2) ^ 2|
          = (SoftGrad.bSourceKernel χ d f Φ t p.1 p.2) ^ 2 := abs_of_nonneg (sq_nonneg _)
        _ = |SoftGrad.bSourceKernel χ d f Φ t p.1 p.2| ^ 2 := (sq_abs _).symm
        _ ≤ (M / d ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hX : ∀ z : Phase, ∫ z', (SoftGrad.bSourceKernel χ d f Φ t z z') ^ 2
      ∂(vlasovMeasure f 0) ≤ Cr ^ 2 / d := by
    intro z
    have h := hCr d hd hd1 t ht z
    unfold SoftGrad.rowL2 at h
    have hnn : 0 ≤ ∫ z', (SoftGrad.bSourceKernel χ d f Φ t z z') ^ 2 ∂(vlasovMeasure f 0) :=
      integral_nonneg fun _ => sq_nonneg _
    calc ∫ z', (SoftGrad.bSourceKernel χ d f Φ t z z') ^ 2 ∂(vlasovMeasure f 0)
        = Real.sqrt (∫ z', (SoftGrad.bSourceKernel χ d f Φ t z z') ^ 2 ∂(vlasovMeasure f 0)) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ (Cr / Real.sqrt d) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      _ = Cr ^ 2 / d := by rw [div_pow, Real.sq_sqrt hd.le]
  rw [integral_prod _ hint]
  calc ∫ x, ∫ y, (SoftGrad.bSourceKernel χ d f Φ t x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
      ≤ ∫ _x, Cr ^ 2 / d ∂(vlasovMeasure f 0) :=
        integral_mono hint.integral_prod_left (integrable_const _) hX
    _ = Cr ^ 2 / d := by simp

/-- Abbreviations: the symmetrised source kernel, its attraction part, and the centring part. -/
noncomputable def crzB (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (p : Phase × Phase) : ℝ :=
  SoftGrad.bSourceKernel χ d f Φ t p.1 p.2

noncomputable def crzS (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (p : Phase × Phase) : ℝ :=
  crsSym χ d f Φ t p.1 p.2

noncomputable def crzD (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (p : Phase × Phase) : ℝ :=
  regCentringPulledBackKernel χ d f Φ t p.1 p.2 + regCentringPulledBackKernel χ d f Φ t p.2 p.1

lemma crz_split (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (p : Phase × Phase) : crzB χ d f Φ t p = crzS χ d f Φ t p + crzD χ d f Φ t p :=
  crz_decomp d t p.1 p.2

/-- The product difference `b b' - s s'` is uniformly bounded. -/
lemma crz_diff {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) :
    ∃ EC : ℝ, 0 ≤ EC ∧ ∀ d : ℝ, 0 < d → d < 1 → ∀ t ∈ softTimeInterval T0,
      ∀ t' ∈ softTimeInterval T0,
      |(∫ p : Phase × Phase, crzB χ d f Φ t p * crzB χ d f Φ t' p
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) -
        ∫ p : Phase × Phase, crzS χ d f Φ t p * crzS χ d f Φ t' p
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))| ≤ EC := by
  obtain ⟨E0, hE0, hcent⟩ := crz_centring_bound hb hΦ hT0 hχ
  obtain ⟨K1, hK1, hL1⟩ := crz_L1 hb hΦ hT0 hχ
  obtain ⟨M, hM0, hM⟩ := crz_b_bdd hb hΦ hT0 hχ
  refine ⟨2 * E0 * K1 + 2 * E0 * (K1 + 2 * E0), by positivity, fun d hd hd1 t ht t' ht' => ?_⟩
  haveI := crz_prob hb hT0
  have hMd : 0 ≤ M / d ^ 2 := div_nonneg hM0 (sq_nonneg d)
  have mB : ∀ s ∈ softTimeInterval T0, Measurable (crzB χ d f Φ s) :=
    fun s hs => crz_b_meas hb hΦ hT0 hχ hd hs
  have mS : ∀ s ∈ softTimeInterval T0, Measurable (crzS χ d f Φ s) :=
    fun s hs => crz_s_meas hb hΦ hT0 hχ hd hs
  have mD : ∀ s ∈ softTimeInterval T0, Measurable (crzD χ d f Φ s) :=
    fun s hs => crz_D_meas hb hΦ hT0 hχ hd hs
  have bB : ∀ s ∈ softTimeInterval T0, ∀ p, |crzB χ d f Φ s p| ≤ M / d ^ 2 :=
    fun s hs p => hM d hd hd1.le s hs p.1 p.2
  have bD : ∀ s ∈ softTimeInterval T0, ∀ p, |crzD χ d f Φ s p| ≤ 2 * E0 := by
    intro s hs p
    have h1 := hcent d hd s hs p.1 p.2
    have h2 := hcent d hd s hs p.2 p.1
    have h3 := abs_add_le (regCentringPulledBackKernel χ d f Φ s p.1 p.2)
      (regCentringPulledBackKernel χ d f Φ s p.2 p.1)
    show |regCentringPulledBackKernel χ d f Φ s p.1 p.2 + regCentringPulledBackKernel χ d f Φ s p.2 p.1| ≤ _
    linarith
  have bS : ∀ s ∈ softTimeInterval T0, ∀ p, |crzS χ d f Φ s p| ≤ M / d ^ 2 + 2 * E0 := by
    intro s hs p
    have h3 : crzS χ d f Φ s p = crzB χ d f Φ s p - crzD χ d f Φ s p := by
      linarith [crz_split χ d f Φ s p]
    rw [h3]
    linarith [abs_sub (crzB χ d f Φ s p) (crzD χ d f Φ s p), bB s hs p, bD s hs p]
  -- pointwise identity
  have key : ∀ p, crzB χ d f Φ t p * crzB χ d f Φ t' p =
      crzS χ d f Φ t p * crzS χ d f Φ t' p +
        (crzD χ d f Φ t p * crzB χ d f Φ t' p + crzS χ d f Φ t p * crzD χ d f Φ t' p) := by
    intro p
    rw [crz_split χ d f Φ t p, crz_split χ d f Φ t' p]
    ring
  set μμ := (vlasovMeasure f 0).prod (vlasovMeasure f 0) with hμμ
  have iBB : Integrable (fun p => crzB χ d f Φ t p * crzB χ d f Φ t' p) μμ :=
    crz_int_of_bdd ((mB t ht).mul (mB t' ht')) (N := M / d ^ 2 * (M / d ^ 2)) (fun p => by
      show |crzB χ d f Φ t p * crzB χ d f Φ t' p| ≤ _
      rw [abs_mul]
      exact mul_le_mul (bB t ht p) (bB t' ht' p) (abs_nonneg _) hMd)
  have iSS : Integrable (fun p => crzS χ d f Φ t p * crzS χ d f Φ t' p) μμ :=
    crz_int_of_bdd ((mS t ht).mul (mS t' ht')) (N := (M / d ^ 2 + 2 * E0) * (M / d ^ 2 + 2 * E0))
      (fun p => by
        show |crzS χ d f Φ t p * crzS χ d f Φ t' p| ≤ _
        rw [abs_mul]
        exact mul_le_mul (bS t ht p) (bS t' ht' p) (abs_nonneg _) (by positivity))
  have iDB : Integrable (fun p => crzD χ d f Φ t p * crzB χ d f Φ t' p) μμ :=
    crz_int_of_bdd ((mD t ht).mul (mB t' ht')) (N := 2 * E0 * (M / d ^ 2)) (fun p => by
      show |crzD χ d f Φ t p * crzB χ d f Φ t' p| ≤ _
      rw [abs_mul]
      exact mul_le_mul (bD t ht p) (bB t' ht' p) (abs_nonneg _) (by positivity))
  have iSD : Integrable (fun p => crzS χ d f Φ t p * crzD χ d f Φ t' p) μμ :=
    crz_int_of_bdd ((mS t ht).mul (mD t' ht')) (N := (M / d ^ 2 + 2 * E0) * (2 * E0))
      (fun p => by
        show |crzS χ d f Φ t p * crzD χ d f Φ t' p| ≤ _
        rw [abs_mul]
        exact mul_le_mul (bS t ht p) (bD t' ht' p) (abs_nonneg _) (by positivity))
  have hdiff : (∫ p, crzB χ d f Φ t p * crzB χ d f Φ t' p ∂μμ) -
      ∫ p, crzS χ d f Φ t p * crzS χ d f Φ t' p ∂μμ =
      (∫ p, crzD χ d f Φ t p * crzB χ d f Φ t' p ∂μμ) +
        ∫ p, crzS χ d f Φ t p * crzD χ d f Φ t' p ∂μμ := by
    rw [← integral_sub iBB iSS, ← integral_add iDB iSD]
    congr 1
    funext p
    rw [key p]
    ring
  -- first term
  have A1 : |∫ p, crzD χ d f Φ t p * crzB χ d f Φ t' p ∂μμ| ≤ 2 * E0 * K1 := by
    have h1 := crz_abs_integral_mul_le (μ := μμ) (h := crzD χ d f Φ t) (g := crzB χ d f Φ t')
      (mD t ht) (mB t' ht') (M := 2 * E0) (N := M / d ^ 2) (bD t ht) (bB t' ht')
    have h2 : ∫ p, |crzB χ d f Φ t' p| ∂μμ ≤ K1 := hL1 d hd t' ht'
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- L¹ bound of crzS
  have hsabs : ∫ p, |crzS χ d f Φ t p| ∂μμ ≤ K1 + 2 * E0 := by
    have hbint : Integrable (fun p => |crzB χ d f Φ t p|) μμ :=
      crz_int_of_bdd (mB t ht).abs (N := M / d ^ 2) (fun p => by
        show |(|crzB χ d f Φ t p|)| ≤ _
        rw [abs_abs]
        exact bB t ht p)
    have hsint : Integrable (fun p => |crzS χ d f Φ t p|) μμ :=
      crz_int_of_bdd (mS t ht).abs (N := M / d ^ 2 + 2 * E0) (fun p => by
        show |(|crzS χ d f Φ t p|)| ≤ _
        rw [abs_abs]
        exact bS t ht p)
    have hpt : ∀ p, |crzS χ d f Φ t p| ≤ |crzB χ d f Φ t p| + 2 * E0 := by
      intro p
      have h3 : crzS χ d f Φ t p = crzB χ d f Φ t p - crzD χ d f Φ t p := by
        linarith [crz_split χ d f Φ t p]
      rw [h3]
      linarith [abs_sub (crzB χ d f Φ t p) (crzD χ d f Φ t p), bD t ht p]
    calc ∫ p, |crzS χ d f Φ t p| ∂μμ ≤ ∫ p, (|crzB χ d f Φ t p| + 2 * E0) ∂μμ :=
          integral_mono hsint (hbint.add (integrable_const _)) hpt
      _ = (∫ p, |crzB χ d f Φ t p| ∂μμ) + 2 * E0 := by
          rw [integral_add hbint (integrable_const _)]
          simp
      _ ≤ K1 + 2 * E0 := by
          have h2 : ∫ p, |crzB χ d f Φ t p| ∂μμ ≤ K1 := hL1 d hd t ht
          linarith
  -- second term
  have A2 : |∫ p, crzS χ d f Φ t p * crzD χ d f Φ t' p ∂μμ| ≤ 2 * E0 * (K1 + 2 * E0) := by
    have e : (∫ p, crzS χ d f Φ t p * crzD χ d f Φ t' p ∂μμ) =
        ∫ p, crzD χ d f Φ t' p * crzS χ d f Φ t p ∂μμ := by
      congr 1
      funext p
      ring
    have h1 := crz_abs_integral_mul_le (μ := μμ) (h := crzD χ d f Φ t') (g := crzS χ d f Φ t)
      (mD t' ht') (mS t ht) (M := 2 * E0) (N := M / d ^ 2 + 2 * E0) (bD t' ht') (bS t ht)
    rw [e]
    exact h1.trans (mul_le_mul_of_nonneg_left hsabs (by positivity))
  rw [hdiff]
  calc |(∫ p, crzD χ d f Φ t p * crzB χ d f Φ t' p ∂μμ) +
        ∫ p, crzS χ d f Φ t p * crzD χ d f Φ t' p ∂μμ|
      ≤ |∫ p, crzD χ d f Φ t p * crzB χ d f Φ t' p ∂μμ| +
          |∫ p, crzS χ d f Φ t p * crzD χ d f Φ t' p ∂μμ| := abs_add_le _ _
    _ ≤ 2 * E0 * K1 + 2 * E0 * (K1 + 2 * E0) := add_le_add A1 A2


end RieszChaos.ProofsB
