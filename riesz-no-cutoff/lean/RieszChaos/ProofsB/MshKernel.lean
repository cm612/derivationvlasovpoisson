module

public import RieszChaos.Proofs.RegKernelFamily
public import RieszChaos.Estimates.MidDefs
public import RieszChaos.ProofsB.MicLagTri

/-!
# The shell kernel as a difference of regularised kernels (M-task 1, `MshKernel`)

For `r > 0` the shell force is the difference of two regularised forces,
`shellRieszKernel α χ r = regularisedKernel α χ (r/2) - regularisedKernel α χ r`
(the cut-offs `1 - χ(|x|/R)` at the two radii differ by `χ(|x|/r) - χ(2|x|/r)`).
Consequently the shell field, the shell linearised kernel `T_{s,r}` and the
symmetrised shell kernel `b_{s,r}` are differences of the corresponding regularised
objects.  All regularity, centring and bound properties transfer by linearity.

Main results (for a `BaseProfile α T f`, `1 < α < 3`, a smooth cut-off `χ`, `0 < r`,
and `β = shellSymmetrisedKernel α χ r f`):

* `msh_shellRieszKernel_eq_sub`, `msh_shellRieszField_eq_sub`,
  `msh_shellLinearisedKernel_eq_sub`, `msh_shellSymmetrisedKernel_eq_sub`: the identities;
* `msh_shell_separatelyCentred`: separate centring under `vlasovMeasure f t`;
* `msh_shell_bounded`: uniform boundedness on `[0,T+1] × Phase × Phase`;
* `msh_shell_continuousOn`: joint continuity in `(t,z,z')` on `[0,T+1] × Phase × Phase`;
* `msh_shell_differentiableAt`: differentiability in the phase pair;
* `msh_shell_fderiv_continuousOn`, `msh_shell_fderiv_bounded`: joint continuity and
  boundedness of the phase gradient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## Algebraic identities -/

/-- The shell force is the difference of two regularised forces (TeX 831–837). -/
lemma msh_shellRieszKernel_eq_sub (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (x : Pos) :
    shellRieszKernel α χ r x = regularisedKernel α χ (r / 2) x - regularisedKernel α χ r x := by
  rcases le_or_gt r 0 with hr | hr
  · have hr2 : ¬ 0 < r / 2 := not_lt.2 (by linarith)
    simp [shellRieszKernel, regularisedKernel, not_lt.2 hr, hr2]
  · have hr2 : 0 < r / 2 := by linarith
    have hx : ‖x‖ / (r / 2) = 2 * ‖x‖ / r := by
      rw [div_div_eq_mul_div]
      ring
    simp only [shellRieszKernel, regularisedKernel, hr, hr2, hx, ite_true]
    module

/-- Integrability of `y ↦ ρ_t(y) K^R(x - y)` for `R > 0` on a `C²`-profile. -/
lemma msh_integrable_spatialDensity_regKernel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun y : Pos => spatialDensity f t y • regularisedKernel α χ R (x - y))
      (volume : Measure Pos) := by
  have hρI := pr_spatialDensity_integrable h ht
  have h2 : Measurable (fun y : Pos => regularisedKernel α χ R (x - y)) :=
    (pr_regKernel_measurable (α := α) hχ hR).comp (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable
      (fun y : Pos => spatialDensity f t y • regularisedKernel α χ R (x - y))
      (volume : Measure Pos) :=
    hρI.aestronglyMeasurable.smul h2.aestronglyMeasurable
  refine ((hρI.norm).const_mul (R ^ (-α))).mono' hmeas ?_
  refine Filter.Eventually.of_forall fun y => ?_
  calc ‖spatialDensity f t y • regularisedKernel α χ R (x - y)‖
      = ‖spatialDensity f t y‖ * ‖regularisedKernel α χ R (x - y)‖ := norm_smul _ _
    _ ≤ ‖spatialDensity f t y‖ * R ^ (-α) :=
        mul_le_mul_of_nonneg_left (pr_regKernel_bound hα hχ hR _) (norm_nonneg _)
    _ = R ^ (-α) * ‖spatialDensity f t y‖ := mul_comm _ _

/-- The shell field is the difference of two regularised fields (TeX 831–843), for `r > 0`. -/
lemma msh_shellRieszField_eq_sub {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    shellRieszField α χ r f t x =
      regularisedRieszField α χ (r / 2) f t x - regularisedRieszField α χ r f t x := by
  have hr2 : 0 < r / 2 := by linarith
  unfold shellRieszField regularisedRieszField
  rw [← integral_sub (msh_integrable_spatialDensity_regKernel h hα hχ hr2 ht x)
    (msh_integrable_spatialDensity_regKernel h hα hχ hr ht x)]
  congr 1
  funext y
  rw [msh_shellRieszKernel_eq_sub, smul_sub]

/-- The shell linearised kernel is the difference of the regularised linearised kernels. -/
lemma msh_shellLinearisedKernel_eq_sub {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z z' : Phase) :
    shellLinearisedKernel α χ r f t z z' =
      regularisedLinearisedKernel α χ (r / 2) f t z z' -
        regularisedLinearisedKernel α χ r f t z z' := by
  unfold shellLinearisedKernel regularisedLinearisedKernel regularisedForceKernel
  simp only [msh_shellRieszField_eq_sub h hα hχ hr ht, msh_shellRieszKernel_eq_sub]
  simp only [inner_sub_right]
  ring

/-- The symmetrised shell kernel is the difference of the symmetrised regularised kernels. -/
lemma msh_shellSymmetrisedKernel_eq_sub {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z z' : Phase) :
    shellSymmetrisedKernel α χ r f t z z' =
      bKernel (regularisedLinearisedKernel α χ (r / 2) f) t z z' -
        bKernel (regularisedLinearisedKernel α χ r f) t z z' := by
  unfold shellSymmetrisedKernel bKernel symmetrisedKernel transposedKernel
  simp only [msh_shellLinearisedKernel_eq_sub h hα hχ hr ht]
  ring

/-- The regularised linearised kernel is the physical kernel `rkPhys` of the pair. -/
lemma msh_regularisedLinearisedKernel_eq_rkPhys (α : ℝ) (χ : ℝ → ℝ) (R : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (z z' : Phase) :
    regularisedLinearisedKernel α χ R f t z z' = rkPhys α χ R f t (z, z') :=
  rfl

/-- The symmetrised shell kernel as a combination of `rkPhys` at the two radii. -/
lemma msh_shellSymmetrisedKernel_eq_rkPhys {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z z' : Phase) :
    shellSymmetrisedKernel α χ r f t z z' =
      (rkPhys α χ (r / 2) f t (z, z') + rkPhys α χ (r / 2) f t (z', z)) -
        (rkPhys α χ r f t (z, z') + rkPhys α χ r f t (z', z)) := by
  rw [msh_shellSymmetrisedKernel_eq_sub h hα hχ hr ht]
  simp only [bKernel, symmetrisedKernel, transposedKernel, msh_regularisedLinearisedKernel_eq_rkPhys]

/-! ## Regularity of the shell kernel -/

/-- Finiteness of the density measure of a `C²`-profile. -/
lemma msh_vlasovMeasure_finite {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) : IsFiniteMeasure (vlasovMeasure f t) := by
  unfold vlasovMeasure
  exact isFiniteMeasure_withDensity_ofReal (h.classical.integrable t ht).hasFiniteIntegral

/-- Joint continuity of `rkPhys` on `[0,T+1] × Phase²`, sliced at a fixed time. -/
lemma msh_rkPhys_continuous_slice {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun p : Phase × Phase => rkPhys α χ R f t p) := by
  have hc : ContinuousOn (fun p : Phase × Phase => rkPhys α χ R f t p) univ :=
    (rk_rkPhys_continuousOn hα hbase hχ hR).comp
      (f := fun p : Phase × Phase => ((t, p) : ℝ × (Phase × Phase))) (s := univ)
      (continuous_const.prodMk continuous_id).continuousOn (fun p _ => ⟨ht, mem_univ _⟩)
  exact continuousOn_univ.mp hc

/-- The bound `|rkPhys| ≤ C` uniform on `[0,T+1]`. -/
lemma msh_rkPhys_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ p : Phase × Phase,
      |rkPhys α χ R f t p| ≤ C := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := hbase.score_boundedLipschitz.bounded
  refine ⟨Cψ * (2 * R ^ (-α)), mul_nonneg hCψ0 (by positivity), fun t ht p => ?_⟩
  unfold rkPhys
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hCψ t ht p.1) (rk_rkG_norm_le hα hbase hχ hR ht p)
    (norm_nonneg _) hCψ0

/-- Uniform boundedness of the symmetrised shell kernel on `[0,T+1] × Phase²`. -/
lemma msh_shell_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      |shellSymmetrisedKernel α χ r f t z z'| ≤ C := by
  obtain ⟨C1, hC1, hb1⟩ := msh_rkPhys_bound hα hbase hχ (half_pos hr)
  obtain ⟨C2, hC2, hb2⟩ := msh_rkPhys_bound hα hbase hχ hr
  refine ⟨2 * C1 + 2 * C2, by positivity, fun t ht z z' => ?_⟩
  rw [msh_shellSymmetrisedKernel_eq_rkPhys hbase.toC2 hα hχ hr ht]
  have h1 := abs_le.1 (hb1 t ht (z, z'))
  have h2 := abs_le.1 (hb1 t ht (z', z))
  have h3 := abs_le.1 (hb2 t ht (z, z'))
  have h4 := abs_le.1 (hb2 t ht (z', z))
  rw [abs_le]
  constructor <;> linarith

/-- Joint continuity of the symmetrised shell kernel in `(t,z,z')` on `[0,T+1] × Phase²`. -/
lemma msh_shell_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun w : ℝ × Phase × Phase =>
        shellSymmetrisedKernel α χ r f w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hR1 : 0 < r / 2 := half_pos hr
  have hA := rk_rkPhys_continuousOn hα hbase hχ hR1
  have hB := rk_rkPhys_continuousOn hα hbase hχ hr
  have hsw : Continuous (fun w : ℝ × (Phase × Phase) => ((w.1, (w.2.2, w.2.1)) :
      ℝ × (Phase × Phase))) := by fun_prop
  have hid : Continuous (fun w : ℝ × (Phase × Phase) => w) := continuous_id
  have hmap : MapsTo (fun w : ℝ × (Phase × Phase) => ((w.1, (w.2.2, w.2.1)) :
      ℝ × (Phase × Phase))) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    fun w hw => ⟨hw.1, mem_univ _⟩
  have hA' := hA.comp hsw.continuousOn hmap
  have hB' := hB.comp hsw.continuousOn hmap
  have hcomb := ((hA.comp hid.continuousOn (fun w hw => hw)).add hA').sub
    ((hB.comp hid.continuousOn (fun w hw => hw)).add hB')
  refine hcomb.congr fun w hw => ?_
  exact msh_shellSymmetrisedKernel_eq_rkPhys hbase.toC2 hα hχ hr hw.1 w.2.1 w.2.2

/-- Separate centring of the symmetrised shell kernel under `vlasovMeasure f t`. -/
lemma msh_shell_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (shellSymmetrisedKernel α χ r f t) := by
  have := msh_vlasovMeasure_finite hbase.toC2 ht
  have hR1 : 0 < r / 2 := half_pos hr
  -- one-variable centring of the regularised linearised kernels at both radii
  have c1 := regularisedLinearisedKernel_separatelyCentred_proof hbase.toC2 hα hχ hR1 ht
  have c2 := regularisedLinearisedKernel_separatelyCentred_proof hbase.toC2 hα hχ hr ht
  -- integrability of every slice of a bounded continuous kernel
  have hint : ∀ (R : ℝ), 0 < R → ∀ z : Phase,
      Integrable (fun z' : Phase => rkPhys α χ R f t (z, z')) (vlasovMeasure f t) ∧
      Integrable (fun z' : Phase => rkPhys α χ R f t (z', z)) (vlasovMeasure f t) := by
    intro R hR z
    obtain ⟨C, _, hC⟩ := msh_rkPhys_bound hα hbase hχ hR
    have hcont := msh_rkPhys_continuous_slice hα hbase hχ hR ht
    have hc1 : Continuous (fun z' : Phase => rkPhys α χ R f t (z, z')) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun z' : Phase => rkPhys α χ R f t (z', z)) :=
      hcont.comp (continuous_id.prodMk continuous_const)
    exact ⟨(integrable_const C).mono' hc1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z' => hC t ht _),
      (integrable_const C).mono' hc2.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z' => hC t ht _)⟩
  refine ⟨fun z => ?_, fun y => ?_⟩
  · have i1 := (hint (r / 2) hR1 z).1
    have i2 := (hint (r / 2) hR1 z).2
    have j1 := (hint r hr z).1
    have j2 := (hint r hr z).2
    have e1 : ∫ z', rkPhys α χ (r / 2) f t (z, z') ∂(vlasovMeasure f t) = 0 := c1.1 z
    have e2 : ∫ z', rkPhys α χ (r / 2) f t (z', z) ∂(vlasovMeasure f t) = 0 := c1.2 z
    have e3 : ∫ z', rkPhys α χ r f t (z, z') ∂(vlasovMeasure f t) = 0 := c2.1 z
    have e4 : ∫ z', rkPhys α χ r f t (z', z) ∂(vlasovMeasure f t) = 0 := c2.2 z
    simp only [msh_shellSymmetrisedKernel_eq_rkPhys hbase.toC2 hα hχ hr ht]
    have k1 : Integrable (fun z' => rkPhys α χ (r / 2) f t (z, z') +
        rkPhys α χ (r / 2) f t (z', z)) (vlasovMeasure f t) := i1.add i2
    have k2 : Integrable (fun z' => rkPhys α χ r f t (z, z') +
        rkPhys α χ r f t (z', z)) (vlasovMeasure f t) := j1.add j2
    rw [integral_sub k1 k2, integral_add i1 i2, integral_add j1 j2, e1, e2, e3, e4]
    ring
  · have i1 := (hint (r / 2) hR1 y).1
    have i2 := (hint (r / 2) hR1 y).2
    have j1 := (hint r hr y).1
    have j2 := (hint r hr y).2
    have e1 : ∫ z, rkPhys α χ (r / 2) f t (z, y) ∂(vlasovMeasure f t) = 0 := c1.2 y
    have e2 : ∫ z, rkPhys α χ (r / 2) f t (y, z) ∂(vlasovMeasure f t) = 0 := c1.1 y
    have e3 : ∫ z, rkPhys α χ r f t (z, y) ∂(vlasovMeasure f t) = 0 := c2.2 y
    have e4 : ∫ z, rkPhys α χ r f t (y, z) ∂(vlasovMeasure f t) = 0 := c2.1 y
    simp only [msh_shellSymmetrisedKernel_eq_rkPhys hbase.toC2 hα hχ hr ht]
    have k1 : Integrable (fun z => rkPhys α χ (r / 2) f t (z, y) +
        rkPhys α χ (r / 2) f t (y, z)) (vlasovMeasure f t) := i2.add i1
    have k2 : Integrable (fun z => rkPhys α χ r f t (z, y) +
        rkPhys α χ r f t (y, z)) (vlasovMeasure f t) := j2.add j1
    rw [integral_sub k1 k2, integral_add i2 i1, integral_add j2 j1, e1, e2, e3, e4]
    ring

/-- Differentiability of the symmetrised shell kernel in the phase pair. -/
lemma msh_shell_differentiableAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Phase × Phase) :
    DifferentiableAt ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) w := by
  have hR1 : 0 < r / 2 := half_pos hr
  have hC2 : ContDiff ℝ 2 (f t) := hbase.toC2.contDiff_two t ht
  have hpos : ∀ x : Phase, 0 < f t x := fun x => hbase.positive t ht x
  have hd : ∀ R : ℝ, 0 < R → ∀ p : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => rkPhys α χ R f t q) p := fun R hR p =>
    (rk_rkPhys_hasFDerivAt hα hbase hχ hR ht hC2 hpos p).differentiableAt
  have hsw : ∀ p : Phase × Phase, DifferentiableAt ℝ (fun q : Phase × Phase => (q.2, q.1)) p :=
    fun p => by fun_prop
  have hfun : (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) =
      fun q : Phase × Phase => (rkPhys α χ (r / 2) f t q + rkPhys α χ (r / 2) f t (q.2, q.1)) -
        (rkPhys α χ r f t q + rkPhys α χ r f t (q.2, q.1)) :=
    funext fun q => msh_shellSymmetrisedKernel_eq_rkPhys hbase.toC2 hα hχ hr ht q.1 q.2
  rw [hfun]
  exact (((hd (r / 2) hR1 w).add ((hd (r / 2) hR1 (w.2, w.1)).comp w (hsw w))).sub
    ((hd r hr w).add ((hd r hr (w.2, w.1)).comp w (hsw w))))

/-- The swap `(a,b) ↦ (b,a)` as a continuous linear map. -/
noncomputable def mshSwap : (Phase × Phase) →L[ℝ] (Phase × Phase) :=
  (ContinuousLinearMap.snd ℝ Phase Phase).prod (ContinuousLinearMap.fst ℝ Phase Phase)

lemma mshSwap_apply (p : Phase × Phase) : mshSwap p = (p.2, p.1) := rfl

/-- Phase derivative of the symmetrised shell kernel, as an explicit operator. -/
noncomputable def mshShellDg (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (p : Phase × Phase) : (Phase × Phase) →L[ℝ] ℝ :=
  (rkDg α χ (r / 2) f t p + (rkDg α χ (r / 2) f t (p.2, p.1)).comp mshSwap) -
    (rkDg α χ r f t p + (rkDg α χ r f t (p.2, p.1)).comp mshSwap)

/-- The derivative of the symmetrised shell kernel in the phase pair. -/
lemma msh_shell_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (p : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2)
      (mshShellDg α χ r f t p) p := by
  have hR1 : 0 < r / 2 := half_pos hr
  have hC2 : ContDiff ℝ 2 (f t) := hbase.toC2.contDiff_two t ht
  have hpos : ∀ x : Phase, 0 < f t x := fun x => hbase.positive t ht x
  have hdir : ∀ R : ℝ, 0 < R → HasFDerivAt (fun q : Phase × Phase => rkPhys α χ R f t q)
      (rkDg α χ R f t p) p := fun R hR =>
    rk_rkPhys_hasFDerivAt hα hbase hχ hR ht hC2 hpos p
  have hdirS : ∀ R : ℝ, 0 < R → HasFDerivAt (fun q : Phase × Phase => rkPhys α χ R f t (q.2, q.1))
      ((rkDg α χ R f t (p.2, p.1)).comp mshSwap) p := fun R hR =>
    by
      have h1 : HasFDerivAt (fun y : Phase × Phase => rkPhys α χ R f t y)
          (rkDg α χ R f t (p.2, p.1)) (mshSwap p) := by
        rw [mshSwap_apply]
        exact rk_rkPhys_hasFDerivAt hα hbase hχ hR ht hC2 hpos (p.2, p.1)
      exact HasFDerivAt.comp p h1 mshSwap.hasFDerivAt
  have hfun : (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) =
      fun q : Phase × Phase => (rkPhys α χ (r / 2) f t q + rkPhys α χ (r / 2) f t (q.2, q.1)) -
        (rkPhys α χ r f t q + rkPhys α χ r f t (q.2, q.1)) :=
    funext fun q => msh_shellSymmetrisedKernel_eq_rkPhys hbase.toC2 hα hχ hr ht q.1 q.2
  rw [hfun]
  exact ((hdir (r / 2) hR1).add (hdirS (r / 2) hR1)).sub ((hdir r hr).add (hdirS r hr))

/-- Joint continuity of the phase derivative of the symmetrised shell kernel. -/
lemma msh_shell_fderiv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hR1 : 0 < r / 2 := half_pos hr
  set S := profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)) with hS
  have hM : Continuous (fun P : ℝ × (Phase × Phase) => ((P.1, mshSwap P.2) :
      ℝ × (Phase × Phase))) := by
    fun_prop
  have hMaps : MapsTo (fun P : ℝ × (Phase × Phase) => ((P.1, mshSwap P.2) :
      ℝ × (Phase × Phase))) S S := fun P hP => ⟨hP.1, mem_univ _⟩
  have hC1 := rk_rkDg_clm_continuousOn hα hbase hχ hR1
  have hC2 := rk_rkDg_clm_continuousOn hα hbase hχ hr
  have hC1s := hC1.comp hM.continuousOn hMaps
  have hC2s := hC2.comp hM.continuousOn hMaps
  have hcont : ContinuousOn (fun P : ℝ × (Phase × Phase) => mshShellDg α χ r f P.1 P.2) S := by
    unfold mshShellDg
    refine ((hC1.add (hC1s.clm_comp continuousOn_const)).sub
      (hC2.add (hC2s.clm_comp continuousOn_const)))
  refine hcont.congr fun w hw => ?_
  exact (msh_shell_hasFDerivAt hα hbase hχ hr hw.1 w.2).fderiv

/-- Uniform boundedness of the phase gradient of the symmetrised shell kernel. -/
lemma msh_shell_fderiv_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) p‖ ≤ C := by
  obtain ⟨C1, hC1, hb1⟩ := rk_rkDg_norm_le hα hbase hχ (half_pos hr)
  obtain ⟨C2, hC2, hb2⟩ := rk_rkDg_norm_le hα hbase hχ hr
  refine ⟨2 * C1 * (1 + ‖mshSwap‖) + 2 * C2 * (1 + ‖mshSwap‖), by positivity, fun t ht p => ?_⟩
  have hd : fderiv ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) p =
      mshShellDg α χ r f t p :=
    (msh_shell_hasFDerivAt hα hbase hχ hr ht p).fderiv
  rw [hd]
  unfold mshShellDg
  have e1 := hb1 t ht p
  have e2 := hb1 t ht (p.2, p.1)
  have e3 := hb2 t ht p
  have e4 := hb2 t ht (p.2, p.1)
  have s1 : ‖(rkDg α χ (r / 2) f t (p.2, p.1)).comp mshSwap‖ ≤ C1 * ‖mshSwap‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))
  have s2 : ‖(rkDg α χ r f t (p.2, p.1)).comp mshSwap‖ ≤ C2 * ‖mshSwap‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right e4 (norm_nonneg _))
  have hnn : 0 ≤ ‖mshSwap‖ := norm_nonneg _
  calc _ ≤ ‖rkDg α χ (r / 2) f t p + (rkDg α χ (r / 2) f t (p.2, p.1)).comp mshSwap‖ +
        ‖rkDg α χ r f t p + (rkDg α χ r f t (p.2, p.1)).comp mshSwap‖ := norm_sub_le _ _
    _ ≤ (‖rkDg α χ (r / 2) f t p‖ + ‖(rkDg α χ (r / 2) f t (p.2, p.1)).comp mshSwap‖) +
        (‖rkDg α χ r f t p‖ + ‖(rkDg α χ r f t (p.2, p.1)).comp mshSwap‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ 2 * C1 * (1 + ‖mshSwap‖) + 2 * C2 * (1 + ‖mshSwap‖) := by
          nlinarith [e1, e3, s1, s2]

end RieszChaos.ProofsB
