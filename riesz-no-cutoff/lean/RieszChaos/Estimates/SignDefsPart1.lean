module

public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.IndependentFlowSupport
public import RieszChaos.Infra.Asymptotics
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Cancellation between disjoint predicted pairs (`lem:sign`)

This module formalises Lemma 9 (`lem:sign`, `eq:sign`) of
`Coulomb-subcritical-rev1.tex`, TeX 1707–1724, using the explicit predicted
paths of Section 4 (TeX 1290–1326): the regularised force `Q_l` of
`eq:curl`, independent Vlasov characteristics, the explicit time-integral
updates `eq:update`, and the recursive background and tested-particle
updates.  The old underspecified `PredictionData` structure (and its
`Classical.choice`-based existence node) is replaced by these definitions;
initial value, measurability and omission are proved below.

Blocks are pairs or triples of `Fin N` labels with pairwise-disjoint index
sets.  A triple multiplier depends only on its two indicated initial marks
and satisfies the pointwise `StarBound` `|Θ_ik| ≲_* S_ik`.  The final constant
is uniform over the time `s` and all offsets `u_e ∈ [0,h]`; the exponent `r`
is the block count and `r'` the number of triples.  Integrability of the
product is an explicit conclusion.  The block families and the estimate are
indexed by a threshold `n₀ ≥ 3` and `N ≥ n₀`, because no block of size at
least two exists at `N = 0, 1`; non-vacuity of fixed block-count families
for all large thresholds is proved.

The analytic estimate `lemma_sign` itself (TeX 1726–1819) is left as the
explicit remaining proof gap; all structural definitions and the initial,
measurability, omission and inhabitance results are proved in full.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos


/-! ## Exact scale sequences -/

/-- `h = N^{-x}` from a row of `eq:scales`. -/
noncomputable def signH (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.h N
/-- `R_* = N^{-z_*}`. -/
noncomputable def signRstar (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.Rstar N
/-- The coarse prediction radius `b`. -/
noncomputable def signB (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.b N
/-- The fine prediction radius `b'`. -/
noncomputable def signBPrime (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.bPrime N
/-- The switch length `m`. -/
noncomputable def signm (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.m N
/-- The inner force cutoff `a`. -/
noncomputable def signA (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.a N
/-- The velocity cutoff `w`. -/
noncomputable def signW (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.w N
/-- The switch weight `M = mb²`. -/
noncomputable def signM (row : ScalesRow) (N : ℕ) : ℝ :=
  signm row N * signB row N ^ 2

/-- The two rows printed in `eq:scales` are the allowed prediction scales. -/
def IsSignScaleRow (row : ScalesRow) : Prop :=
  row = scalesRowSubcritical ∨ row = scalesRowCoulomb

/-- Non-vacuity of the scale-row predicate. -/
theorem exists_isSignScaleRow : ∃ row : ScalesRow, IsSignScaleRow row :=
  ⟨scalesRowSubcritical, Or.inl rfl⟩

/-- The force `q(Y) = K(Y)(χ(|Y|/R_*)-χ(|Y|/a))` of Section 4. -/
noncomputable def predictionForce (α : ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Y : Pos) : Pos :=
  (χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) • rieszKernel α Y

/-! ## The switch ellipsoid and indicator `S_ik` -/

/-- `p = 1/(1-d)`. -/
noncomputable def predictionP (row : ScalesRow) : ℝ := 1 / (1 - (row.d : ℝ))

/-- `θ_l = (l/h)^{1/(1+p)}`. -/
noncomputable def predictionTheta (row : ScalesRow) (N : ℕ) (lval : ℝ) : ℝ :=
  (lval / signH row N) ^ (1 / (1 + predictionP row))

/-- `ρ_l(W) = ((θ_l²+|W|²)/(1+|W|²))^{1/2}`. -/
noncomputable def predictionRho (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (W : Pos) : ℝ :=
  Real.sqrt ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2))

/-- `B_l(W) = l ρ_l(W)^{-p}`. -/
noncomputable def predictionRadius (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (W : Pos) : ℝ :=
  lval * predictionRho row N lval W ^ (-predictionP row)

/-- The quadratic whose minimum defines the switch ellipsoid. -/
noncomputable def switchQuadratic (row : ScalesRow) (N : ℕ)
    (Y W : Pos) (τ : ℝ) : ℝ :=
  ‖Y + τ • W‖ ^ 2 / predictionRadius row N (signB row N) W ^ 2 +
    τ ^ 2 / signm row N ^ 2

/-- The minimiser `-Y·W/(|W|²+B²/m²)` given at TeX 1505–1506. -/
noncomputable def switchMinimizer (row : ScalesRow) (N : ℕ) (Y W : Pos) : ℝ :=
  -⟪Y, W⟫_ℝ /
    (‖W‖ ^ 2 + predictionRadius row N (signB row N) W ^ 2 / signm row N ^ 2)

/-- The ellipsoid minimum, evaluated at the explicit minimiser. -/
noncomputable def switchMinimum (row : ScalesRow) (N : ℕ) (Y W : Pos) : ℝ :=
  switchQuadratic row N Y W (switchMinimizer row N Y W)

/-- The switch cutoff `C_ik`, using the initial relative marks. -/
noncomputable def switchC (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (zi zk : Phase) : ℝ :=
  χ ((1 / 4 : ℝ) * switchMinimum row N
    (position zi - position zk) (velocity zi - velocity zk))

/-- The support indicator `S_ik` (one when the ellipsoid minimum is at most
`8`, zero otherwise). -/
noncomputable def switchS (row : ScalesRow) (N : ℕ) (zi zk : Phase) : ℝ :=
  if switchMinimum row N (position zi - position zk) (velocity zi - velocity zk) ≤ 8
  then 1 else 0

/-- The pointwise multiplier hypothesis `|Θ_ik| ≲_* S_ik`, with one
eventual constant family uniform in `N` and in the two marks.  Applications
must first cut off the velocities to `|v_i|, |v_k| ≤ N^η`, as required by the
switch derivative estimate at TeX 1508–1514. -/
def MultiplierStarBound (Θ S : (N : ℕ) → Phase → Phase → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ zi zk : Phase,
    |Θ N zi zk| ≤ C * (N : ℝ) ^ η * S N zi zk

noncomputable def smoothExtend (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then χ 0 else χ r

lemma smoothExtend_eq_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : r < 1) :
    smoothExtend χ r = 1 := by
  unfold smoothExtend
  split_ifs with h
  · exact hχ.eq_one 0 le_rfl (by norm_num)
  · have h0 : 0 < r := lt_of_not_ge h
    exact hχ.eq_one r h0.le hr.le

lemma smoothExtend_eq_chi {χ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    smoothExtend χ r = χ r := by
  simp [smoothExtend, not_le.mpr hr]

lemma smoothExtend_eq_chi_of_nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ}
    (hr : 0 ≤ r) : smoothExtend χ r = χ r := by
  rcases lt_or_eq_of_le hr with h | rfl
  · exact smoothExtend_eq_chi h
  · simp only [smoothExtend, le_refl, ↓reduceIte]

lemma contDiff_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothExtend χ) := by
  apply contDiff_of_contDiffOn_union_of_isOpen (s := Set.Iio 1) (t := Set.Ioi 0)
  · refine (contDiffOn_const (c := (1 : ℝ))).congr (f₁ := smoothExtend χ) (fun r hr => ?_)
    rw [smoothExtend_eq_one hχ hr]
  · exact hχ.contDiffOn.mono Set.Ioi_subset_Ici_self |>.congr (fun r hr => by
      rw [smoothExtend_eq_chi hr])
  · ext r
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge r 1 with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_lt_of_le zero_lt_one h)
  · exact isOpen_Iio
  · exact isOpen_Ioi

noncomputable def crossPos (u v : Pos) : Pos :=
  WithLp.toLp 2 ((WithLp.equiv 2 (Fin 3 → ℝ)) u ⨯₃ (WithLp.equiv 2 (Fin 3 → ℝ)) v)

lemma crossPos_apply (u v : Pos) (i : Fin 3) :
    (crossPos u v : Fin 3 → ℝ) i =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] i := by
  rfl

lemma contDiff_crossPos : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => crossPos p.1 p.2) := by
  rw [contDiff_piLp]
  intro i
  rw [show (fun p : Pos × Pos => (crossPos p.1 p.2 : Fin 3 → ℝ) i) =
      fun p : Pos × Pos => ![p.1 1 * p.2 2 - p.1 2 * p.2 1,
        p.1 2 * p.2 0 - p.1 0 * p.2 2, p.1 0 * p.2 1 - p.1 1 * p.2 0] i by
    funext p; exact crossPos_apply p.1 p.2 i]
  fin_cases i <;> simp <;> fun_prop

noncomputable def sureBasis (i : Fin 3) : Pos := EuclideanSpace.single i (1 : ℝ)

noncomputable def curlSecond (G : Pos × Pos → Pos) (p : Pos × Pos) : Pos :=
  let DG := fderiv ℝ G p
  let e : Fin 3 → Pos × Pos := fun i => ((0 : Pos), sureBasis i)
  WithLp.toLp 2 ![
    DG (e 1) 2 - DG (e 2) 1,
    DG (e 2) 0 - DG (e 0) 2,
    DG (e 0) 1 - DG (e 1) 0
  ]

lemma contDiffAt_rieszKernel (α : ℝ) {x : Pos} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rieszKernel α) x := by
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖) x :=
    contDiffAt_norm ℝ hx
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖ ^ (-(1 + α))) x :=
    hnorm.rpow_const_of_ne (p := -(1 + α)) (norm_ne_zero_iff.mpr hx)
  have hmul : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => (‖y‖ ^ (-(1 + α))) • y) x :=
    hpow.smul contDiffAt_id
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact rieszKernel_of_ne_zero α hy

lemma predictionTheta_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) :
    0 < predictionTheta row N lval := by
  unfold predictionTheta
  exact Real.rpow_pos_of_pos (div_pos hl (lengthScale_pos row.h hN)) _

lemma predictionRho_pos (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos)
    (hθ : 0 < predictionTheta row N lval) :
    0 < predictionRho row N lval W := by
  unfold predictionRho
  apply Real.sqrt_pos.mpr
  apply div_pos <;> positivity

lemma predictionRadius_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (W : Pos) :
    0 < predictionRadius row N lval W := by
  unfold predictionRadius
  exact mul_pos hl (Real.rpow_pos_of_pos
    (predictionRho_pos row N lval W (predictionTheta_pos row hN hl)) _)

lemma contDiff_predictionRho (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (hθ : 0 < predictionTheta row N lval) :
    ContDiff ℝ (⊤ : ℕ∞) (predictionRho row N lval) := by
  unfold predictionRho
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞)))
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => 1 + ‖W‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞)))
  have hden_ne : ∀ W : Pos, 1 + ‖W‖ ^ 2 ≠ 0 := by intro W; positivity
  have hratio : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Pos => (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2)) :=
    hnum.div hden hden_ne
  have hratio_ne : ∀ W : Pos,
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) ≠ 0 := by
    intro W; positivity
  exact hratio.sqrt hratio_ne

lemma contDiff_predictionRadius (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (hθ : 0 < predictionTheta row N lval) :
    ContDiff ℝ (⊤ : ℕ∞) (predictionRadius row N lval) := by
  unfold predictionRadius
  have hrho := contDiff_predictionRho row N lval hθ
  have hne : ∀ W : Pos, predictionRho row N lval W ≠ 0 := fun W =>
    (predictionRho_pos row N lval W hθ).ne'
  exact contDiff_const.mul (hrho.rpow_const_of_ne (p := -(predictionP row)) hne)

noncomputable def predictionQField (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (p : Pos × Pos) : Pos :=
  (1 - smoothExtend χ (‖p.1‖ / predictionRadius row N lval p.2)) •
    crossPos (rieszKernel α p.1) p.2

lemma contDiff_predictionQField {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) :
    ContDiff ℝ (⊤ : ℕ∞) (predictionQField α χ row N lval) := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB : ContDiff ℝ (⊤ : ℕ∞) (predictionRadius row N lval) :=
    contDiff_predictionRadius row N lval hθ
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (smoothExtend χ) := contDiff_smoothExtend hχ
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hY : p.1 = 0
  · -- neighborhood where field is zero
    have hpos : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
    have hcontB : ContinuousAt (fun q : Pos × Pos => predictionRadius row N lval q.2) p :=
      (hB.continuous.continuousAt).comp (continuous_snd.continuousAt)
    have hmemB : predictionRadius row N lval p.2 ∈ Set.Ioi (predictionRadius row N lval p.2 / 2) := by
      rw [Set.mem_Ioi]; linarith [hpos]
    have hevB : ∀ᶠ q : Pos × Pos in 𝓝 p,
        predictionRadius row N lval q.2 ∈ Set.Ioi (predictionRadius row N lval p.2 / 2) :=
      hcontB.eventually_mem (isOpen_Ioi.mem_nhds hmemB)
    have hcontN : ContinuousAt (fun q : Pos × Pos => ‖q.1‖) p :=
      (continuous_norm.comp continuous_fst).continuousAt
    have hmemN : ‖p.1‖ ∈ Set.Iio (predictionRadius row N lval p.2 / 2) := by
      rw [Set.mem_Iio, hY, norm_zero]; linarith [hpos]
    have hevN : ∀ᶠ q : Pos × Pos in 𝓝 p,
        ‖q.1‖ ∈ Set.Iio (predictionRadius row N lval p.2 / 2) :=
      hcontN.eventually_mem (isOpen_Iio.mem_nhds hmemN)
    have heq : predictionQField α χ row N lval =ᶠ[𝓝 p] (fun _ : Pos × Pos => (0 : Pos)) := by
      filter_upwards [hevB, hevN] with q hqB hqN
      have hNlt : ‖q.1‖ < predictionRadius row N lval q.2 :=
        lt_of_lt_of_le hqN hqB.le
      have hden : 0 < predictionRadius row N lval q.2 := lt_of_lt_of_le (half_pos hpos) hqB.le
      have hratio : ‖q.1‖ / predictionRadius row N lval q.2 < 1 := by
        rw [div_lt_one hden]; exact hNlt
      simp only [predictionQField, smoothExtend_eq_one hχ hratio, sub_self, zero_smul]
    exact (contDiff_const (c := (0 : Pos))).contDiffAt.congr_of_eventuallyEq heq
  · have hK : ContDiffAt ℝ (⊤ : ℕ∞) (rieszKernel α) p.1 := contDiffAt_rieszKernel α hY
    have hNorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => ‖q.1‖) p :=
      contDiffAt_fst.norm ℝ hY
    have hB_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => predictionRadius row N lval q.2) p :=
      hB.contDiffAt.comp p contDiffAt_snd
    have hratio : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Pos × Pos => ‖q.1‖ / predictionRadius row N lval q.2) p :=
      hNorm.div hB_at (predictionRadius_pos row hN hl p.2).ne'
    have hcut : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Pos × Pos => 1 - smoothExtend χ (‖q.1‖ / predictionRadius row N lval q.2)) p :=
      contDiffAt_const.sub (hχs.contDiffAt.comp p hratio)
    have hKr : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => rieszKernel α q.1) p :=
      hK.comp p contDiffAt_fst
    have hpair : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Pos × Pos => (rieszKernel α q.1, q.2)) p := hKr.prodMk contDiffAt_snd
    have hcross : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Pos × Pos => crossPos (rieszKernel α q.1) q.2) p := by
      have hcomp := ContDiffAt.comp
        (g := fun q : Pos × Pos => crossPos q.1 q.2)
        (f := fun q : Pos × Pos => (rieszKernel α q.1, q.2)) p
        (contDiff_crossPos.contDiffAt (x := (rieszKernel α p.1, p.2))) hpair
      simpa [Function.comp_def] using hcomp
    exact hcut.smul hcross





lemma continuous_component_eval {G : Pos × Pos → Pos} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (v : Pos × Pos) (k : Fin 3) :
    Continuous (fun p : Pos × Pos => ((fderiv ℝ G p) v) k) := by
  have hdf : Continuous (fun p : Pos × Pos => fderiv ℝ G p) :=
    hG.continuous_fderiv (by simp)
  have h1 : Continuous (fun p : Pos × Pos => (fderiv ℝ G p) v) :=
    hdf.clm_apply continuous_const
  have h2 : Continuous (fun z : Pos => z k) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
  exact h2.comp h1

lemma continuous_curlSecond {G : Pos × Pos → Pos} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    Continuous (curlSecond G) := by
  have hcomp : Continuous (fun p : Pos × Pos =>
      ((curlSecond G p : Pos) : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    have h0 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 0)) 0) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 0) 0
    have h1 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 0)) 1) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 0) 1
    have h2 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 0)) 2) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 0) 2
    have h10 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 1)) 0) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 1) 0
    have h11 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 1)) 1) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 1) 1
    have h12 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 1)) 2) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 1) 2
    have h20 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 2)) 0) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 2) 0
    have h21 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 2)) 1) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 2) 1
    have h22 : Continuous (fun p : Pos × Pos =>
        ((fderiv ℝ G p) ((0 : Pos), sureBasis 2)) 2) :=
      continuous_component_eval hG ((0 : Pos), sureBasis 2) 2
    fin_cases i
    · simp only [curlSecond, sureBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact h12.sub h21
    · simp only [curlSecond, sureBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact h20.sub h2
    · simp only [curlSecond, sureBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact h1.sub h10
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hcomp

noncomputable def predictionQ (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Y W : Pos) : Pos :=
  if h : 0 < lval ∧ 1 ≤ N then
    (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) (Y, W)
  else 0

lemma continuous_predictionQ {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Continuous (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) := by
  by_cases h : 0 < lval ∧ 1 ≤ N
  · have hQ : ContDiff ℝ (⊤ : ℕ∞) (predictionQField α χ row N lval) :=
      contDiff_predictionQField hχ row h.2 h.1
    have hc : Continuous (curlSecond (predictionQField α χ row N lval)) :=
      continuous_curlSecond hQ
    have hsm : Continuous (fun p : Pos × Pos =>
        (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) p) :=
      hc.const_smul (1 / 2 : ℝ)
    simpa [predictionQ, h] using hsm
  · simp only [predictionQ, h, dite_false]
    exact continuous_const

lemma measurable_predictionQ {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    Measurable (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) :=
  (continuous_predictionQ hχ row N lval).measurable



noncomputable def integralUpdate (rhs : ℝ → Pos) (z0 : Phase) (u : ℝ) : Phase :=
  (position z0 + ∫ r in (0 : ℝ)..u, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q),
   velocity z0 + ∫ r in (0 : ℝ)..u, rhs r)

lemma measurableSet_uIoc_zero_param :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.uIoc (0 : ℝ) p.1} := by
  have hset : {p : ℝ × ℝ | p.2 ∈ Set.uIoc (0 : ℝ) p.1} =
      ({p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 < p.2}) ∩ {p : ℝ × ℝ | p.2 ≤ p.1} ∪
      ({p : ℝ × ℝ | p.1 < 0} ∩ {p : ℝ × ℝ | p.1 < p.2}) ∩ {p : ℝ × ℝ | p.2 ≤ 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, Set.uIoc, mem_Ioc]
    constructor
    · intro hp
      rcases le_total (0 : ℝ) p.1 with h | h
      · rw [min_eq_left h, max_eq_right h] at hp
        exact Or.inl ⟨⟨h, hp.1⟩, hp.2⟩
      · rcases lt_or_eq_of_le h with hlt | heq
        · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hp
          exact Or.inr ⟨⟨hlt, hp.1⟩, hp.2⟩
        · rw [heq] at hp
          simp at hp
          linarith [hp.1, hp.2]
    · rintro (⟨⟨h0, hp1⟩, hp2⟩ | ⟨⟨hlt, hp1⟩, hp2⟩)
      · rw [min_eq_left h0, max_eq_right h0]; exact ⟨hp1, hp2⟩
      · rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact ⟨hp1, hp2⟩
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · exact (((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)).inter
      (measurableSet_le measurable_snd measurable_fst))
  · exact (((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_fst measurable_snd)).inter
      (measurableSet_le measurable_snd measurable_const))


lemma measurable_intervalIntegral_zero {X : Type*} [MeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (f : ℝ → X → E) (hf : Measurable (fun p : ℝ × X => f p.1 p.2)) :
    Measurable (fun p : ℝ × X => ∫ r in (0 : ℝ)..p.1, f r p.2) := by
  classical
  have hmem : MeasurableSet {q : (ℝ × X) × ℝ | q.2 ∈ Set.uIoc (0 : ℝ) q.1.1} := by
    have hmap : Measurable (fun q : (ℝ × X) × ℝ => (q.1.1, q.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hpre : MeasurableSet ((fun q : (ℝ × X) × ℝ => (q.1.1, q.2)) ⁻¹'
        {p : ℝ × ℝ | p.2 ∈ Set.uIoc (0 : ℝ) p.1}) :=
      measurableSet_uIoc_zero_param.preimage hmap
    simpa [Set.preimage] using hpre
  have hF : Measurable (fun q : (ℝ × X) × ℝ =>
      if q.2 ∈ Set.uIoc (0 : ℝ) q.1.1 then f q.2 q.1.2 else 0) := by
    refine Measurable.ite hmem ?_ measurable_const
    exact hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hI : Measurable (fun p : ℝ × X =>
      ∫ r : ℝ, (if r ∈ Set.uIoc (0 : ℝ) p.1 then f r p.2 else 0) ∂(volume : Measure ℝ)) := by
    have hF' : Measurable (Function.uncurry (fun (p : ℝ × X) (r : ℝ) =>
        if r ∈ Set.uIoc (0 : ℝ) p.1 then f r p.2 else 0)) := by
      change Measurable (fun q : (ℝ × X) × ℝ =>
        if q.2 ∈ Set.uIoc (0 : ℝ) q.1.1 then f q.2 q.1.2 else 0)
      exact hF
    have hs : StronglyMeasurable (Function.uncurry (fun (p : ℝ × X) (r : ℝ) =>
        if r ∈ Set.uIoc (0 : ℝ) p.1 then f r p.2 else 0)) :=
      hF'.stronglyMeasurable
    exact (hs.integral_prod_right (ν := (volume : Measure ℝ))).measurable
  have heq : (fun p : ℝ × X => ∫ r in (0 : ℝ)..p.1, f r p.2) =
      fun p : ℝ × X => (if (0 : ℝ) ≤ p.1 then (1 : ℝ) else -1) •
        (∫ r : ℝ, (if r ∈ Set.uIoc (0 : ℝ) p.1 then f r p.2 else 0) ∂(volume : Measure ℝ)) := by
    funext p
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    congr 1
    rw [← integral_indicator measurableSet_uIoc]
    rfl
  rw [heq]
  refine Measurable.smul ?_ hI
  exact (Measurable.ite (measurableSet_le measurable_const measurable_fst)
    measurable_const measurable_const)

lemma measurable_integralUpdate {X : Type*} [MeasurableSpace X]
    (rhs : ℝ → X → Pos)
    (hrhs : Measurable (fun p : ℝ × X => rhs p.1 p.2))
    (z0 : X → Phase) (hz0 : Measurable z0) :
    Measurable (fun p : ℝ × X =>
      integralUpdate (fun r => rhs r p.2) (z0 p.2) p.1) := by
  have hpos : Measurable (fun p : ℝ × X => position (z0 p.2)) :=
    measurable_fst.comp (hz0.comp measurable_snd)
  have hvel : Measurable (fun p : ℝ × X => velocity (z0 p.2)) :=
    measurable_snd.comp (hz0.comp measurable_snd)
  have hV : Measurable (fun p : ℝ × X =>
      velocity (z0 p.2) + ∫ r in (0 : ℝ)..p.1, rhs r p.2) :=
    hvel.add (measurable_intervalIntegral_zero rhs hrhs)
  have hInnerJoint : Measurable (fun p : ℝ × X =>
      velocity (z0 p.2) + ∫ q in (0 : ℝ)..p.1, rhs q p.2) := hV
  have hX : Measurable (fun p : ℝ × X =>
      position (z0 p.2) + ∫ r in (0 : ℝ)..p.1,
        (velocity (z0 p.2) + ∫ q in (0 : ℝ)..r, rhs q p.2)) := by
    have haux : Measurable (fun p : ℝ × X =>
        ∫ r in (0 : ℝ)..p.1, (velocity (z0 p.2) + ∫ q in (0 : ℝ)..r, rhs q p.2)) :=
      measurable_intervalIntegral_zero
        (fun r x => velocity (z0 x) + ∫ q in (0 : ℝ)..r, rhs q x)
        (by simpa [Function.uncurry] using hInnerJoint)
    exact hpos.add haux
  exact hX.prodMk hV




end RieszChaos
