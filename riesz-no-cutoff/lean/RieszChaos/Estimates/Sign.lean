module

public import RieszChaos.Setting.Profile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Linearised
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



open scoped BigOperators

noncomputable def independentPath (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ) (z : Phase) : Phase :=
  Φ (s + u) s z

def predictionIndexSet {N : ℕ} (i j : Fin N) : Finset (Fin N) :=
  (Finset.univ.erase i).erase j

@[simp] lemma mem_predictionIndexSet {N : ℕ} {i j k : Fin N} :
    k ∈ predictionIndexSet i j ↔ k ≠ i ∧ k ≠ j := by
  simp [predictionIndexSet, and_comm]

structure IndependentVlasovFlow (α T : ℝ) (f : ℝ → Phase → ℝ) where
  Φ : ℝ → ℝ → Phase → Phase
  characteristic : IsVlasovCharacteristicFamily α T f Φ
  measurable : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2)

noncomputable def backgroundPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) :
    ℕ → Fin N → ℝ → Config N → Phase
  | 0, k, u, Z => independentPath Φ s u (Z k)
  | t + 1, k, u, Z =>
      if _hk : k = i ∨ k = j then independentPath Φ s u (Z k)
      else
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z))
              (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z)))
          (Z k) u

noncomputable def testedPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N) :
    ℕ → ℝ → Config N → Phase
  | 0, u, Z => independentPath Φ s u (Z start)
  | t + 1, u, Z =>
      integralUpdate
        (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
          predictionQ α χ row N (signB row N)
            (position (testedPath α χ row Φ n s N i j start t r Z -
              backgroundPath α χ row Φ n s N i j n k r Z))
            (velocity (testedPath α χ row Φ n s N i j start t r Z -
              backgroundPath α χ row Φ n s N i j n k r Z)))
        (Z start) u

noncomputable def predictedPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N) (u : ℝ)
    (Z : Config N) : Phase :=
  if hij : i ≠ j then
    if hki : k = i then
      testedPath α χ row Φ n s N i j i n u Z
    else if hkj : k = j then
      testedPath α χ row Φ n s N i j j n u Z
    else
      backgroundPath α χ row Φ n s N i j n k u Z
  else
    independentPath Φ s u (Z k)



lemma integralUpdate_zero (rhs : ℝ → Pos) (z0 : Phase) :
    integralUpdate rhs z0 0 = z0 := by
  rcases z0 with ⟨x, v⟩
  simp [integralUpdate, position, velocity]

lemma integralUpdate_congr {rhs₁ rhs₂ : ℝ → Pos} {z₁ z₂ : Phase} {u : ℝ}
    (hz : z₁ = z₂) (hr : ∀ r, rhs₁ r = rhs₂ r) :
    integralUpdate rhs₁ z₁ u = integralUpdate rhs₂ z₂ u := by
  subst hz
  simp only [integralUpdate, hr]

lemma backgroundPath_zero {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (N : ℕ) (i j : Fin N) :
    ∀ t k Z, backgroundPath α χ row Φ n s N i j t k 0 Z = Z k := by
  intro t
  induction t with
  | zero =>
    intro k Z
    simp [backgroundPath, independentPath, hΦ.identity s hs (Z k)]
  | succ t ih =>
    intro k Z
    by_cases hk : k = i ∨ k = j
    · simp [backgroundPath, hk, independentPath, hΦ.identity s hs (Z k)]
    · simp [backgroundPath, hk, integralUpdate_zero]

lemma testedPath_zero {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (N : ℕ) (i j start : Fin N) :
    ∀ t Z, testedPath α χ row Φ n s N i j start t 0 Z = Z start := by
  intro t
  induction t with
  | zero =>
    intro Z
    simp [testedPath, independentPath, hΦ.identity s hs (Z start)]
  | succ t ih =>
    intro Z
    simp [testedPath, integralUpdate_zero]

lemma predictedPath_zero {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (N : ℕ) (i j k : Fin N) (Z : Config N) :
    predictedPath α χ row Φ n s N i j k 0 Z = Z k := by
  unfold predictedPath
  by_cases hij : i ≠ j
  · simp only [dif_pos hij]
    by_cases hki : k = i
    · simp only [dif_pos hki]
      simpa [hki] using testedPath_zero hΦ hs χ row n N i j i n Z
    · simp only [dif_neg hki]
      by_cases hkj : k = j
      · simp only [dif_pos hkj]
        simpa [hkj] using testedPath_zero hΦ hs χ row n N i j j n Z
      · simp only [dif_neg hkj]
        exact backgroundPath_zero hΦ hs χ row n N i j n k Z
  · simp only [dif_neg hij]
    simp [independentPath, hΦ.identity s hs (Z k)]



lemma measurable_independentPath {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (s : ℝ) (N : ℕ) (k : Fin N) :
    Measurable (fun p : ℝ × Config N => independentPath Φ s p.1 (p.2 k)) := by
  have hu : Measurable (fun p : ℝ × Config N => (s + p.1, s)) :=
    (measurable_const.add measurable_fst).prodMk measurable_const
  have hz : Measurable (fun p : ℝ × Config N => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact hΦ.comp (hu.prodMk hz)

lemma measurable_backgroundPath {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) :
    ∀ t (k : Fin N), Measurable (fun p : ℝ × Config N =>
      backgroundPath α χ row Φ n s N i j t k p.1 p.2) := by
  intro t
  induction t with
  | zero =>
    intro k
    simpa [backgroundPath] using measurable_independentPath hΦ s N k
  | succ t ih =>
    intro k
    by_cases hk : k = i ∨ k = j
    · have : (fun p : ℝ × Config N =>
          backgroundPath α χ row Φ n s N i j (t + 1) k p.1 p.2) =
          fun p : ℝ × Config N => independentPath Φ s p.1 (p.2 k) := by
        funext p
        simp [backgroundPath, hk]
      rw [this]
      exact measurable_independentPath hΦ s N k
    · have hfun : (fun p : ℝ × Config N =>
          backgroundPath α χ row Φ n s N i j (t + 1) k p.1 p.2) =
          fun p : ℝ × Config N =>
            integralUpdate
              (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
                predictionQ α χ row N
                  (if t + 1 = n then signBPrime row N else signB row N)
                  (position (backgroundPath α χ row Φ n s N i j t k r p.2 -
                    backgroundPath α χ row Φ n s N i j t p' r p.2))
                  (velocity (backgroundPath α χ row Φ n s N i j t k r p.2 -
                    backgroundPath α χ row Φ n s N i j t p' r p.2)))
              (p.2 k) p.1 := by
        funext p
        simp [backgroundPath, hk]
      rw [hfun]
      have hRhs : Measurable (fun p : ℝ × Config N =>
          ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N
              (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
                backgroundPath α χ row Φ n s N i j t p' p.1 p.2))
              (velocity (backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
                backgroundPath α χ row Φ n s N i j t p' p.1 p.2))) := by
        refine Measurable.const_smul ?_ ((N : ℝ)⁻¹)
        refine Finset.measurable_sum _ ?_
        intro p' hp'
        have hkmeas : Measurable (fun p : ℝ × Config N =>
            backgroundPath α χ row Φ n s N i j t k p.1 p.2) := ih k
        have hp'meas : Measurable (fun p : ℝ × Config N =>
            backgroundPath α χ row Φ n s N i j t p' p.1 p.2) := ih p'
        have hdiff : Measurable (fun p : ℝ × Config N =>
            backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
              backgroundPath α χ row Φ n s N i j t p' p.1 p.2) :=
          hkmeas.sub hp'meas
        have hpos : Measurable (fun p : ℝ × Config N =>
            position (backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
              backgroundPath α χ row Φ n s N i j t p' p.1 p.2)) :=
          measurable_fst.comp hdiff
        have hvel : Measurable (fun p : ℝ × Config N =>
            velocity (backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
              backgroundPath α χ row Φ n s N i j t p' p.1 p.2)) :=
          measurable_snd.comp hdiff
        exact (measurable_predictionQ hχ row N _).comp (hpos.prodMk hvel)
      exact measurable_integralUpdate
        (fun r x => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
          predictionQ α χ row N
            (if t + 1 = n then signBPrime row N else signB row N)
            (position (backgroundPath α χ row Φ n s N i j t k r x -
              backgroundPath α χ row Φ n s N i j t p' r x))
            (velocity (backgroundPath α χ row Φ n s N i j t k r x -
              backgroundPath α χ row Φ n s N i j t p' r x)))
        (by simpa [Function.uncurry] using hRhs) (fun Z : Config N => Z k) (measurable_pi_apply k)

lemma measurable_testedPath {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N) :
    ∀ t, Measurable (fun p : ℝ × Config N =>
      testedPath α χ row Φ n s N i j start t p.1 p.2) := by
  intro t
  induction t with
  | zero =>
    simpa [testedPath] using measurable_independentPath hΦ s N start
  | succ t ih =>
    have hfun : (fun p : ℝ × Config N =>
        testedPath α χ row Φ n s N i j start (t + 1) p.1 p.2) =
        fun p : ℝ × Config N =>
          integralUpdate
            (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
              predictionQ α χ row N (signB row N)
                (position (testedPath α χ row Φ n s N i j start t r p.2 -
                  backgroundPath α χ row Φ n s N i j n k r p.2))
                (velocity (testedPath α χ row Φ n s N i j start t r p.2 -
                  backgroundPath α χ row Φ n s N i j n k r p.2)))
            (p.2 start) p.1 := by
      funext p
      simp [testedPath]
    rw [hfun]
    have hbg : ∀ k : Fin N, Measurable (fun p : ℝ × Config N =>
        backgroundPath α χ row Φ n s N i j n k p.1 p.2) :=
      measurable_backgroundPath hχ row hΦ n s N i j n
    have hRhs : Measurable (fun p : ℝ × Config N =>
        ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
          predictionQ α χ row N (signB row N)
            (position (testedPath α χ row Φ n s N i j start t p.1 p.2 -
              backgroundPath α χ row Φ n s N i j n k p.1 p.2))
            (velocity (testedPath α χ row Φ n s N i j start t p.1 p.2 -
              backgroundPath α χ row Φ n s N i j n k p.1 p.2))) := by
      refine Measurable.const_smul ?_ ((N : ℝ)⁻¹)
      refine Finset.measurable_sum _ ?_
      intro k hk
      have hdiff : Measurable (fun p : ℝ × Config N =>
          testedPath α χ row Φ n s N i j start t p.1 p.2 -
            backgroundPath α χ row Φ n s N i j n k p.1 p.2) :=
        ih.sub (hbg k)
      have hpos : Measurable (fun p : ℝ × Config N =>
          position (testedPath α χ row Φ n s N i j start t p.1 p.2 -
            backgroundPath α χ row Φ n s N i j n k p.1 p.2)) :=
        measurable_fst.comp hdiff
      have hvel : Measurable (fun p : ℝ × Config N =>
          velocity (testedPath α χ row Φ n s N i j start t p.1 p.2 -
            backgroundPath α χ row Φ n s N i j n k p.1 p.2)) :=
        measurable_snd.comp hdiff
      exact (measurable_predictionQ hχ row N _).comp (hpos.prodMk hvel)
    exact measurable_integralUpdate
      (fun r x => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n s N i j start t r x -
            backgroundPath α χ row Φ n s N i j n k r x))
          (velocity (testedPath α χ row Φ n s N i j start t r x -
            backgroundPath α χ row Φ n s N i j n k r x)))
      (by simpa [Function.uncurry] using hRhs) (fun Z : Config N => Z start) (measurable_pi_apply start)



lemma measurable_predictedPath {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictedPath α χ row Φ n s N i j k p.1 p.2) := by
  unfold predictedPath
  by_cases hij : i ≠ j
  · simp only [dif_pos hij]
    by_cases hki : k = i
    · simp only [dif_pos hki]
      simpa [hki] using measurable_testedPath hχ row hΦ n s N i j i n
    · simp only [dif_neg hki]
      by_cases hkj : k = j
      · simp only [dif_pos hkj]
        simpa [hkj] using measurable_testedPath hχ row hΦ n s N i j j n
      · simp only [dif_neg hkj]
        exact measurable_backgroundPath hχ row hΦ n s N i j n k
  · simp only [dif_neg hij]
    exact measurable_independentPath hΦ s N k

lemma backgroundPath_eq_of_agree {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Z Z' : Config N} (hI : ∀ k ∈ predictionIndexSet i j, Z k = Z' k) :
    ∀ t (k : Fin N), k ∈ predictionIndexSet i j → ∀ u,
      backgroundPath α χ row Φ n s N i j t k u Z =
        backgroundPath α χ row Φ n s N i j t k u Z' := by
  intro t
  induction t with
  | zero =>
    intro k hk u
    simp [backgroundPath, independentPath, hI k hk]
  | succ t ih =>
    intro k hk u
    have hkij : ¬ (k = i ∨ k = j) := by
      intro h
      rcases h with hki | hkj
      · exact (mem_predictionIndexSet.mp hk).1 hki
      · exact (mem_predictionIndexSet.mp hk).2 hkj
    have hstepZ : backgroundPath α χ row Φ n s N i j (t + 1) k u Z =
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N
              (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z))
              (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z)))
          (Z k) u := by
      simp [backgroundPath, hkij]
    have hstepZ' : backgroundPath α χ row Φ n s N i j (t + 1) k u Z' =
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N
              (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k r Z' -
                backgroundPath α χ row Φ n s N i j t p' r Z'))
              (velocity (backgroundPath α χ row Φ n s N i j t k r Z' -
                backgroundPath α χ row Φ n s N i j t p' r Z')))
          (Z' k) u := by
      simp [backgroundPath, hkij]
    rw [hstepZ, hstepZ']
    apply integralUpdate_congr (hI k hk)
    intro r
    congr 1
    refine Finset.sum_congr rfl ?_
    intro p' hp'
    have hp'I : p' ∈ predictionIndexSet i j := Finset.mem_of_mem_erase hp'
    have hk_eq := ih k hk r
    have hp_eq := ih p' hp'I r
    simp only [hk_eq, hp_eq]

lemma testedPath_eq_of_agree {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j start : Fin N}
    {Z Z' : Config N} (hstart : Z start = Z' start)
    (hI : ∀ k ∈ predictionIndexSet i j, Z k = Z' k) :
    ∀ t u, testedPath α χ row Φ n s N i j start t u Z =
      testedPath α χ row Φ n s N i j start t u Z' := by
  intro t
  induction t with
  | zero =>
    intro u
    simp [testedPath, independentPath, hstart]
  | succ t ih =>
    intro u
    have hstepZ : testedPath α χ row Φ n s N i j start (t + 1) u Z =
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
            predictionQ α χ row N (signB row N)
              (position (testedPath α χ row Φ n s N i j start t r Z -
                backgroundPath α χ row Φ n s N i j n k r Z))
              (velocity (testedPath α χ row Φ n s N i j start t r Z -
                backgroundPath α χ row Φ n s N i j n k r Z)))
          (Z start) u := by
      simp [testedPath]
    have hstepZ' : testedPath α χ row Φ n s N i j start (t + 1) u Z' =
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
            predictionQ α χ row N (signB row N)
              (position (testedPath α χ row Φ n s N i j start t r Z' -
                backgroundPath α χ row Φ n s N i j n k r Z'))
              (velocity (testedPath α χ row Φ n s N i j start t r Z' -
                backgroundPath α χ row Φ n s N i j n k r Z')))
          (Z' start) u := by
      simp [testedPath]
    rw [hstepZ, hstepZ']
    apply integralUpdate_congr hstart
    intro r
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k hk
    have h1 := ih r
    have h2 := backgroundPath_eq_of_agree (α := α) (Φ := Φ) (n := n) (s := s)
      (N := N) (i := i) (j := j) χ row hI n k hk r
    simp only [h1, h2]

lemma predictedPath_left_omission {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) {Z Z' : Config N} (hZ : ∀ k, k ≠ j → Z k = Z' k) (u : ℝ) :
    predictedPath α χ row Φ n s N i j i u Z =
      predictedPath α χ row Φ n s N i j i u Z' := by
  have hstep : predictedPath α χ row Φ n s N i j i u Z =
      testedPath α χ row Φ n s N i j i n u Z := by
    simp [predictedPath, hij]
  have hstep' : predictedPath α χ row Φ n s N i j i u Z' =
      testedPath α χ row Φ n s N i j i n u Z' := by
    simp [predictedPath, hij]
  rw [hstep, hstep']
  exact testedPath_eq_of_agree χ row (hZ i hij)
    (fun k hk => hZ k (mem_predictionIndexSet.mp hk).2) n u

lemma predictedPath_right_omission {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) {Z Z' : Config N} (hZ : ∀ k, k ≠ i → Z k = Z' k) (u : ℝ) :
    predictedPath α χ row Φ n s N i j j u Z =
      predictedPath α χ row Φ n s N i j j u Z' := by
  have hji : j ≠ i := Ne.symm hij
  have hstep : predictedPath α χ row Φ n s N i j j u Z =
      testedPath α χ row Φ n s N i j j n u Z := by
    simp [predictedPath, hij, hji]
  have hstep' : predictedPath α χ row Φ n s N i j j u Z' =
      testedPath α χ row Φ n s N i j j n u Z' := by
    simp [predictedPath, hij, hji]
  rw [hstep, hstep']
  exact testedPath_eq_of_agree χ row (hZ j hji)
    (fun k hk => hZ k (mem_predictionIndexSet.mp hk).1) n u

/-! ## Predicted multiplier and disjoint blocks -/

/-- The predicted multiplier
`L_{ij}(u) = (ψ_{s+u}(Z_i^*)-ψ_{s+u}(Z_j^*)) · q(X_i^*-X_j^*)
(1-χ(|V_i^*-V_j^*|/w))`, evaluated on the explicit recursive prediction
`predictedPath` with `n` updates. -/
noncomputable def predictionL {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  let Zi := predictedPath α χ row flow.Φ n s N i j i u Z
  let Zj := predictedPath α χ row flow.Φ n s N i j j u Z
  ⟪velocityScore f (s + u) Zi - velocityScore f (s + u) Zj,
    predictionForce α χ row N (position Zi - position Zj)⟫_ℝ *
    (1 - χ (‖velocity Zi - velocity Zj‖ / signW row N))

/-- A pair block, or a triple block with a multiplier depending on the
indicated initial marks `z_i,z_k`. -/
inductive SignBlock (N : ℕ) where
  | pair (i j : Fin N) (hij : i ≠ j) : SignBlock N
  | triple (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Θ : Phase → Phase → ℝ) : SignBlock N

namespace SignBlock

/-- The labels occurring in a block. -/
def indices {N : ℕ} : SignBlock N → Finset (Fin N)
  | pair i j _ => {i, j}
  | triple i j k _ _ _ _ => {i, j, k}

/-- Whether a block is a triple. -/
def isTriple {N : ℕ} : SignBlock N → Bool
  | pair _ _ _ => false
  | triple _ _ _ _ _ _ _ => true

/-- The multiplier of a block (`1` for a pair). -/
def multiplier {N : ℕ} : SignBlock N → Phase → Phase → ℝ
  | pair _ _ _ => fun _ _ => 1
  | triple _ _ _ _ _ _ Θ => Θ

/-- The two indices used by a triple multiplier; pairs have no such indices. -/
def multiplierIndices {N : ℕ} : SignBlock N → Option (Fin N × Fin N)
  | pair _ _ _ => none
  | triple i _ k _ _ _ _ => some (i, k)

/-- Measurability of the block multiplier. -/
def valid {N : ℕ} : SignBlock N → Prop
  | pair _ _ _ => True
  | triple _ _ _ _ _ _ Θ => Measurable (Function.uncurry Θ)

/-- The block multiplier evaluated on a configuration. -/
def multiplierApply {N : ℕ} (b : SignBlock N) (Z : Config N) : ℝ :=
  match b with
  | pair _ _ _ => 1
  | triple i _ k _ _ _ Θ => Θ (Z i) (Z k)

/-- The value `Θ_e L_{i_ej_e}(u_e)` of a block, with the explicit
pair-dependent predicted paths. -/
noncomputable def value {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    {N : ℕ} (b : SignBlock N) (s u : ℝ) (Z : Config N) : ℝ :=
  match b with
  | pair i j _ => predictionL row χ flow n s i j u Z
  | triple i j k _ _ _ Θ => Θ (Z i) (Z k) * predictionL row χ flow n s i j u Z

end SignBlock

/-- Pairwise disjointness of the blocks' label sets. -/
def SignBlocksDisjoint {N r : ℕ} (blocks : Fin r → SignBlock N) : Prop :=
  Pairwise fun e₁ e₂ => Disjoint (SignBlock.indices (blocks e₁))
    (SignBlock.indices (blocks e₂))

/-- Measurability of every multiplier and one uniform `StarBound` for each
block family (used for all-`N` families in the non-vacuity checks).  For a
pair the comparison is the harmless `1 ≲_* 1`; for a triple it is exactly
`|Θ_ik| ≲_* S_ik`. -/
def SignBlocksValid {r : ℕ} (row : ScalesRow)
    (blocks : (N : ℕ) → Fin r → SignBlock N) : Prop :=
  (∀ N e, SignBlock.valid (blocks N e)) ∧
    ∀ e : Fin r, MultiplierStarBound
      (fun N => SignBlock.multiplier (blocks N e))
      (fun N zi zk => if (blocks N e).isTriple then switchS row N zi zk else 1)

/-- The thresholded version of `SignBlocksValid`: the family is indexed only
by `N ≥ N₀`, as required because no block of size `≥ 2` exists at `N = 0,1`. -/
def SignBlocksValidFrom {N₀ r : ℕ} (row : ScalesRow)
    (blocks : (N : ℕ) → N₀ ≤ N → Fin r → SignBlock N) : Prop :=
  (∀ N (hN : N₀ ≤ N) (e : Fin r), SignBlock.valid (blocks N hN e)) ∧
    ∀ e : Fin r, ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (hN : N₀ ≤ N) (zi zk : Phase),
        |SignBlock.multiplier (blocks N hN e) zi zk| ≤
          C * (N : ℝ) ^ η *
            (if (blocks N hN e).isTriple then switchS row N zi zk else 1)

/-- Thresholded pairwise disjointness for families indexed by `N ≥ N₀`. -/
def SignBlocksDisjointFrom {N₀ r : ℕ}
    (blocks : (N : ℕ) → N₀ ≤ N → Fin r → SignBlock N) : Prop :=
  ∀ N (hN : N₀ ≤ N), SignBlocksDisjoint (blocks N hN)

/-- The number of triple blocks. -/
def signTripleCount {N r : ℕ} (blocks : Fin r → SignBlock N) : ℕ :=
  ∑ e : Fin r, if (blocks e).isTriple then 1 else 0

/-- The empty family of blocks, used for non-vacuity checks. -/
def emptySignBlocks (N : ℕ) : Fin 0 → SignBlock N := fun e => Fin.elim0 e

/-- Empty blocks satisfy the multiplier-validity predicate. -/
theorem signBlocksValid_empty (row : ScalesRow) : SignBlocksValid row emptySignBlocks := by
  constructor
  · intro N e
    exact Fin.elim0 e
  · intro e
    exact Fin.elim0 e

/-- Empty blocks are pairwise disjoint. -/
theorem signBlocksDisjoint_empty (N : ℕ) : SignBlocksDisjoint (emptySignBlocks N) := by
  intro e
  exact Fin.elim0 e

/-- The product whose expectation is estimated in `eq:sign`. -/
noncomputable def signProduct {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    {N r : ℕ} (blocks : Fin r → SignBlock N) (s : ℝ)
    (u : Fin r → ℝ) (Z : Config N) : ℝ :=
  ∏ e : Fin r, SignBlock.value row χ flow n (blocks e) s (u e) Z

/-! ## Inhabitance of fixed block-count families for large `N` -/

/-- The concrete family of `r` pairwise-disjoint pair blocks using labels
`2e, 2e+1`.  It exists at every `N ≥ 2r` (in particular for all large `N`). -/
noncomputable def signBlocksPairs {r : ℕ} (N : ℕ) (hN : 2 * r ≤ N) :
    Fin r → SignBlock N :=
  fun e =>
    SignBlock.pair
      (⟨2 * (e : ℕ), by have := e.isLt; omega⟩ : Fin N)
      (⟨2 * (e : ℕ) + 1, by have := e.isLt; omega⟩ : Fin N)
      (by
        intro h
        have hval : 2 * (e : ℕ) = 2 * (e : ℕ) + 1 := congrArg Fin.val h
        omega)

lemma signBlocksPairs_valid {r : ℕ} (N : ℕ) (hN : 2 * r ≤ N) :
    ∀ e, SignBlock.valid (signBlocksPairs N hN e) := by
  intro e
  simp [signBlocksPairs, SignBlock.valid]

lemma signBlocksPairs_disjoint {r : ℕ} (N : ℕ) (hN : 2 * r ≤ N) :
    SignBlocksDisjoint (signBlocksPairs N hN) := by
  intro e1 e2 hne
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb habel
  simp only [signBlocksPairs, SignBlock.indices, Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hv : (a : ℕ) = (b : ℕ) := congrArg Fin.val habel
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hv <;> simp at hv <;> omega

theorem exists_signBlocksFamily (row : ScalesRow) (r : ℕ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∃ blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N,
      SignBlocksValidFrom row blocks ∧ SignBlocksDisjointFrom blocks := by
  refine ⟨max 3 (2 * r), le_max_left _ _, ?_⟩
  let blocks : (N : ℕ) → max 3 (2 * r) ≤ N → Fin r → SignBlock N :=
    fun N hN => signBlocksPairs N (le_trans (le_max_right 3 (2 * r)) hN)
  refine ⟨blocks, ?_, ?_⟩
  · constructor
    · intro N hN e
      exact signBlocksPairs_valid N _ e
    · intro e η hη
      refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hNge
      intro hN₀ zi zk
      have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
      have hpow : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hbase hη.le
      simp [blocks, signBlocksPairs, SignBlock.multiplier, SignBlock.isTriple]
      exact hpow
  · intro N hN
    exact signBlocksPairs_disjoint N _



/-- Fixed-`N` inhabitance of a disjoint valid block family of `r` pairs. -/
theorem exists_signBlocksAt {r N : ℕ} (hN : 2 * r ≤ N) :
    ∃ blocks : Fin r → SignBlock N,
      SignBlocksDisjoint blocks ∧ ∀ e, SignBlock.valid (blocks e) :=
  ⟨signBlocksPairs N hN, signBlocksPairs_disjoint N hN, signBlocksPairs_valid N hN⟩

/-- For every fixed `r`, disjoint valid `r`-block families exist for all
sufficiently large `N`. -/
theorem eventually_signBlocksAt_nonempty (r : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      Nonempty { blocks : Fin r → SignBlock N //
        SignBlocksDisjoint blocks ∧ ∀ e, SignBlock.valid (blocks e) } := by
  filter_upwards [Filter.eventually_ge_atTop (max 3 (2 * r))] with N hN
  exact ⟨⟨signBlocksPairs N (le_trans (le_max_right 3 (2 * r)) hN),
    signBlocksPairs_disjoint N _, signBlocksPairs_valid N _⟩⟩

/-- For every fixed `r`, there is a threshold `n₀` such that all larger
thresholds also have a valid disjoint family of `r` pair blocks, indexed
by `N ≥ n₀`. -/
theorem eventually_exists_signBlocksFamily (row : ScalesRow) (r : ℕ) :
    ∀ᶠ n₀ : ℕ in atTop,
      ∃ blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N,
        SignBlocksValidFrom row blocks ∧ SignBlocksDisjointFrom blocks := by
  let n₀₀ := max 3 (2 * r)
  filter_upwards [Filter.eventually_ge_atTop n₀₀] with n₀ hn₀
  let blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N :=
    fun N hN => signBlocksPairs N (le_trans (le_trans (le_max_right 3 (2 * r)) hn₀) hN)
  refine ⟨blocks, ?_, ?_⟩
  · constructor
    · intro N hN e
      exact signBlocksPairs_valid N _ e
    · intro e η hη
      refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hNge
      intro hN₀ zi zk
      have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
      have hpow : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hbase hη.le
      simp [blocks, signBlocksPairs, SignBlock.multiplier, SignBlock.isTriple]
      exact hpow
  · intro N hN
    exact signBlocksPairs_disjoint N _

/-- Initial value of the explicit predicted paths (formerly the `initial`
field of `PredictionData`). -/
lemma predictedPath_initial {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (N : ℕ) (i j k : Fin N) (Z : Config N) :
    predictedPath α χ row Φ n s N i j k 0 Z = Z k :=
  predictedPath_zero hΦ hs χ row n N i j k Z

/-! ## Lemma 9 -/

/-- Lemma 9 (`lem:sign`) of `Coulomb-subcritical-rev1.tex`, TeX 1707–1724,
formulated with the explicit recursive prediction of Section 4.

The statement has a threshold `n₀ ≥ 3`: the update count `n` must be at
least `n₀`, and the block families are indexed only by `N ≥ n₀` (there is
no block of size at least two at `N = 0,1`).  The families are fixed for
each `n` and threshold; `SignBlocksValidFrom` and `SignBlocksDisjointFrom`
state the multiplier and disjointness hypotheses on that restricted index.

**Open Phase-2 node.** The analytic proof of `lemma_sign` (the forest
Jacobian, integration by parts and graph-contraction argument of TeX
1726–1819) is the explicitly open Phase-2 node of this construction-only
file and is recorded with `sorry`.  Every definition above and every
initial-value, measurability, omission and inhabitance result is proved in
full. -/
theorem lemma_sign {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
      ∀ (flow : IndependentVlasovFlow α T f)
        (blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N),
        SignBlocksValidFrom row blocks →
        SignBlocksDisjointFrom blocks →
        (∀ (N : ℕ) (hN : n₀ ≤ N) (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
          ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
          Integrable (signProduct row χ flow n (blocks N hN) s u) (productLaw f s N)) ∧
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
          ∀ (hN : n₀ ≤ N), ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
          (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
            |∫ Z : Config N, signProduct row χ flow n (blocks N hN) s u Z
              ∂(productLaw f s N)| ≤
              C * (N : ℝ) ^ η * signM row N ^ signTripleCount (blocks N hN) *
                (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
  sorry

/-- When `N ≥ 1` and `lval > 0`, `predictionQ` is the explicit curl of
`eq:curl`. -/
lemma predictionQ_eq {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (hN : 1 ≤ N) (hl : 0 < lval) :
    predictionQ α χ row N lval =
      fun Y W : Pos =>
        (1 / 2 : ℝ) • curlSecond (predictionQField α χ row N lval) (Y, W) := by
  funext Y W
  simp [predictionQ, hN, hl]

/-- **Open existence node (measurable Vlasov characteristics).** Under the
profile hypotheses of `lemma_sign`, the Vlasov characteristic family has a
jointly measurable representative. The recursion itself does not choose this
flow; it is universally quantified over every such representative. -/
theorem exists_independentVlasovFlow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f) :
    Nonempty (IndependentVlasovFlow α T f) := by
  sorry

/-- Non-vacuity of the measurable characteristic data at the zero profile:
free transport is jointly measurable. -/
theorem exists_independentVlasovFlow_zero (α T : ℝ) :
    Nonempty (IndependentVlasovFlow α T (fun _ _ => (0 : ℝ))) := by
  refine ⟨{ Φ := freeCharacteristic
            characteristic := freeCharacteristic_isVlasovCharacteristicFamily α T
            measurable := ?_ }⟩
  have h1 : Measurable (fun p : (ℝ × ℝ) × Phase => p.1.1 - p.1.2) :=
    (measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)
  have h2 : Measurable (fun p : (ℝ × ℝ) × Phase => velocity p.2) :=
    measurable_snd.comp measurable_snd
  have h3 : Measurable (fun p : (ℝ × ℝ) × Phase => (velocity p.2, (0 : Pos))) :=
    h2.prodMk measurable_const
  have h4 : Measurable (fun p : (ℝ × ℝ) × Phase =>
      (p.1.1 - p.1.2) • (velocity p.2, (0 : Pos))) :=
    h1.smul h3
  have h5 : Measurable (fun p : (ℝ × ℝ) × Phase =>
      p.2 + (p.1.1 - p.1.2) • (velocity p.2, (0 : Pos))) :=
    measurable_snd.add h4
  simpa [freeCharacteristic] using h5

/-- Measurability of the explicit predicted path using the packaged
independent Vlasov flow. -/
lemma predictedPath_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictedPath α χ row flow.Φ n s N i j k p.1 p.2) :=
  measurable_predictedPath hχ row flow.measurable n s N i j k


/-- The concrete family of `r` pairwise-disjoint triple blocks using labels
`3e, 3e+1, 3e+2`, with the zero multiplier (which is measurable and trivially
satisfies `StarBound` against the switch indicator). -/
noncomputable def signBlocksTriples {r : ℕ} (N : ℕ) (hN : 3 * r ≤ N) :
    Fin r → SignBlock N :=
  fun e =>
    SignBlock.triple
      (⟨3 * (e : ℕ), by have := e.isLt; omega⟩ : Fin N)
      (⟨3 * (e : ℕ) + 1, by have := e.isLt; omega⟩ : Fin N)
      (⟨3 * (e : ℕ) + 2, by have := e.isLt; omega⟩ : Fin N)
      (by intro h; have hv : 3 * (e : ℕ) = 3 * (e : ℕ) + 1 := congrArg Fin.val h; omega)
      (by intro h; have hv : 3 * (e : ℕ) = 3 * (e : ℕ) + 2 := congrArg Fin.val h; omega)
      (by intro h; have hv : 3 * (e : ℕ) + 1 = 3 * (e : ℕ) + 2 := congrArg Fin.val h; omega)
      (fun _ _ => 0)

lemma signBlocksTriples_valid {r : ℕ} (N : ℕ) (hN : 3 * r ≤ N) :
    ∀ e, SignBlock.valid (signBlocksTriples N hN e) := by
  intro e
  simp only [signBlocksTriples, SignBlock.valid]
  exact measurable_const

lemma signBlocksTriples_disjoint {r : ℕ} (N : ℕ) (hN : 3 * r ≤ N) :
    SignBlocksDisjoint (signBlocksTriples N hN) := by
  intro e1 e2 hne
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb habel
  simp only [signBlocksTriples, SignBlock.indices, Finset.mem_insert,
    Finset.mem_singleton] at ha hb
  have hv : (a : ℕ) = (b : ℕ) := congrArg Fin.val habel
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rw [ha, hb] at hv <;> simp at hv <;> omega

theorem exists_signBlocksTriplesFamily (row : ScalesRow) (r : ℕ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∃ blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N,
      SignBlocksValidFrom row blocks ∧ SignBlocksDisjointFrom blocks ∧
        ∀ (N : ℕ) (hN : n₀ ≤ N), signTripleCount (blocks N hN) = r := by
  let n₀₀ := max 3 (3 * r)
  refine ⟨n₀₀, le_max_left _ _, ?_⟩
  let blocks : (N : ℕ) → n₀₀ ≤ N → Fin r → SignBlock N :=
    fun N hN => signBlocksTriples N (le_trans (le_max_right 3 (3 * r)) hN)
  refine ⟨blocks, ?_, ?_, ?_⟩
  · constructor
    · intro N hN e
      exact signBlocksTriples_valid N _ e
    · intro e η hη
      refine ⟨0, le_rfl, Filter.Eventually.of_forall ?_⟩
      intro N hN₀ zi zk
      simp [blocks, signBlocksTriples, SignBlock.multiplier, SignBlock.isTriple]
  · intro N hN
    exact signBlocksTriples_disjoint N _
  · intro N hN
    simp [blocks, signBlocksTriples, signTripleCount, SignBlock.isTriple]

end RieszChaos
