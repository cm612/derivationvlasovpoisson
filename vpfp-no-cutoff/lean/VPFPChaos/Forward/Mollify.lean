module

public import VPFPChaos.Forward.Defs
public import VPFPChaos.Infra.Dynkin.GenK
public import VPFPChaos.Infra.ODE.Uniqueness
public import VPFPChaos.Infra.ODE.Antilip
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Mollifying the weak backward equation

Spatial convolution yields smooth tests. The commutator is estimated using difference quotients
in the directions in which each multiplier is constant, without differentiating the flow.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal Pointwise

variable {N : ℕ}

local instance (N : ℕ) : (volume : Measure (Config N)).IsAddHaarMeasure :=
  config_volume_isAddHaarMeasure N

local instance (N : ℕ) : SigmaFinite (volume : Measure (Config N)) := by
  unfold Config
  exact MeasureTheory.Measure.pi.sigmaFinite _

local instance (N : ℕ) : IsLocallyFiniteMeasure (volume : Measure (Config N)) := by
  refine ⟨fun x => ⟨closedBall x 1, closedBall_mem_nhds _ zero_lt_one, ?_⟩⟩
  exact (isCompact_closedBall x 1).measure_lt_top

local instance (N : ℕ) : (volume : Measure (Config N)).IsNegInvariant := by
  unfold Config
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Pos) (volume : Measure Pos)
  have : (volume : Measure Phase).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  exact Measure.pi.isNegInvariant _

/-- Smooth periodic tests, with bounded velocity support and also position support in whole space. -/
def IsSmoothTest (G : Geometry) (N : ℕ) (χ : Config N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) χ ∧ IsPeriodicConfig G N χ ∧
    (∃ R : ℝ, ∀ z : Config N, (∃ i, R < ‖(z i).2‖) → χ z = 0) ∧
    (G = Geometry.whole → ∃ R : ℝ, ∀ z : Config N, (∃ i, R < ‖(z i).1‖) → χ z = 0)

/-- A smooth nonnegative probability kernel supported in the ball of radius ε. -/
def IsMollifier (ε : ℝ) (m : Config N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) m ∧ (∀ z, 0 ≤ m z) ∧ (∀ z, ε ≤ ‖z‖ → m z = 0) ∧
    ∫ z, m z = 1

/-- The spatial convolution of a scalar observable with a mollifier. -/
noncomputable def conv (m : Config N → ℝ) (V : Config N → ℝ) (z : Config N) : ℝ :=
  ∫ y, V (z - y) * m y

/-- A mollifier has compact support. -/
private theorem mollify_compact {ε : ℝ} {m : Config N → ℝ} (hm : IsMollifier ε m) :
    HasCompactSupport m :=
  HasCompactSupport.intro (isCompact_closedBall 0 ε) fun z hz =>
    hm.2.2.1 z (le_of_lt (by simpa [mem_closedBall_zero_iff, not_le] using hz))

/-- The standard convolution with a vector-valued kernel. -/
noncomputable def mollifyConv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Config N → ℝ) (g : Config N → V) (z : Config N) : V :=
  ∫ y, U y • g (z-y)

/-- Swap the two spatial variables in the convolution. -/
theorem mollifyConv_swap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Config N → ℝ) (g : Config N → V) (z : Config N) :
    mollifyConv U g z = ∫ y, U (z-y) • g y := by
  unfold mollifyConv
  rw [← integral_sub_left_eq_self _ volume z]
  simp

/-- The scalar convolution agrees with its vector-valued version. -/
theorem conv_eq_mollifyConv (m U : Config N → ℝ) : conv m U = mollifyConv U m := by
  funext z
  rw [mollifyConv_swap]
  rfl

/-- Smooth kernels smooth any locally integrable scalar input. -/
theorem mollifyConv_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {U : Config N → ℝ} {g : Config N → V} {n : ℕ∞}
    (hU : LocallyIntegrable U volume) (hcg : HasCompactSupport g) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (mollifyConv U g) := by
  exact hcg.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hU hg

/-- Derivatives falling on the smooth compactly supported kernel. -/
theorem mollifyConv_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {U : Config N → ℝ} {g : Config N → V}
    (hU : LocallyIntegrable U volume) (hcg : HasCompactSupport g) (hg : ContDiff ℝ 1 g)
    (z : Config N) :
    fderiv ℝ (mollifyConv U g) z = mollifyConv U (fderiv ℝ g) z := by
  have h := hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hU hg z
  rw [show mollifyConv U g = convolution U g (ContinuousLinearMap.lsmul ℝ ℝ) volume from rfl, h.fderiv]
  unfold mollifyConv convolution
  congr 1

/-- A continuous input and compactly supported kernel give an integrable integrand. -/
private theorem mollifyConv_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Config N → ℝ} {g : Config N → V}
    (hU : Continuous U) (hg : Continuous g) (hcg : HasCompactSupport g) (z : Config N) :
    Integrable (fun y => U y • g (z-y)) := by
  have hc : Continuous (fun y => U y • g (z-y)) := by fun_prop
  have hs : HasCompactSupport (fun y => g (z-y)) := by
    obtain ⟨k,hk,hg⟩ := exists_compact_iff_hasCompactSupport.mpr hcg
    apply HasCompactSupport.intro (hk.neg.add (isCompact_singleton (x := z)))
    intro y hy
    apply hg
    intro hm
    apply hy
    exact ⟨-(z-y), by simpa using hm, z, by simp, by abel⟩
  exact hc.integrable_of_hasCompactSupport hs.smul_left

/-- Joint continuity in time and space when the second, compactly supported factor is continuous. -/
theorem mollifyConv_joint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : ℝ} {U : ℝ → Config N → ℝ} {g : Config N → V}
    (hU : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 t ×ˢ univ))
    (hg : Continuous g) (hcg : HasCompactSupport g) :
    ContinuousOn (fun q : ℝ × Config N => mollifyConv (U q.1) g q.2)
      (Icc 0 t ×ˢ univ) := by
  obtain ⟨k,hk,hg0⟩ := exists_compact_iff_hasCompactSupport.mpr hcg
  simp_rw [mollifyConv_swap]
  apply continuousOn_integral_of_compact_support hk (s := Icc 0 t ×ˢ (univ : Set (Config N)))
      (f := fun q : ℝ × Config N => fun y : Config N => U q.1 (q.2-y) • g y)
  · have hpair : Continuous (fun p : (ℝ × Config N) × Config N =>
        (p.1.1,p.1.2-p.2)) := by fun_prop
    have hmaps : MapsTo (fun p : (ℝ × Config N) × Config N => (p.1.1,p.1.2-p.2))
        ((Icc 0 t ×ˢ (univ : Set (Config N))) ×ˢ (univ : Set (Config N)))
        (Icc 0 t ×ˢ (univ : Set (Config N))) := by
      intro p hp
      exact ⟨hp.1.1, mem_univ _⟩
    exact (hU.comp hpair.continuousOn hmaps).smul (hg.comp continuous_snd).continuousOn
  · intro p y hp hy
    simp [hg0 y hy]

/-- A directional commutator estimate, using only the Lipschitz bound on the
input and not the derivatives of the mollifier. The multiplier is constant along
the direction of differentiation. -/
theorem mollify_directional_commutator {ε C : ℝ} {m U g : Config N → ℝ}
    {Lu : ℝ≥0} (hm : IsMollifier ε m) (hU : LipschitzWith Lu U)
    (hg : Continuous g) (z d : Config N) (hC : 0 ≤ C)
    (hinv : ∀ y (h : ℝ), g (y + h • d) = g y)
    (hbound : ∀ y, ‖y‖ < ε → |g (z-y)| ≤ C) :
    |fderiv ℝ (mollifyConv (fun y => U y * g y) m) z d| ≤
      (Lu : ℝ) * C * ‖d‖ := by
  let H := mollifyConv (fun y => U y * g y) m
  have hc : HasCompactSupport m := mollify_compact hm
  have hcont : Continuous (fun y => U y * g y) := hU.continuous.mul hg
  have hH : ContDiff ℝ 1 H :=
    mollifyConv_contDiff hcont.locallyIntegrable hc (hm.1.of_le (by simp))
  have hd : HasDerivAt (fun h : ℝ => H (z + h • d)) (fderiv ℝ H z d) 0 := by
    have hline : HasDerivAt (fun h : ℝ => z + h • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    exact (hH.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp)
  have hint (x : Config N) : Integrable (fun y => (U (x-y) * g (x-y)) * m y) := by
    have hcont' : Continuous (fun y => (U (x-y) * g (x-y)) * m y) :=
      (hcont.comp (continuous_const.sub continuous_id)).mul hm.1.continuous
    exact hcont'.integrable_of_hasCompactSupport hc.mul_left
  have hdiff (h : ℝ) : ‖H (z + h • d) - H z‖ ≤ ((Lu : ℝ) * C * ‖d‖) * ‖h‖ := by
    simp only [H, mollifyConv_swap, smul_eq_mul]
    rw [← integral_sub (hint _) (hint _)]
    refine (norm_integral_le_integral_norm _).trans ?_
    let K := ((Lu : ℝ) * C * ‖d‖) * ‖h‖
    have hK : 0 ≤ K := by dsimp [K]; positivity
    calc
      _ ≤ ∫ y, K * m y := by
        apply integral_mono ((hint _).sub (hint _)).norm
          ((hm.1.continuous.integrable_of_hasCompactSupport hc).const_mul K)
        intro y
        change ‖U (z+h • d-y) * g (z+h • d-y) * m y - U (z-y) * g (z-y) * m y‖ ≤ K * m y
        by_cases hy : ‖y‖ < ε
        · have heq : z + h • d - y = (z-y) + h • d := by abel
          have hb := hbound y hy
          rw [heq, hinv]
          have he : U (z - y + h • d) * g (z-y) * m y - U (z-y) * g (z-y) * m y =
            (U (z-y+h • d) - U (z-y)) * g (z-y) * m y := by ring
          rw [he, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hm.2.1 _)]
          have hl := hU.dist_le_mul (z-y+h • d) (z-y)
          rw [Real.dist_eq, dist_eq_norm] at hl
          have hsub : z-y+h • d-(z-y) = h • d := by abel
          rw [hsub, norm_smul] at hl
          apply mul_le_mul_of_nonneg_right _ (hm.2.1 _)
          have hm' := mul_le_mul hl hb (abs_nonneg _) (by positivity)
          convert hm' using 1; dsimp [K]; ring
        · simp [hm.2.2.1 y (le_of_not_gt hy)]
      _ = K := by rw [integral_const_mul, hm.2.2.2, mul_one]
  have hnorm := norm_deriv_le_of_lip' (f := fun h : ℝ => H (z+h • d)) (x₀ := 0)
    (C := (Lu : ℝ) * C * ‖d‖) (by positivity) (Eventually.of_forall fun h => by
      simpa using hdiff h)
  rw [hd.deriv, Real.norm_eq_abs] at hnorm
  exact hnorm

/-! ### Lattice periodisation -/

abbrev MollifyLattice (N : ℕ) := Fin N → Fin 3 → ℤ

def mollifyShift (n : MollifyLattice N) : Config N :=
  fun i => (WithLp.toLp 2 (fun a => (n i a : ℝ)), 0)

private theorem mollifyShift_zero : mollifyShift (0 : MollifyLattice N) = 0 := by
  funext i
  apply Prod.ext
  · ext a
    simp [mollifyShift]
  · simp [mollifyShift]

private theorem mollifyShift_add (n k : MollifyLattice N) :
    mollifyShift (n+k) = mollifyShift n + mollifyShift k := by
  funext i
  apply Prod.ext
  · ext a
    change ((n i a + k i a : ℤ) : ℝ) = (n i a : ℝ) + (k i a : ℝ)
    push_cast
    rfl
  · simp [mollifyShift]

local instance (N : ℕ) : AddAction (MollifyLattice N) (Config N) where
  vadd n y := mollifyShift n + y
  zero_vadd y := by change mollifyShift 0 + y = y; rw [mollifyShift_zero, zero_add]
  add_vadd n k y := by
    change mollifyShift (n+k) + y = mollifyShift n + (mollifyShift k + y)
    rw [mollifyShift_add, add_assoc]

local instance (N : ℕ) : MeasurableConstVAdd (MollifyLattice N) (Config N) where
  measurable_const_vadd n := by change Measurable (fun y : Config N => mollifyShift n + y); fun_prop

local instance (N : ℕ) : VAddInvariantMeasure (MollifyLattice N) (Config N) volume where
  measure_preimage_vadd n s hs := by
    change volume ((fun y => mollifyShift n + y) ⁻¹' s) = volume s
    rw [← Measure.map_apply (by fun_prop : Measurable (fun y : Config N => mollifyShift n+y)) hs,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]

private theorem mollify_mem_domain (y : Config N) :
    y ∈ domainConfig Geometry.torus N ↔ ∀ i a, (y i).1 a ∈ Ico (0:ℝ) 1 := by
  simp [domainConfig, Geometry.domain, Geometry.cell, mem_Ico]

/-- Cell decomposition for the full configuration space. -/
private theorem mollify_fundamental :
    IsAddFundamentalDomain (MollifyLattice N) (domainConfig Geometry.torus N) volume := by
  have hmeas : MeasurableSet (domainConfig Geometry.torus N) := by
    have e : domainConfig Geometry.torus N =
        ⋂ i : Fin N, ⋂ a : Fin 3, (fun y : Config N => (y i).1 a) ⁻¹' Ico (0:ℝ) 1 := by
      ext y
      simp [mollify_mem_domain]
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
      (by fun_prop : Measurable (fun y : Config N => (y i).1 a)) measurableSet_Ico
  apply IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet
  intro y
  have hcoord (i : Fin N) (a : Fin 3) : ∃! n : ℤ,
      (y i).1 a + n ∈ Ico (0:ℝ) 1 := by
    let x := (y i).1 a
    refine ⟨⌈-x⌉, ⟨?_, ?_⟩, ?_⟩
    · have := Int.le_ceil (-x)
      change 0 ≤ x + (⌈-x⌉ : ℤ)
      linarith
    · have := Int.ceil_lt_add_one (-x)
      change x + (⌈-x⌉ : ℤ) < 1
      linarith
    · rintro m ⟨h1, h2⟩
      have hc1 := Int.le_ceil (-x)
      have hc2 := Int.ceil_lt_add_one (-x)
      have u1 : (m : ℝ) < (⌈-x⌉ : ℤ) + 1 := by change x + (m:ℝ) < 1 at h2; linarith
      have u2 : ((⌈-x⌉ : ℤ) : ℝ) < m + 1 := by change 0 ≤ x + (m:ℝ) at h1; linarith
      have v1 : m < ⌈-x⌉ + 1 := by exact_mod_cast u1
      have v2 : ⌈-x⌉ < m + 1 := by exact_mod_cast u2
      omega
  choose n hn using fun i a => (hcoord i a).exists
  refine ⟨n, ?_, fun k hk => ?_⟩
  · change mollifyShift n + y ∈ domainConfig Geometry.torus N
    rw [mollify_mem_domain]
    intro i a
    change ((n i a : ℝ) + (y i).1 a) ∈ Ico 0 1
    rw [add_comm]
    exact hn i a
  · change mollifyShift k + y ∈ domainConfig Geometry.torus N at hk
    rw [mollify_mem_domain] at hk
    funext i a
    apply (hcoord i a).unique _ (hn i a)
    have h := hk i a
    change ((k i a : ℝ) + (y i).1 a) ∈ Ico 0 1 at h
    simpa [add_comm] using h

private theorem mollifyCoord_norm (y : Config N) (i : Fin N) (a : Fin 3) :
    |(y i).1 a| ≤ ‖y‖ := by
  refine (PiLp.norm_apply_le ((y i).1) a).trans ?_
  exact (norm_fst_le (y i)).trans (norm_le_pi_norm y i)

private noncomputable def mollifyBox (N : ℕ) (R : ℝ) : Finset (MollifyLattice N) :=
  Fintype.piFinset (fun _ : Fin N => Fintype.piFinset (fun _ : Fin 3 =>
    Finset.Icc (-⌈R⌉ : ℤ) ⌈R⌉))

private theorem mollify_mem_box {R : ℝ} {n : MollifyLattice N}
    (h : ∀ i a, |(n i a : ℝ)| ≤ R) : n ∈ mollifyBox N R := by
  simp only [mollifyBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i a
  have hb := abs_le.mp (h i a)
  have hceil := Int.le_ceil R
  constructor
  · have h1 : ((-⌈R⌉ : ℤ) : ℝ) ≤ (n i a : ℝ) := by push_cast; linarith
    exact_mod_cast h1
  · have h2 : (n i a : ℝ) ≤ (⌈R⌉ : ℤ) := hb.2.trans hceil
    exact_mod_cast h2

/-- Any contributing translate of a kernel restricted to the ball of radius ε
belongs to a fixed finite integer box whenever position coordinates are bounded. -/
private theorem mollify_box_support {V : Type*} [Zero V] {g : Config N → V}
    {ε R : ℝ} (hg : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (z y : Config N) (hy : ∀ i a, |(y i).1 a| ≤ R) {n : MollifyLattice N}
    (hn : n ∉ mollifyBox N (‖z‖ + R + ε)) :
    g (z - (mollifyShift n + y)) = 0 := by
  by_contra hne
  have hnrm : ‖z - (mollifyShift n + y)‖ < ε := lt_of_not_ge (fun h => hne (hg _ h))
  apply hn
  apply mollify_mem_box
  intro i a
  have hx := mollifyCoord_norm (z - (mollifyShift n + y)) i a
  have hz := mollifyCoord_norm z i a
  have hya := hy i a
  change |(z i).1 a - ((n i a : ℝ) + (y i).1 a)| ≤ _ at hx
  rw [abs_le] at hx hz hya ⊢
  constructor <;> linarith

/-- Periodisation of a reflected compact kernel in the position slots. -/
noncomputable def mollifyPeriodize {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    (g : Config N → V) (z y : Config N) : V :=
  ∑' n : MollifyLattice N, g (z - (mollifyShift n + y))

private theorem mollify_periodize_sum {V : Type*} [NormedAddCommGroup V]
    {g : Config N → V} {ε R : ℝ} (hg : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (z y : Config N) (hy : ∀ i a, |(y i).1 a| ≤ R) :
    mollifyPeriodize g z y =
      ∑ n ∈ mollifyBox N (‖z‖+R+ε), g (z-(mollifyShift n+y)) := by
  unfold mollifyPeriodize
  exact tsum_eq_sum (fun n hn => mollify_box_support hg z y hy hn)

private theorem mollify_periodize_local {V : Type*} [NormedAddCommGroup V]
    {g : Config N → V} {ε : ℝ} (hg : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (z y : Config N) :
    (fun y' => mollifyPeriodize g z y') =ᶠ[𝓝 y]
      (fun y' => ∑ n ∈ mollifyBox N (‖z‖+ (‖y‖+1)+ε), g (z-(mollifyShift n+y'))) := by
  filter_upwards [ball_mem_nhds y zero_lt_one] with y' hy'
  apply mollify_periodize_sum hg
  intro i a
  refine (mollifyCoord_norm y' i a).trans ?_
  have hb : ‖y'‖ ≤ ‖y'-y‖ + ‖y‖ := by
    simpa [sub_add_cancel] using norm_add_le (y'-y) y
  have hd := mem_ball.mp hy'
  rw [dist_eq_norm] at hd
  linarith

private theorem mollify_periodize_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Config N → V} {ε : ℝ} (hg0 : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : Config N) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyPeriodize g z) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hlocal := mollify_periodize_local hg0 z y
  apply ContDiffAt.congr_of_eventuallyEq _ hlocal
  apply ContDiff.contDiffAt
  exact ContDiff.sum (fun n hn => hg.comp (by fun_prop))

private theorem mollify_periodize_shift {V : Type*} [NormedAddCommGroup V]
    (g : Config N → V) (z y : Config N) (k : MollifyLattice N) :
    mollifyPeriodize g z (mollifyShift k + y) = mollifyPeriodize g z y := by
  unfold mollifyPeriodize
  calc
    _ = ∑' n : MollifyLattice N, g (z - (mollifyShift (n+k) + y)) := by
      apply tsum_congr
      intro n
      rw [mollifyShift_add, add_assoc]
    _ = _ := (Equiv.addRight k).tsum_eq (fun n : MollifyLattice N => g (z-(mollifyShift n+y)))

private theorem mollify_periodize_periodic (m : Config N → ℝ) (z : Config N) :
    IsPeriodicConfig Geometry.torus N (mollifyPeriodize m z) := by
  intro y i p hp
  change ∀ a, ∃ n : ℤ, p a = n at hp
  choose n hn using hp
  let k : MollifyLattice N := Pi.single i n
  have heq : Function.update y i ((y i).1 + p, (y i).2) = mollifyShift k + y := by
    funext j
    by_cases hj : j = i
    · subst hj
      apply Prod.ext
      · ext a
        simp [mollifyShift, k, PiLp.add_apply, hn, add_comm]
      · simp [mollifyShift]
    · simp [mollifyShift, k, hj]
      rfl
  rw [heq, mollify_periodize_shift]

private theorem mollify_periodic_shift {U : Config N → ℝ}
    (hU : IsPeriodicConfig Geometry.torus N U) (n : MollifyLattice N) (y : Config N) :
    U (mollifyShift n + y) = U y := by
  classical
  let Y (s : Finset (Fin N)) : Config N := fun i =>
    if i ∈ s then (mollifyShift n + y) i else y i
  have hY (s : Finset (Fin N)) : U (Y s) = U y := by
    induction s using Finset.induction_on with
    | empty => simp [Y]
    | insert i s hi ih =>
      let p : Pos := (mollifyShift n i).1
      have hp : p ∈ Geometry.torus.periods := fun a => ⟨n i a, rfl⟩
      have heq : Y (insert i s) = Function.update (Y s) i (((Y s) i).1 + p, ((Y s) i).2) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [Y, hi, mollifyShift, p, add_comm, Prod.add_def]
        · simp [Y, hj]
      rw [heq, hU _ _ _ hp, ih]
  have he : Y Finset.univ = mollifyShift n + y := by
    funext i
    simp [Y]
  rw [← he]
  exact hY Finset.univ

private theorem mollify_periodize_smoothTest {ε : ℝ} {m : Config N → ℝ}
    (hm : IsMollifier ε m) (z : Config N) :
    IsSmoothTest Geometry.torus N (mollifyPeriodize m z) := by
  refine ⟨mollify_periodize_contDiff hm.2.2.1 hm.1 z, mollify_periodize_periodic m z,
    ⟨‖z‖+ε, ?_⟩, ?_⟩
  · rintro y ⟨i, hi⟩
    unfold mollifyPeriodize
    suffices h : ∀ n : MollifyLattice N, m (z-(mollifyShift n+y)) = 0 by simp [h]
    intro n
    apply hm.2.2.1
    have h1 : ‖(y i).2‖ ≤ ‖(z i).2‖ + ‖(z i).2 - (y i).2‖ := by
      simpa [sub_sub_cancel, norm_sub_rev] using norm_sub_le (z i).2 ((z i).2 - (y i).2)
    have h2 : ‖(z i).2‖ ≤ ‖z‖ := (norm_snd_le _).trans (norm_le_pi_norm z i)
    have h3 := (norm_snd_le ((z - (mollifyShift n + y)) i)).trans
      (norm_le_pi_norm (z - (mollifyShift n + y)) i)
    change ‖(z i).2 - (0 + (y i).2)‖ ≤ _ at h3
    rw [zero_add] at h3
    linarith
  · intro h
    cases h

/-- Unfold a periodised test against a continuous periodic multiplier. -/
private theorem mollify_periodize_integral {ε : ℝ} {g U : Config N → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (hU : Continuous U) (hUp : IsPeriodicConfig Geometry.torus N U) (z : Config N) :
    (∫ y in domainConfig Geometry.torus N, U y * mollifyPeriodize g z y) =
      mollifyConv U g z := by
  let box := mollifyBox N (‖z‖ + 1 + ε)
  have hbound (y : Config N) (hy : y ∈ domainConfig Geometry.torus N) :
      ∀ i a, |(y i).1 a| ≤ 1 := by
    intro i a
    have h := (mollify_mem_domain y).mp hy i a
    rw [abs_of_nonneg h.1]
    exact h.2.le
  have hmeas := (mollify_fundamental (N := N)).nullMeasurableSet
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall 0 ε) fun x hx =>
      hg0 x (le_of_lt (by simpa [mem_closedBall_zero_iff, not_le] using hx))
  have hint (n : MollifyLattice N) :
      Integrable (fun y => U y * g (z - (mollifyShift n + y))) := by
    convert mollifyConv_integrable hU hg hgc (z - mollifyShift n) using 1
    funext y
    rw [smul_eq_mul]
    congr 2
    abel
  have hfull := mollify_fundamental.integral_eq_tsum''
    (fun y => U y * g (z-y)) (mollifyConv_integrable hU hg hgc z)
  unfold mollifyConv
  simp only [smul_eq_mul]
  rw [hfull]
  have heq (n : MollifyLattice N) :
      (fun y : Config N => U (n +ᵥ y) * g (z-(n +ᵥ y))) =
      (fun y => U y * g (z - (mollifyShift n + y))) := by
    funext y
    change U (mollifyShift n+y) * _ = _
    rw [mollify_periodic_shift hUp]
    rfl
  simp_rw [heq]
  rw [tsum_eq_sum (s := box)]
  · rw [← integral_finsetSum]
    · apply setIntegral_congr_fun₀ hmeas
      intro y hy
      change U y * mollifyPeriodize g z y = ∑ n ∈ box, U y * g (z-(mollifyShift n+y))
      rw [mollify_periodize_sum hg0 z y (hbound y hy), Finset.mul_sum]
    · intro n hn
      exact (hint n).integrableOn
  · intro n hn
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    rw [mollify_box_support hg0 z y (hbound y hy) hn, mul_zero]

/-- The reflected kernel has a negative first derivative in the reflected variable. -/
private theorem mollify_reflected_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Config N → V} (hg : Differentiable ℝ g) (z : Config N) (n : Config N) (y : Config N) :
    fderiv ℝ (fun y' => g (z-(n+y'))) y = - fderiv ℝ g (z-(n+y)) := by
  have hlin := ((hasFDerivAt_id (𝕜 := ℝ) y).const_add n).const_sub z
  have h := (hg (z-(n+y))).hasFDerivAt.comp y hlin
  change fderiv ℝ (g ∘ fun x => z-(n+id x)) y = _
  rw [h.fderiv]
  ext v
  simp

/-- The same derivative identity holds after periodisation. -/
private theorem mollify_periodize_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Config N → V} {ε : ℝ} (hg : Differentiable ℝ g)
    (hg0 : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (hd0 : ∀ x, ε ≤ ‖x‖ → fderiv ℝ g x = 0)
    (z y : Config N) :
    fderiv ℝ (mollifyPeriodize g z) y = -mollifyPeriodize (fderiv ℝ g) z y := by
  rw [(mollify_periodize_local hg0 z y).fderiv_eq]
  rw [fderiv_fun_sum (A := fun n : MollifyLattice N => fun y' : Config N => g (z-(mollifyShift n+y')))
    (fun n hn => hg.differentiableAt.comp y (by fun_prop))]
  simp_rw [mollify_reflected_fderiv hg]
  rw [Finset.sum_neg_distrib, mollify_periodize_sum hd0 z y
    (R := ‖y‖+1) (fun i a => (mollifyCoord_norm y i a).trans (by linarith))]

private theorem mollify_derivative_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Config N → V} {ε : ℝ} (hg0 : ∀ x, ε ≤ ‖x‖ → g x = 0) {x : Config N}
    (hx : ε < ‖x‖) : fderiv ℝ g x = 0 := by
  apply fderiv_of_notMem_tsupport
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact hg0 y (le_of_lt hy)

/-- A larger closed ball contains the supports of all kernels needed for the generator. -/
private theorem mollify_kernel_supports {ε : ℝ} {m : Config N → ℝ} (hm : IsMollifier ε m) :
    (∀ x, ε + 1 ≤ ‖x‖ → m x = 0) ∧
    (∀ x, ε + 1 ≤ ‖x‖ → fderiv ℝ m x = 0) ∧
    (∀ x, ε + 1 ≤ ‖x‖ → fderiv ℝ (fderiv ℝ m) x = 0) := by
  refine ⟨fun x hx => hm.2.2.1 x (by linarith),
    fun x hx => mollify_derivative_support hm.2.2.1 (by linarith),
    fun x hx => ?_⟩
  apply fderiv_of_notMem_tsupport
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show ε < ‖x‖ by linarith)] with y hy
  exact mollify_derivative_support hm.2.2.1 hy

/-- Use a single reflected kernel in whole space and the lattice-periodised
kernel on the torus. -/
noncomputable def mollifyLift {V : Type*} [NormedAddCommGroup V] (G : Geometry)
    (g : Config N → V) (z y : Config N) : V :=
  match G with
  | .whole => g (z-y)
  | .torus => mollifyPeriodize g z y

private theorem mollify_lift_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Config N → V} {ε : ℝ} (hg : Differentiable ℝ g)
    (hg0 : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (hd0 : ∀ x, ε ≤ ‖x‖ → fderiv ℝ g x = 0)
    (G : Geometry) (z y : Config N) :
    fderiv ℝ (mollifyLift G g z) y = -mollifyLift G (fderiv ℝ g) z y := by
  cases G with
  | whole =>
    change fderiv ℝ (fun x => g (z-x)) y = -fderiv ℝ g (z-y)
    simpa using mollify_reflected_fderiv hg z 0 y
  | torus => exact mollify_periodize_fderiv hg hg0 hd0 z y

private theorem mollify_lift_smoothTest {ε : ℝ} {m : Config N → ℝ}
    (hm : IsMollifier ε m) (z : Config N) (G : Geometry) :
    IsSmoothTest G N (mollifyLift G m z) := by
  cases G with
  | torus => exact mollify_periodize_smoothTest hm z
  | whole =>
    have hvan (y : Config N) (hy : ‖z‖+ε < ‖y‖) :
        m (z-y) = 0 := by
      apply hm.2.2.1
      have h := norm_sub_le z (z-y)
      rw [sub_sub_cancel] at h
      linarith
    refine ⟨hm.1.comp (by fun_prop), ?_, ⟨‖z‖+ε, ?_⟩, fun _ => ⟨‖z‖+ε, ?_⟩⟩
    · intro y i p hp
      change p ∈ ({0} : Set Pos) at hp
      have hp' := Set.mem_singleton_iff.mp hp
      simp [hp', mollifyLift]
    · rintro y ⟨i, hi⟩
      exact hvan y (hi.trans_le ((norm_snd_le (y i)).trans (norm_le_pi_norm y i)))
    · rintro y ⟨i, hi⟩
      exact hvan y (hi.trans_le ((norm_fst_le (y i)).trans (norm_le_pi_norm y i)))

private theorem mollify_lift_integral {ε : ℝ} {g U : Config N → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (hU : Continuous U) (G : Geometry) (hUp : IsPeriodicConfig G N U) (z : Config N) :
    (∫ y in domainConfig G N, U y * mollifyLift G g z y) = mollifyConv U g z := by
  cases G with
  | whole =>
    have hdom : domainConfig Geometry.whole N = univ := by
      simp [domainConfig, Geometry.domain, Geometry.cell]
    simp [hdom, mollifyLift, mollifyConv, smul_eq_mul]
  | torus => exact mollify_periodize_integral hg hg0 hU hUp z

/-- Linear maps commute with periodising a supported kernel, by the finite sum
representation. -/
private theorem mollify_lift_map {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Config N → V} {ε : ℝ}
    (hg : ∀ x, ε ≤ ‖x‖ → g x = 0) (L : V →L[ℝ] W) (G : Geometry) (z y : Config N) :
    L (mollifyLift G g z y) = mollifyLift G (fun x => L (g x)) z y := by
  cases G with
  | whole => rfl
  | torus =>
    simp only [mollifyLift]
    rw [mollify_periodize_sum hg z y (mollifyCoord_norm y),
      mollify_periodize_sum (fun x hx => by rw [hg x hx, map_zero]) z y (mollifyCoord_norm y)]
    rw [map_sum]

private theorem mollify_lift_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Config N → Config N →L[ℝ] V} {ε : ℝ}
    (hg : ∀ x, ε ≤ ‖x‖ → g x = 0) (d : Config N) (G : Geometry) (z y : Config N) :
    mollifyLift G g z y d = mollifyLift G (fun x => g x d) z y :=
  mollify_lift_map hg (ContinuousLinearMap.apply ℝ V d) G z y

private theorem mollify_lift_derivatives {ε : ℝ} {m : Config N → ℝ}
    (hm : IsMollifier ε m) (G : Geometry) (z y : Config N) :
    fderiv ℝ (mollifyLift G m z) y = -mollifyLift G (fderiv ℝ m) z y ∧
      fderiv ℝ (fderiv ℝ (mollifyLift G m z)) y =
        mollifyLift G (fderiv ℝ (fderiv ℝ m)) z y := by
  obtain ⟨h0,h1,h2⟩ := mollify_kernel_supports hm
  have hd := hm.1.differentiable (by simp)
  have hd' : ContDiff ℝ 1 (fderiv ℝ m) := hm.1.fderiv_right (by simp)
  have he : fderiv ℝ (mollifyLift G m z) = -(mollifyLift G (fderiv ℝ m) z) :=
    funext fun y => mollify_lift_fderiv hd h0 h1 G z y
  refine ⟨congrFun he y, ?_⟩
  rw [he, fderiv_neg, mollify_lift_fderiv (hd'.differentiable (by norm_num)) h1 h2 G z y]
  change -(- (mollifyLift G (fderiv ℝ (fderiv ℝ m)) z y)) = _
  exact neg_neg (mollifyLift G (fderiv ℝ (fderiv ℝ m)) z y)

/-- Fixed directions for the coordinate derivatives of the kinetic generator. -/
noncomputable def mollifyX (i : Fin N) (a : Fin 3) : Config N :=
  Dynkin.slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos (EuclideanSpace.single a 1))

noncomputable def mollifyV (i : Fin N) (a : Fin 3) : Config N :=
  Dynkin.slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos (EuclideanSpace.single a 1))

private theorem mollifyV_eq (i : Fin N) (a : Fin 3) :
    mollifyV i a = Dynkin.liftPV (0 : Fin N → Pos) (Pi.single i (EuclideanSpace.single a 1)) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [mollifyV, Dynkin.slotCLM, Dynkin.liftPV]
  · simp [mollifyV, Dynkin.slotCLM, Dynkin.liftPV, h]
    rfl

private theorem mollify_basis_sum (v : Pos) :
    ∑ a : Fin 3, (v a) • EuclideanSpace.single a 1 = v := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h

private theorem mollify_dX_sum (D : Config N →L[ℝ] ℝ) (i : Fin N) (v : Pos) :
    D (Dynkin.slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos v)) =
      ∑ a : Fin 3, v a * D (mollifyX i a) := by
  change (D.comp ((Dynkin.slotCLM i).comp (ContinuousLinearMap.inl ℝ Pos Pos))) v = _
  conv_lhs => rw [← mollify_basis_sum v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

private theorem mollify_dV_sum (D : Config N →L[ℝ] ℝ) (i : Fin N) (v : Pos) :
    D (Dynkin.slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos v)) =
      ∑ a : Fin 3, v a * D (mollifyV i a) := by
  change (D.comp ((Dynkin.slotCLM i).comp (ContinuousLinearMap.inr ℝ Pos Pos))) v = _
  conv_lhs => rw [← mollify_basis_sum v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

private theorem mollify_genReg_basis (I : Interaction) (ρ : ℝ)
    {χ : Config N → ℝ} (hχ : ContDiff ℝ 2 χ) (z : Config N) :
    genReg I N ρ χ z =
      (∑ i : Fin N, ∑ a : Fin 3,
        ((z i).2 a * fderiv ℝ χ z (mollifyX i a) +
          forceReg I N ρ z i a * fderiv ℝ χ z (mollifyV i a))) +
        I.σ * ∑ i : Fin N, ∑ a : Fin 3, fderiv ℝ (fderiv ℝ χ) z (mollifyV i a) (mollifyV i a) := by
  unfold genReg
  rw [Dynkin.genK_eq_closed hχ]
  simp_rw [mollify_dX_sum, mollify_dV_sum, Dynkin.iteratedFDeriv_two_pair,
    ← mollifyV_eq, Finset.sum_add_distrib]

private theorem mollify_genAdj_basis (I : Interaction) (ρ : ℝ)
    {χ : Config N → ℝ} (hχ : ContDiff ℝ 2 χ) (z : Config N) :
    genAdj I N ρ χ z =
      -(∑ i : Fin N, ∑ a : Fin 3,
        ((z i).2 a * fderiv ℝ χ z (mollifyX i a) +
          forceReg I N ρ z i a * fderiv ℝ χ z (mollifyV i a))) +
        I.σ * ∑ i : Fin N, ∑ a : Fin 3, fderiv ℝ (fderiv ℝ χ) z (mollifyV i a) (mollifyV i a) := by
  unfold genAdj
  simp_rw [Dynkin.inner_gradX (hχ.differentiable (by norm_num)),
    Dynkin.inner_gradV (hχ.differentiable (by norm_num))]
  simp_rw [mollify_dX_sum, mollify_dV_sum]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Dynkin.sum_hessian_basis hχ]
  simp_rw [Dynkin.iteratedFDeriv_two_pair, ← mollifyV_eq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- The regularised force is periodic in every position slot. -/
theorem forceReg_periodic_update (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (y : Config N) (i : Fin N) (p : Pos) (hp : p ∈ I.geom.periods) :
    forceReg I N ρ (Function.update y i ((y i).1+p,(y i).2)) = forceReg I N ρ y := by
  funext k
  unfold forceReg
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hkl : l ≠ k := Finset.ne_of_mem_erase hl
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self, Function.update_of_ne hkl]
    rw [show (y k).1 + p - (y l).1 = (y k).1 - (y l).1 + p by abel]
    exact (regKernel_isRegKernel I hρ).periodic _ hp _
  · by_cases hl' : l = i
    · subst hl'
      simp only [Function.update_self, Function.update_of_ne hk]
      rw [show (y k).1 - ((y l).1 + p) = (y k).1 - (y l).1 + (0-p) by abel]
      exact (regKernel_isRegKernel I hρ).periodic _
        (Geometry.sub_mem_periods I.geom (Geometry.zero_mem_periods I.geom) hp) _
    · simp [Function.update_of_ne hk, Function.update_of_ne hl']

private theorem mollify_vel_periodic (G : Geometry) (i : Fin N) (a : Fin 3) :
    IsPeriodicConfig G N (fun y => (y i).2 a) := by
  intro y k p hp
  by_cases h : i = k
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem mollify_force_periodic (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (i : Fin N) (a : Fin 3) :
    IsPeriodicConfig I.geom N (fun y => forceReg I N ρ y i a) := by
  intro y k p hp
  simp only [forceReg_periodic_update I hρ y k p hp]

private theorem mollify_periodic_mul {G : Geometry} {U V : Config N → ℝ}
    (hU : IsPeriodicConfig G N U) (hV : IsPeriodicConfig G N V) :
    IsPeriodicConfig G N (fun y => U y * V y) :=
  fun y i p hp => by simp only [hU y i p hp, hV y i p hp]

private theorem mollify_deriv_integral {ε : ℝ} {m U : Config N → ℝ}
    (hm : IsMollifier ε m) (hU : Continuous U) (z d : Config N) :
    fderiv ℝ (mollifyConv U m) z d =
      mollifyConv U (fun x => fderiv ℝ m x d) z := by
  have hc := mollify_compact hm
  have hmd := hm.1.continuous_fderiv (by simp)
  rw [mollifyConv_fderiv hU.locallyIntegrable hc (hm.1.of_le (by simp))]
  unfold mollifyConv
  rw [ContinuousLinearMap.integral_apply (mollifyConv_integrable hU hmd (hc.fderiv ℝ) z)]
  rfl

private theorem mollify_deriv2_integral {ε : ℝ} {m U : Config N → ℝ}
    (hm : IsMollifier ε m) (hU : Continuous U) (z d : Config N) :
    fderiv ℝ (fderiv ℝ (mollifyConv U m)) z d d =
      mollifyConv U (fun x => fderiv ℝ (fderiv ℝ m) x d d) z := by
  have hc := mollify_compact hm
  have hmd : ContDiff ℝ 1 (fderiv ℝ m) := hm.1.fderiv_right (by simp)
  have he : fderiv ℝ (mollifyConv U m) = mollifyConv U (fderiv ℝ m) :=
    funext (mollifyConv_fderiv hU.locallyIntegrable hc (hm.1.of_le (by simp)))
  rw [he, mollifyConv_fderiv hU.locallyIntegrable (hc.fderiv ℝ) hmd]
  unfold mollifyConv
  rw [ContinuousLinearMap.integral_apply
    (mollifyConv_integrable hU (hmd.continuous_fderiv (by norm_num)) ((hc.fderiv ℝ).fderiv ℝ) z)]
  rw [ContinuousLinearMap.integral_apply]
  · rfl
  · exact (ContinuousLinearMap.apply ℝ (Config N →L[ℝ] ℝ) d).integrable_comp
      (mollifyConv_integrable hU (hmd.continuous_fderiv (by norm_num)) ((hc.fderiv ℝ).fderiv ℝ) z)

private theorem mollify_lift_integrable {ε : ℝ} {g U : Config N → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, ε ≤ ‖x‖ → g x = 0)
    (hU : Continuous U) (G : Geometry) (z : Config N) :
    IntegrableOn (fun y => U y * mollifyLift G g z y) (domainConfig G N) := by
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall 0 ε) fun x hx =>
      hg0 x (le_of_lt (by simpa [mem_closedBall_zero_iff, not_le] using hx))
  cases G with
  | whole => exact (mollifyConv_integrable hU hg hgc z).integrableOn
  | torus =>
    let box := mollifyBox N (‖z‖+1+ε)
    have hI : IntegrableOn (fun y => ∑ n ∈ box, U y * g (z-(mollifyShift n+y)))
        (domainConfig Geometry.torus N) := by
      apply integrable_finsetSum
      intro n _
      have h := mollifyConv_integrable hU hg hgc (z-mollifyShift n)
      have he : (fun y => U y * g (z-(mollifyShift n+y))) =
          (fun y => U y • g (z-mollifyShift n-y)) := by
        funext y
        rw [smul_eq_mul]
        congr 2
        abel
      rw [he]
      exact h.integrableOn
    apply hI.congr_fun_ae
    filter_upwards [ae_restrict_mem₀ (mollify_fundamental (N := N)).nullMeasurableSet] with y hy
    have hb : ∀ i a, |(y i).1 a| ≤ 1 := fun i a => by
      have h := (mollify_mem_domain y).mp hy i a
      rw [abs_of_nonneg h.1]
      exact h.2.le
    change _ = U y * mollifyPeriodize g z y
    rw [mollify_periodize_sum hg0 z y hb, Finset.mul_sum]

private theorem mollify_lift_integral_sum {ι : Type*} (s : Finset ι)
    {ε : ℝ} {g U : ι → Config N → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) (hg0 : ∀ i ∈ s, ∀ x, ε ≤ ‖x‖ → g i x = 0)
    (hU : ∀ i ∈ s, Continuous (U i)) (G : Geometry)
    (hUp : ∀ i ∈ s, IsPeriodicConfig G N (U i)) (z : Config N) :
    (∫ y in domainConfig G N, ∑ i ∈ s, U i y * mollifyLift G (g i) z y) =
      ∑ i ∈ s, mollifyConv (U i) (g i) z := by
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i hi =>
      mollify_lift_integral (hg i hi) (hg0 i hi) (hU i hi) G (hUp i hi) z
  · exact fun i hi => mollify_lift_integrable (hg i hi) (hg0 i hi) (hU i hi) G z

private theorem mollify_dir_norm (i : Fin N) (a : Fin 3) :
    ‖mollifyX i a‖ ≤ 1 ∧ ‖mollifyV i a‖ ≤ 1 := by
  constructor
  · simpa [mollifyX] using Dynkin.norm_slotCLM_inl_le i (EuclideanSpace.single a 1)
  · simpa [mollifyV] using Dynkin.norm_slotCLM_inr_le i (EuclideanSpace.single a 1)

private theorem mollify_vel_commutator {ε : ℝ} {m U : Config N → ℝ} {Lu : ℝ≥0}
    (hε : 0 < ε) (hm : IsMollifier ε m) (hU : LipschitzWith Lu U)
    (z : Config N) (i : Fin N) (a : Fin 3) :
    |mollifyConv (fun y => U y * ((y i).2 a - (z i).2 a))
      (fun x => fderiv ℝ m x (mollifyX i a)) z| ≤ (Lu : ℝ) * ε := by
  let g : Config N → ℝ := fun y => (y i).2 a - (z i).2 a
  have hg : Continuous g := by unfold g; fun_prop
  change |mollifyConv (fun y => U y * g y) _ z| ≤ _
  have hprod : Continuous (fun y => U y * g y) := hU.continuous.mul hg
  rw [← mollify_deriv_integral hm hprod]
  refine (mollify_directional_commutator hm hU hg z (mollifyX i a) hε.le ?_ ?_).trans ?_
  · intro y h
    simp [g, mollifyX, Dynkin.slotCLM]
  · intro y hy
    have h1 : |(y i).2 a| ≤ ‖y‖ :=
      (PiLp.norm_apply_le (y i).2 a).trans ((norm_snd_le (y i)).trans (norm_le_pi_norm y i))
    change |(z i).2 a-(y i).2 a-(z i).2 a| ≤ ε
    rw [show (z i).2 a-(y i).2 a-(z i).2 a = - (y i).2 a by ring, abs_neg]
    exact h1.trans hy.le
  · simpa using mul_le_mul_of_nonneg_left (mollify_dir_norm i a).1 (show 0 ≤ (Lu : ℝ)*ε by positivity)

private theorem mollify_force_commutator (I : Interaction) (ρ : ℝ)
    {ε : ℝ} {m U : Config N → ℝ} {Lu Lf : ℝ≥0}
    (hε : 0 < ε) (hm : IsMollifier ε m) (hU : LipschitzWith Lu U)
    (hLf : LipschitzWith Lf (forceReg I N ρ))
    (z : Config N) (i : Fin N) (a : Fin 3) :
    |mollifyConv (fun y => U y * (forceReg I N ρ y i a - forceReg I N ρ z i a))
      (fun x => fderiv ℝ m x (mollifyV i a)) z| ≤ (Lu : ℝ) * ((Lf : ℝ)*ε) := by
  let g : Config N → ℝ := fun y => forceReg I N ρ y i a - forceReg I N ρ z i a
  have hg : Continuous g := by
    unfold g
    have hf := hLf.continuous
    fun_prop
  change |mollifyConv (fun y => U y * g y) _ z| ≤ _
  have hprod : Continuous (fun y => U y * g y) := hU.continuous.mul hg
  rw [← mollify_deriv_integral hm hprod]
  refine (mollify_directional_commutator hm hU hg z (mollifyV i a)
    (show 0 ≤ (Lf : ℝ)*ε by positivity) ?_ ?_).trans ?_
  · intro y h
    have he : forceReg I N ρ (y+h • mollifyV i a) = forceReg I N ρ y := by
      apply forceReg_congr_pos
      intro k
      by_cases hk : k = i <;> simp [mollifyV, Dynkin.slotCLM,hk]
    simp [g,he]
  · intro y hy
    have h1 := hLf.dist_le_mul (z-y) z
    rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h1
    have h2 : |(forceReg I N ρ (z-y) i - forceReg I N ρ z i) a| ≤
        ‖forceReg I N ρ (z-y) - forceReg I N ρ z‖ :=
      (PiLp.norm_apply_le (forceReg I N ρ (z-y) i - forceReg I N ρ z i) a).trans
        (norm_le_pi_norm (forceReg I N ρ (z-y) - forceReg I N ρ z) i)
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left hy.le (NNReal.coe_nonneg _)))
  · simpa using mul_le_mul_of_nonneg_left (mollify_dir_norm i a).2
       (show 0 ≤ (Lu : ℝ)*((Lf : ℝ)*ε) by positivity)

private abbrev MollifyTerms (N : ℕ) := (Fin N × Fin 3) ⊕ ((Fin N × Fin 3) ⊕ ((Fin N × Fin 3) ⊕ Unit))

private noncomputable def mollifyTerm (m : Config N → ℝ) (p : MollifyTerms N)
    (x : Config N) : ℝ :=
  match p with
  | .inl (i,a) => fderiv ℝ m x (mollifyX i a)
  | .inr (.inl (i,a)) => fderiv ℝ m x (mollifyV i a)
  | .inr (.inr (.inl (i,a))) => fderiv ℝ (fderiv ℝ m) x (mollifyV i a) (mollifyV i a)
  | .inr (.inr (.inr _)) => m x

private noncomputable def mollifyWeight (I : Interaction) (ρ j : ℝ) (η U : Config N → ℝ)
    (p : MollifyTerms N) (y : Config N) : ℝ :=
  match p with
  | .inl (i,a) => U y * (y i).2 a
  | .inr (.inl (i,a)) => U y * forceReg I N ρ y i a
  | .inr (.inr (.inl _)) => I.σ * U y
  | .inr (.inr (.inr _)) => -j * (η y * U y)

private theorem mollifyTerm_X (m : Config N → ℝ) (i : Fin N) (a : Fin 3) :
    mollifyTerm m (.inl (i,a)) = (fun x => fderiv ℝ m x (mollifyX i a)) := rfl
private theorem mollifyTerm_V (m : Config N → ℝ) (i : Fin N) (a : Fin 3) :
    mollifyTerm m (.inr (.inl (i,a))) = (fun x => fderiv ℝ m x (mollifyV i a)) := rfl
private theorem mollifyTerm_D (m : Config N → ℝ) (i : Fin N) (a : Fin 3) :
    mollifyTerm m (.inr (.inr (.inl (i,a)))) =
      (fun x => fderiv ℝ (fderiv ℝ m) x (mollifyV i a) (mollifyV i a)) := rfl
private theorem mollifyTerm_K (m : Config N → ℝ) (u : Unit) :
    mollifyTerm m (.inr (.inr (.inr u))) = m := rfl
private theorem mollifyWeight_X (I : Interaction) (ρ j : ℝ) (η U : Config N → ℝ) (i : Fin N) (a : Fin 3) :
    mollifyWeight I ρ j η U (.inl (i,a)) = (fun x => U x * (x i).2 a) := rfl
private theorem mollifyWeight_V (I : Interaction) (ρ j : ℝ) (η U : Config N → ℝ) (i : Fin N) (a : Fin 3) :
    mollifyWeight I ρ j η U (.inr (.inl (i,a))) = (fun x => U x * forceReg I N ρ x i a) := rfl
private theorem mollifyWeight_D (I : Interaction) (ρ j : ℝ) (η U : Config N → ℝ) (i : Fin N) (a : Fin 3) :
    mollifyWeight I ρ j η U (.inr (.inr (.inl (i,a)))) = (fun x => I.σ * U x) := rfl
private theorem mollifyWeight_K (I : Interaction) (ρ j : ℝ) (η U : Config N → ℝ) (u : Unit) :
    mollifyWeight I ρ j η U (.inr (.inr (.inr u))) = (fun x => -j * (η x * U x)) := rfl

private noncomputable def mollifyRHS (I : Interaction) (ρ j : ℝ) (η m U : Config N → ℝ)
    (z : Config N) : ℝ :=
  ∑ p : MollifyTerms N, mollifyConv (mollifyWeight I ρ j η U p) (mollifyTerm m p) z

private theorem mollify_term_continuous {ε : ℝ} {m : Config N → ℝ} (hm : IsMollifier ε m)
    (p : MollifyTerms N) : Continuous (mollifyTerm m p) := by
  have hc1 := hm.1.continuous_fderiv (by simp)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ m)) :=
    (hm.1.fderiv_right (m := 1) (by simp)).continuous_fderiv (by norm_num)
  rcases p with ⟨i,a⟩ | (⟨i,a⟩ | (⟨i,a⟩ | u))
  · exact hc1.clm_apply continuous_const
  · exact hc1.clm_apply continuous_const
  · exact (hc2.clm_apply continuous_const).clm_apply continuous_const
  · exact hm.1.continuous

private theorem mollify_term_support {ε : ℝ} {m : Config N → ℝ} (hm : IsMollifier ε m)
    (p : MollifyTerms N) (x : Config N) (hx : ε+1 ≤ ‖x‖) : mollifyTerm m p x = 0 := by
  obtain ⟨h0,h1,h2⟩ := mollify_kernel_supports hm
  rcases p with ⟨i,a⟩ | (⟨i,a⟩ | (⟨i,a⟩ | u)) <;>
    simp [mollifyTerm,h0 x hx,h1 x hx,h2 x hx]

private theorem mollify_weight_periodic (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (j : ℝ) {η U : Config N → ℝ} (hηp : IsPeriodicConfig I.geom N η)
    (hUp : IsPeriodicConfig I.geom N U) (p : MollifyTerms N) :
    IsPeriodicConfig I.geom N (mollifyWeight I ρ j η U p) := by
  rcases p with ⟨i,a⟩ | (⟨i,a⟩ | (⟨i,a⟩ | u))
  · exact mollify_periodic_mul hUp (mollify_vel_periodic I.geom i a)
  · exact mollify_periodic_mul hUp (mollify_force_periodic I hρ i a)
  · exact mollify_periodic_mul (fun _ _ _ _ => rfl) hUp
  · exact mollify_periodic_mul (fun _ _ _ _ => rfl) (mollify_periodic_mul hηp hUp)

private theorem mollify_weight_joint (I : Interaction) (ρ j : ℝ) {t : ℝ} {η : Config N → ℝ}
    {U : ℝ → Config N → ℝ} (hη : Continuous η) (hF : Continuous (forceReg I N ρ))
    (hU : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 t ×ˢ univ))
    (p : MollifyTerms N) :
    ContinuousOn (fun q : ℝ × Config N => mollifyWeight I ρ j η (U q.1) p q.2)
      (Icc 0 t ×ˢ univ) := by
  rcases p with ⟨i,a⟩ | (⟨i,a⟩ | (⟨i,a⟩ | u))
  · exact hU.mul (by fun_prop)
  · exact hU.mul (by fun_prop)
  · exact continuousOn_const.mul hU
  · exact continuousOn_const.mul ((hη.comp continuous_snd).continuousOn.mul hU)

private theorem mollify_weight_continuous (I : Interaction) (ρ j : ℝ) {η U : Config N → ℝ}
    (hη : Continuous η) (hF : Continuous (forceReg I N ρ)) (hU : Continuous U)
    (p : MollifyTerms N) : Continuous (mollifyWeight I ρ j η U p) := by
  rcases p with ⟨i,a⟩ | (⟨i,a⟩ | (⟨i,a⟩ | u))
  · exact hU.mul (by fun_prop)
  · exact hU.mul (by fun_prop)
  · exact continuous_const.mul hU
  · exact continuous_const.mul (hη.mul hU)

private theorem mollify_rhs_pointwise (I : Interaction) (ρ j : ℝ) {ε : ℝ}
    {m : Config N → ℝ} (hm : IsMollifier ε m) (η U : Config N → ℝ) (z y : Config N) :
    U y * (genAdj I N ρ (mollifyLift I.geom m z) y - j * η y * mollifyLift I.geom m z y) =
      ∑ p : MollifyTerms N, mollifyWeight I ρ j η U p y * mollifyLift I.geom (mollifyTerm m p) z y := by
  obtain ⟨h0,h1,h2⟩ := mollify_kernel_supports hm
  obtain ⟨hd1,hd2⟩ := mollify_lift_derivatives hm I.geom z y
  have hχ : ContDiff ℝ 2 (mollifyLift I.geom m z) :=
    (mollify_lift_smoothTest hm z I.geom).1.of_le (by simp)
  rw [mollify_genAdj_basis I ρ hχ, hd1, hd2]
  have hn (d : Config N) : (-mollifyLift I.geom (fderiv ℝ m) z y) d =
    -(mollifyLift I.geom (fderiv ℝ m) z y d) := rfl
  simp only [hn]
  have he1 (d : Config N) :
      mollifyLift I.geom (fderiv ℝ m) z y d =
        mollifyLift I.geom (fun x => fderiv ℝ m x d) z y := mollify_lift_apply h1 d I.geom z y
  have he2 (d : Config N) : mollifyLift I.geom (fderiv ℝ (fderiv ℝ m)) z y d d =
      mollifyLift I.geom (fun x => fderiv ℝ (fderiv ℝ m) x d d) z y := by
    rw [mollify_lift_apply h2 d I.geom z y]
    exact mollify_lift_apply (fun x hx => by rw [h2 x hx]; rfl) d I.geom z y
  simp only [he1, he2]
  simp only [MollifyTerms, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    mollifyWeight_X,mollifyWeight_V,mollifyWeight_D,mollifyWeight_K,
    mollifyTerm_X,mollifyTerm_V,mollifyTerm_D,mollifyTerm_K]
  simp only [mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_sub, mul_add,
    Finset.mul_sum, mul_assoc, neg_add_rev, neg_neg]
  ring

private theorem mollify_rhs_integral (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) (j : ℝ)
    {ε : ℝ} {m η U : Config N → ℝ} (hm : IsMollifier ε m) (hη : Continuous η)
    (hηp : IsPeriodicConfig I.geom N η) (hU : Continuous U) (hUp : IsPeriodicConfig I.geom N U)
    (hF : Continuous (forceReg I N ρ)) (z : Config N) :
    (∫ y in domainConfig I.geom N, U y *
      (genAdj I N ρ (mollifyLift I.geom m z) y - j * η y * mollifyLift I.geom m z y)) =
      mollifyRHS I ρ j η m U z := by
  simp_rw [mollify_rhs_pointwise I ρ j hm η U z]
  exact mollify_lift_integral_sum Finset.univ (fun p _ => mollify_term_continuous hm p)
    (fun p _ => mollify_term_support hm p)
    (fun p _ => mollify_weight_continuous I ρ j hη hF hU p) I.geom
    (fun p _ => mollify_weight_periodic I hρ j hηp hUp p) z

private theorem mollify_conv_const_mul (c : ℝ) (U g : Config N → ℝ) (z : Config N) :
    mollifyConv (fun x => c * U x) g z = c * mollifyConv U g z := by
  unfold mollifyConv
  simp_rw [smul_eq_mul, mul_assoc]
  rw [integral_const_mul]

private theorem mollify_conv_comm (U b g : Config N → ℝ) (z : Config N)
    (hU : Continuous U) (hb : Continuous b) (hg : Continuous g) (hgc : HasCompactSupport g) :
    mollifyConv (fun y => U y * b y) g z - b z * mollifyConv U g z =
      mollifyConv (fun y => U y * (b y - b z)) g z := by
  rw [← mollify_conv_const_mul (b z)]
  unfold mollifyConv
  have h1 : Continuous (fun y => U y * b y) := hU.mul hb
  have h2 : Continuous (fun y => b z * U y) := continuous_const.mul hU
  rw [← integral_sub (mollifyConv_integrable h1 hg hgc z)
    (mollifyConv_integrable h2 hg hgc z)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [smul_eq_mul]
  ring

private theorem mollify_rhs_explicit (I : Interaction) (ρ j : ℝ) (η m U : Config N → ℝ)
    (z : Config N) :
    mollifyRHS I ρ j η m U z =
      (∑ i : Fin N, ∑ a : Fin 3,
        (mollifyConv (fun y => U y * (y i).2 a) (fun x => fderiv ℝ m x (mollifyX i a)) z +
         mollifyConv (fun y => U y * forceReg I N ρ y i a) (fun x => fderiv ℝ m x (mollifyV i a)) z)) +
      I.σ * (∑ i : Fin N, ∑ a : Fin 3, mollifyConv U
        (fun x => fderiv ℝ (fderiv ℝ m) x (mollifyV i a) (mollifyV i a)) z) -
      j * conv m (fun y => η y * U y) z := by
  unfold mollifyRHS
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, mollifyWeight_X,mollifyWeight_V,mollifyWeight_D,mollifyWeight_K,
    mollifyTerm_X,mollifyTerm_V,mollifyTerm_D,mollifyTerm_K,
    Finset.sum_add_distrib, mollify_conv_const_mul, Finset.mul_sum, conv_eq_mollifyConv]
  ring

private theorem mollify_rhs_joint (I : Interaction) (ρ j : ℝ) {ε t : ℝ} {m η : Config N → ℝ}
    {U : ℝ → Config N → ℝ} (hm : IsMollifier ε m) (hη : Continuous η)
    (hF : Continuous (forceReg I N ρ))
    (hU : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 t ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × Config N => mollifyRHS I ρ j η m (U q.1) q.2)
      (Icc 0 t ×ˢ univ) := by
  unfold mollifyRHS
  apply continuousOn_finsetSum
  intro p hp
  exact mollifyConv_joint (t := t) (U := fun r => mollifyWeight I ρ j η (U r) p)
    (mollify_weight_joint I ρ j hη hF hU p)
    (mollify_term_continuous hm p)
    (HasCompactSupport.intro (isCompact_closedBall 0 (ε+1)) fun x hx =>
      mollify_term_support hm p x
        (le_of_lt (by simpa [mem_closedBall_zero_iff, not_le] using hx)))

private theorem mollify_rhs_commutator_bound (I : Interaction) (ρ j : ℝ)
    {ε : ℝ} {m η U : Config N → ℝ} {Lf Lu : ℝ≥0}
    (hε : 0 < ε) (hm : IsMollifier ε m) (hU : LipschitzWith Lu U)
    (hLf : LipschitzWith Lf (forceReg I N ρ)) (z : Config N) :
    |mollifyRHS I ρ j η m U z - (genReg I N ρ (conv m U) z -
      j * conv m (fun y => η y * U y) z)| ≤
      (3 * N * ((Lu : ℝ) + (Lu : ℝ) * (Lf : ℝ))) * ε := by
  have hc := mollify_compact hm
  have hcont := hU.continuous
  have hcd : ContDiff ℝ 2 (conv m U) := by
    rw [conv_eq_mollifyConv]
    exact mollifyConv_contDiff hcont.locallyIntegrable hc (hm.1.of_le (by simp))
  have hmd := hm.1.continuous_fderiv (by simp)
  rw [mollify_rhs_explicit, mollify_genReg_basis I ρ hcd]
  simp_rw [conv_eq_mollifyConv m U, mollify_deriv_integral hm hcont, mollify_deriv2_integral hm hcont]
  let A (i : Fin N) (a : Fin 3) := mollifyConv (fun y => U y * ((y i).2 a - (z i).2 a))
      (fun x => fderiv ℝ m x (mollifyX i a)) z
  let B (i : Fin N) (a : Fin 3) := mollifyConv (fun y => U y *
      (forceReg I N ρ y i a - forceReg I N ρ z i a))
      (fun x => fderiv ℝ m x (mollifyV i a)) z
  have hA (i : Fin N) (a : Fin 3) :
      mollifyConv (fun y => U y * (y i).2 a) (fun x => fderiv ℝ m x (mollifyX i a)) z -
        (z i).2 a * mollifyConv U (fun x => fderiv ℝ m x (mollifyX i a)) z = A i a :=
    mollify_conv_comm U (fun y => (y i).2 a) _ z hcont (by fun_prop)
      (hmd.clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have hB (i : Fin N) (a : Fin 3) :
      mollifyConv (fun y => U y * forceReg I N ρ y i a) (fun x => fderiv ℝ m x (mollifyV i a)) z -
        forceReg I N ρ z i a * mollifyConv U (fun x => fderiv ℝ m x (mollifyV i a)) z = B i a := by
    have hf := hLf.continuous
    exact mollify_conv_comm U (fun y => forceReg I N ρ y i a) _ z hcont (by fun_prop)
      (hmd.clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have he : (∑ i : Fin N, ∑ a : Fin 3, (A i a + B i a)) =
      ((∑ i : Fin N, ∑ a : Fin 3, (mollifyConv
        (fun y => U y * (y i).2 a) (fun x => fderiv ℝ m x (mollifyX i a)) z +
        mollifyConv (fun y => U y * forceReg I N ρ y i a) (fun x => fderiv ℝ m x (mollifyV i a)) z)) -
      (∑ i : Fin N, ∑ a : Fin 3,
        ((z i).2 a * mollifyConv U (fun x => fderiv ℝ m x (mollifyX i a)) z +
        forceReg I N ρ z i a * mollifyConv U (fun x => fderiv ℝ m x (mollifyV i a)) z))) := by
    simp_rw [← hA, ← hB, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  calc
    _ = |∑ i : Fin N, ∑ a : Fin 3, (A i a + B i a)| := by congr 1; rw [he]; ring
    _ ≤ _ := ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hs (i : Fin N) : |∑ a : Fin 3, (A i a + B i a)| ≤
      3 * ((Lu : ℝ)*ε + (Lu : ℝ)*((Lf : ℝ)*ε)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ a : Fin 3, ((Lu : ℝ)*ε + (Lu : ℝ)*((Lf : ℝ)*ε)) :=
        Finset.sum_le_sum fun a _ => (abs_add_le _ _).trans (add_le_add
          (mollify_vel_commutator hε hm hU z i a)
          (mollify_force_commutator I ρ hε hm hU hLf z i a))
      _ = _ := by simp; ring
  calc
    _ ≤ ∑ i : Fin N, (3*((Lu : ℝ)*ε+(Lu : ℝ)*((Lf : ℝ)*ε))) :=
      Finset.sum_le_sum fun i _ => hs i
    _ = _ := by simp; ring

private theorem mollify_genReg_joint (I : Interaction) (ρ : ℝ)
    {ε t : ℝ} {m : Config N → ℝ} {U : ℝ → Config N → ℝ}
    (hm : IsMollifier ε m) (hF : Continuous (forceReg I N ρ))
    (hUc : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 t ×ˢ univ))
    (hU : ∀ r ∈ Icc 0 t, Continuous (U r)) :
    ContinuousOn (fun q : ℝ × Config N => genReg I N ρ (conv m (U q.1)) q.2)
      (Icc 0 t ×ˢ univ) := by
  have hc := mollify_compact hm
  have hd1 := hm.1.continuous_fderiv (by simp)
  have hd2 : Continuous (fderiv ℝ (fderiv ℝ m)) :=
    (hm.1.fderiv_right (m := 1) (by simp)).continuous_fderiv (by norm_num)
  let G (q : ℝ × Config N) :=
    (∑ i : Fin N, ∑ a : Fin 3, ((q.2 i).2 a *
      mollifyConv (U q.1) (fun x => fderiv ℝ m x (mollifyX i a)) q.2 +
      forceReg I N ρ q.2 i a *
      mollifyConv (U q.1) (fun x => fderiv ℝ m x (mollifyV i a)) q.2)) +
      I.σ * ∑ i : Fin N, ∑ a : Fin 3, mollifyConv (U q.1)
        (fun x => fderiv ℝ (fderiv ℝ m) x (mollifyV i a) (mollifyV i a)) q.2
  have hG : ContinuousOn G (Icc 0 t ×ˢ univ) := by
    unfold G
    apply ContinuousOn.add (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun a _ => ?_)
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun a _ => ?_))
    · refine ContinuousOn.add (ContinuousOn.mul (by fun_prop) ?_)
        (ContinuousOn.mul (by fun_prop) ?_)
      · exact mollifyConv_joint hUc (hd1.clm_apply continuous_const) (hc.fderiv_apply ℝ _)
      · exact mollifyConv_joint hUc (hd1.clm_apply continuous_const) (hc.fderiv_apply ℝ _)
    · have h2c' : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ m) x (mollifyV i a) (mollifyV i a)) := by
        apply HasCompactSupport.intro (isCompact_closedBall 0 (ε+1))
        intro x hx
        have hb := (mollify_kernel_supports hm).2.2 x (le_of_lt (by simpa [mem_closedBall_zero_iff, not_le] using hx))
        rw [hb]
        rfl
      exact mollifyConv_joint hUc ((hd2.clm_apply continuous_const).clm_apply continuous_const) h2c'
  apply hG.congr
  intro q hq
  have hu := hU q.1 hq.1
  have hcd : ContDiff ℝ 2 (conv m (U q.1)) := by
    rw [conv_eq_mollifyConv]
    exact mollifyConv_contDiff hu.locallyIntegrable hc (hm.1.of_le (by simp))
  change genReg I N ρ (conv m (U q.1)) q.2 = G q
  rw [mollify_genReg_basis I ρ hcd, conv_eq_mollifyConv]
  simp_rw [mollify_deriv_integral hm hu, mollify_deriv2_integral hm hu]
  rfl

section backward

variable (I : Interaction) {ρ : ℝ}


theorem mollify_backward (hρ : 0 < ρ) (W : Measure C(ℝ≥0, Pos)) (j : ℝ) (hj : 0 ≤ j) (η ψ : Config N → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hηc : Continuous η) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hηp : IsPeriodicConfig I.geom N η)
    (U : ℝ → Config N → ℝ) (Lf Lu : ℝ≥0) (hLf : LipschitzWith Lf (VPFPChaos.forceReg I N ρ))
    (hUb : ∃ B, ∀ r z, |U r z| ≤ B) (hUp : ∀ r, IsPeriodicConfig I.geom N (U r))
    (hUc : ContinuousOn (fun q : ℝ × Config N => U q.1 q.2) (Icc 0 t ×ˢ univ)) (hUL : ∀ r ∈ Icc (0 : ℝ) t, LipschitzWith Lu (U r))
    (hU0 : ∀ z, U 0 z = ψ z)
    (hweak : ∀ χ : Config N → ℝ, IsSmoothTest I.geom N χ → ∀ r ∈ Icc (0 : ℝ) t,
      (∫ z in domainConfig I.geom N, U r z * χ z) - ∫ z in domainConfig I.geom N, ψ z * χ z
        = ∫ a in (0 : ℝ)..r, ∫ z in domainConfig I.geom N, U a z * (genAdj I N ρ χ z - j * η z * χ z)) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (ε : ℝ) (m : Config N → ℝ), 0 < ε → ε < 1 / 2 → IsMollifier ε m →
      ∃ du e : ℝ → Config N → ℝ,
        (∀ r ∈ Icc (0 : ℝ) t, ContDiff ℝ (⊤ : ℕ∞) (conv m (U r))) ∧
        (∀ z, ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun r' => conv m (U r') z) (du r z) (Icc (0 : ℝ) t) r) ∧
        ContinuousOn (fun q : ℝ × Config N => du q.1 q.2) (Icc 0 t ×ˢ univ) ∧
        ContinuousOn (fun q : ℝ × Config N => genReg I N ρ (conv m (U q.1)) q.2) (Icc 0 t ×ˢ univ) ∧
        (∀ r ∈ Icc (0 : ℝ) t, ∀ z, du r z = genReg I N ρ (conv m (U r)) z - j * conv m (fun y => η y * U r y) z + e r z) ∧
        (∀ r z, |e r z| ≤ Cc * ε) := by
  refine ⟨3 * N * ((Lu : ℝ) + (Lu : ℝ) * (Lf : ℝ)), by positivity, ?_⟩
  intro ε m hε hε' hm
  let du (r : ℝ) (z : Config N) := mollifyRHS I ρ j η m (U r) z
  let e (r : ℝ) (z : Config N) := if r ∈ Icc 0 t then
    du r z - (genReg I N ρ (conv m (U r)) z - j * conv m (fun y => η y * U r y) z) else 0
  have hUs (r : ℝ) (hr : r ∈ Icc 0 t) : Continuous (U r) := (hUL r hr).continuous
  have hψ : Continuous ψ := by
    have he : ψ = U 0 := funext fun z => (hU0 z).symm
    rw [he]
    exact hUs 0 ⟨le_rfl,ht⟩
  have hψp : IsPeriodicConfig I.geom N ψ := by
    have he : ψ = U 0 := funext fun z => (hU0 z).symm
    rw [he]
    exact hUp 0
  have hdu : ContinuousOn (fun q : ℝ × Config N => du q.1 q.2) (Icc 0 t ×ˢ univ) :=
    mollify_rhs_joint I ρ j hm hηc hLf.continuous hUc
  have hidentity (z : Config N) (r : ℝ) (hr : r ∈ Icc 0 t) :
      conv m (U r) z = conv m ψ z + ∫ a in (0:ℝ)..r, du a z := by
    have hw := hweak (mollifyLift I.geom m z) (mollify_lift_smoothTest hm z I.geom) r hr
    rw [mollify_lift_integral hm.1.continuous hm.2.2.1 (hUs r hr) I.geom (hUp r) z,
      mollify_lift_integral hm.1.continuous hm.2.2.1 hψ I.geom hψp z] at hw
    rw [← conv_eq_mollifyConv, ← conv_eq_mollifyConv] at hw
    have heq : (∫ a in (0:ℝ)..r, ∫ y in domainConfig I.geom N,
        U a y * (genAdj I N ρ (mollifyLift I.geom m z) y - j * η y * mollifyLift I.geom m z y)) =
        ∫ a in (0:ℝ)..r, du a z := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le hr.1] at ha
      have ha' : a ∈ Icc 0 t := ⟨ha.1,ha.2.trans hr.2⟩
      exact mollify_rhs_integral I hρ j hm hηc hηp (hUs a ha') (hUp a) hLf.continuous z
    rw [heq] at hw
    linarith
  refine ⟨du,e,?_,?_,hdu,mollify_genReg_joint I ρ hm hLf.continuous hUc hUs,?_,?_⟩
  · intro r hr
    rw [conv_eq_mollifyConv]
    exact mollifyConv_contDiff (hUs r hr).locallyIntegrable (mollify_compact hm) hm.1
  · intro z r hr
    have hp : Continuous (fun a : ℝ => (a,z)) := by fun_prop
    have hc : ContinuousOn (fun a => du a z) (Icc 0 t) :=
      hdu.comp hp.continuousOn (fun a ha => ⟨ha,mem_univ _⟩)
    have hd := (hasDerivWithinAt_integral_Icc hc hr).const_add (conv m ψ z)
    exact hd.congr (fun a ha => hidentity z a ha) (hidentity z r hr)
  · intro r hr z
    simp only [e, ite_eq_left hr]
    ring
  · intro r z
    by_cases hr : r ∈ Icc 0 t
    · simp only [e,ite_eq_left hr,du]
      exact mollify_rhs_commutator_bound I ρ j hε hm (hUL r hr) hLf z
    · simp only [e,ite_eq_right hr,abs_zero]
      positivity

end backward

end VPFPChaos
