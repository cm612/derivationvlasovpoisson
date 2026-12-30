module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- G5 `rvs_l1`.  Probability spaces `(Ω N, G N)`, a density `R N ≥ 0` with `∫ R N dG N = 1`
(so `F N = R N • G N`; `F N(A) = ∫_A R N dG N`), and `V N ≥ 0` integrable with `∫ V N → 1`.
If `F N{ε R N < |V N − R N|} → 0` for every `ε > 0` then `∫ |V N − R N| dG N → 0`. -/
theorem rvs_l1 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (G : (N : ℕ) → Measure (Ω N)) [∀ N, IsProbabilityMeasure (G N)]
    (R V : (N : ℕ) → Ω N → ℝ)
    (hR_meas : ∀ N, Measurable (R N)) (hR_nonneg : ∀ N ω, 0 ≤ R N ω)
    (hR_int : ∀ N, ∫ ω, R N ω ∂(G N) = 1)
    (hV_meas : ∀ N, Measurable (V N)) (hV_nonneg : ∀ N ω, 0 ≤ V N ω)
    (hV_int : ∀ N, Integrable (V N) (G N))
    (hV_lim : Tendsto (fun N => ∫ ω, V N ω ∂(G N)) atTop (𝓝 1))
    (hF : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N => ∫ ω in {ω | ε * R N ω < |V N ω - R N ω|}, R N ω ∂(G N)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ ω, |V N ω - R N ω| ∂(G N)) atTop (𝓝 0) := by
  have hRi : ∀ N, Integrable (R N) (G N) := by
    intro N
    by_contra h
    have := hR_int N
    rw [integral_undef h] at this
    norm_num at this
  -- the minimum
  set m : (N : ℕ) → ℝ := fun N => ∫ ω, min (V N ω) (R N ω) ∂(G N) with hm_def
  have hmi : ∀ N, Integrable (fun ω => min (V N ω) (R N ω)) (G N) := by
    intro N
    refine Integrable.mono' (hRi N) (((hV_meas N).min (hR_meas N)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hV_nonneg N ω) (hR_nonneg N ω))]
    exact min_le_right _ _
  have hm_le : ∀ N, m N ≤ 1 := by
    intro N
    have := integral_mono (hmi N) (hRi N) (fun ω => min_le_right (V N ω) (R N ω))
    rw [hR_int N] at this
    exact this
  have hm_nonneg : ∀ N, 0 ≤ m N := fun N =>
    integral_nonneg fun ω => le_min (hV_nonneg N ω) (hR_nonneg N ω)
  -- lower bound: m N ≥ (1 - ε) (1 - b N ε)
  have hlow : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N,
      1 - ε - ∫ ω in {ω | ε * R N ω < |V N ω - R N ω|}, R N ω ∂(G N) ≤ m N := by
    intro ε hε0 hε1 N
    have hAm : MeasurableSet {ω | (1 - ε) * R N ω ≤ V N ω} :=
      measurableSet_le (measurable_const.mul (hR_meas N)) (hV_meas N)
    have hBm : MeasurableSet {ω | ε * R N ω < |V N ω - R N ω|} :=
      measurableSet_lt (measurable_const.mul (hR_meas N))
        (continuous_abs.measurable.comp ((hV_meas N).sub (hR_meas N)))
    -- (1-ε) ∫_A R ≤ ∫_A min(V,R) ≤ m N
    have h1 : ∫ ω in {ω | (1 - ε) * R N ω ≤ V N ω}, min (V N ω) (R N ω) ∂(G N)
        ≤ m N :=
      setIntegral_le_integral (hmi N) (Eventually.of_forall fun ω =>
        le_min (hV_nonneg N ω) (hR_nonneg N ω))
    have h2 : ∫ ω in {ω | (1 - ε) * R N ω ≤ V N ω}, (1 - ε) * R N ω ∂(G N)
        ≤ ∫ ω in {ω | (1 - ε) * R N ω ≤ V N ω}, min (V N ω) (R N ω) ∂(G N) :=
      setIntegral_mono_on ((hRi N).const_mul (1 - ε)).integrableOn (hmi N).integrableOn
        hAm (fun ω hω => le_min hω (by
          have := hR_nonneg N ω
          show (1 - ε) * R N ω ≤ R N ω
          nlinarith))
    rw [integral_const_mul] at h2
    -- complement of A is contained in B
    have hsplit := integral_add_compl hAm (hRi N)
    have hcompl : ∫ ω in {ω | (1 - ε) * R N ω ≤ V N ω}ᶜ, R N ω ∂(G N)
        ≤ ∫ ω in {ω | ε * R N ω < |V N ω - R N ω|}, R N ω ∂(G N) := by
      refine setIntegral_mono_set (hRi N).integrableOn
        (Eventually.of_forall fun ω => hR_nonneg N ω) (Eventually.of_forall fun ω hω => ?_)
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
      simp only [Set.mem_setOf_eq]
      have := le_abs_self (R N ω - V N ω)
      rw [abs_sub_comm]
      nlinarith [hR_nonneg N ω]
    have hb0 : 0 ≤ ∫ ω in {ω | ε * R N ω < |V N ω - R N ω|}, R N ω ∂(G N) :=
      setIntegral_nonneg hBm (fun ω _ => hR_nonneg N ω)
    rw [hR_int N] at hsplit
    have hA0 : 1 - ∫ ω in {ω | ε * R N ω < |V N ω - R N ω|}, R N ω ∂(G N)
        ≤ ∫ ω in {ω | (1 - ε) * R N ω ≤ V N ω}, R N ω ∂(G N) := by linarith
    nlinarith
  have hm_lim : Tendsto m atTop (𝓝 1) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      have hη : 0 < 1 - a := by linarith
      have hε0 : 0 < min ((1 - a) / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      have hε1 : min ((1 - a) / 2) (1 / 2) < 1 :=
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hεη : min ((1 - a) / 2) (1 / 2) ≤ (1 - a) / 2 := min_le_left _ _
      filter_upwards [(hF _ hε0).eventually (gt_mem_nhds (show (0:ℝ) < (1 - a) / 2 by linarith))]
        with N hN
      have := hlow _ hε0 hε1 N
      show a < m N
      linarith
    · intro b hb
      exact Eventually.of_forall fun N => lt_of_le_of_lt (hm_le N) hb
  have key : ∀ N, ∫ ω, |V N ω - R N ω| ∂(G N) = ∫ ω, V N ω ∂(G N) + 1 - 2 * m N := by
    intro N
    have hid : ∀ ω, |V N ω - R N ω| = (V N ω + R N ω) - 2 * min (V N ω) (R N ω) := by
      intro ω
      rcases le_total (V N ω) (R N ω) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        ring
    have hfun : (fun ω => |V N ω - R N ω|)
        = fun ω => (V N ω + R N ω) - 2 * min (V N ω) (R N ω) := funext hid
    have hI1 : Integrable (fun ω => V N ω + R N ω) (G N) := (hV_int N).add (hRi N)
    have hI2 : Integrable (fun ω => 2 * min (V N ω) (R N ω)) (G N) := (hmi N).const_mul 2
    rw [hfun, integral_sub hI1 hI2, integral_add (hV_int N) (hRi N), integral_const_mul,
      hR_int N]
  have hfinal : Tendsto (fun N => ∫ ω, V N ω ∂(G N) + 1 - 2 * m N) atTop
      (𝓝 (1 + 1 - 2 * 1)) :=
    (hV_lim.add_const 1).sub (hm_lim.const_mul 2)
  have hkey : (fun N => ∫ ω, |V N ω - R N ω| ∂(G N))
      = fun N => ∫ ω, V N ω ∂(G N) + 1 - 2 * m N := funext key
  rw [hkey]
  convert hfinal using 2
  norm_num

end RieszChaos.ProofsB
