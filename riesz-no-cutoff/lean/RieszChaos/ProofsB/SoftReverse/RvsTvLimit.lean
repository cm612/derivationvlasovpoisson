module

public import RieszChaos.ProofsB.SoftReverse.RvsTv
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Order.Filter.Tendsto

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- One-step error bound for `rvs_tv_limit`: the difference of the two `∫ (1 - ·)₊`
functionals is at most `∫|R - V| + ∫|E[V|𝓕] - Y|`. -/
lemma rvs_tv_error_bound {Ω : Type*} (𝓕 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (G : Measure Ω) [IsProbabilityMeasure G] (h𝓕 : 𝓕 ≤ mΩ) (R V Y : Ω → ℝ)
    (hR : Integrable R G) (hV : Integrable V G) (hY : Integrable Y G) :
    |∫ ω, max (1 - condExp 𝓕 G R ω) 0 ∂G - ∫ ω, max (1 - Y ω) 0 ∂G|
      ≤ ∫ ω, |R ω - V ω| ∂G + ∫ ω, |condExp 𝓕 G V ω - Y ω| ∂G := by
  have hai : Integrable (condExp 𝓕 G R) G := integrable_condExp
  have hbi : Integrable (condExp 𝓕 G V) G := integrable_condExp
  have hfa : Integrable (fun ω => max (1 - condExp 𝓕 G R ω) 0) G :=
    ((integrable_const (1:ℝ)).sub hai).pos_part
  have hfY : Integrable (fun ω => max (1 - Y ω) 0) G :=
    ((integrable_const (1:ℝ)).sub hY).pos_part
  -- |∫ f − ∫ g| ≤ ∫ |a − Y|
  have h1 : |∫ ω, max (1 - condExp 𝓕 G R ω) 0 ∂G - ∫ ω, max (1 - Y ω) 0 ∂G|
      ≤ ∫ ω, |condExp 𝓕 G R ω - Y ω| ∂G := by
    rw [← integral_sub hfa hfY]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono ((hfa.sub hfY).abs) ((hai.sub hY).abs) fun ω => ?_
    refine (abs_max_sub_max_le_abs (1 - condExp 𝓕 G R ω) (1 - Y ω) 0).trans (le_of_eq ?_)
    rw [show (1 - condExp 𝓕 G R ω) - (1 - Y ω) = -(condExp 𝓕 G R ω - Y ω) by ring, abs_neg]
  -- ∫ |E[R|𝓕] − E[V|𝓕]| ≤ ∫ |R − V|
  have hc : ∫ ω, |condExp 𝓕 G R ω - condExp 𝓕 G V ω| ∂G ≤ ∫ ω, |R ω - V ω| ∂G := by
    have hae : (fun ω => |condExp 𝓕 G R ω - condExp 𝓕 G V ω|)
        =ᵐ[G] fun ω => |condExp 𝓕 G (R - V) ω| := by
      filter_upwards [condExp_sub hR hV 𝓕] with ω hω
      rw [hω, Pi.sub_apply]
    rw [integral_congr_ae hae]
    exact integral_abs_condExp_le _
  -- |E[R|𝓕] − Y| ≤ |E[R|𝓕] − E[V|𝓕]| + |E[V|𝓕] − Y|
  have h2 : ∫ ω, |condExp 𝓕 G R ω - Y ω| ∂G
      ≤ ∫ ω, |condExp 𝓕 G R ω - condExp 𝓕 G V ω| ∂G
        + ∫ ω, |condExp 𝓕 G V ω - Y ω| ∂G := by
    have hf : Integrable (fun ω => |condExp 𝓕 G R ω - condExp 𝓕 G V ω|) G := (hai.sub hbi).abs
    have hg : Integrable (fun ω => |condExp 𝓕 G V ω - Y ω|) G := (hbi.sub hY).abs
    calc ∫ ω, |condExp 𝓕 G R ω - Y ω| ∂G
        ≤ ∫ ω, (|condExp 𝓕 G R ω - condExp 𝓕 G V ω| + |condExp 𝓕 G V ω - Y ω|) ∂G :=
          integral_mono ((hai.sub hY).abs) (hf.add hg) fun ω => abs_sub_le _ _ _
      _ = _ := integral_add hf hg
  linarith

/-- G5 `rvs_tv_limit`.  Along a sequence of probability spaces with sub-σ-algebras `𝓕 N`
and densities `R N` (`F N = R N • G N`, `∫ R N = 1`): if `∫|V N − R N| → 0` and
`∫|E[V N | 𝓕 N] − Y N| → 0`, then the total variation distance between the restrictions of
`F N` and `G N` to `𝓕 N` (the paper's `tvDistPaper`) differs from `∫ (1 − Y N)₊ dG N`
by a quantity tending to `0`. -/
theorem rvs_tv_limit {Ω : ℕ → Type*} (𝓕 : (N : ℕ) → MeasurableSpace (Ω N))
    {mΩ : (N : ℕ) → MeasurableSpace (Ω N)}
    (G : (N : ℕ) → Measure (Ω N)) [∀ N, IsProbabilityMeasure (G N)]
    (h𝓕 : ∀ N, 𝓕 N ≤ mΩ N) (R V Y : (N : ℕ) → Ω N → ℝ)
    (hR : ∀ N, Measurable (R N)) (hR0 : ∀ N ω, 0 ≤ R N ω)
    (hR1 : ∀ N, ∫ ω, R N ω ∂(G N) = 1)
    (hV : ∀ N, Integrable (V N) (G N)) (hY : ∀ N, Integrable (Y N) (G N))
    (hVR : Tendsto (fun N => ∫ ω, |V N ω - R N ω| ∂(G N)) atTop (𝓝 0))
    (hEY : Tendsto (fun N => ∫ ω, |condExp (𝓕 N) (G N) (V N) ω - Y N ω| ∂(G N)) atTop (𝓝 0)) :
    Tendsto (fun N => |@tvDistPaper (Ω N) (𝓕 N) ((G N).trim (h𝓕 N))
        (((G N).withDensity fun ω => ENNReal.ofReal (R N ω)).trim (h𝓕 N))
        - ∫ ω, max (1 - Y N ω) 0 ∂(G N)|) atTop (𝓝 0) := by
  have hRi : ∀ N, Integrable (R N) (G N) := by
    intro N
    by_contra h
    have := hR1 N
    rw [integral_undef h] at this
    norm_num at this
  have hE : Tendsto (fun N => ∫ ω, |R N ω - V N ω| ∂(G N)
      + ∫ ω, |condExp (𝓕 N) (G N) (V N) ω - Y N ω| ∂(G N)) atTop (𝓝 0) := by
    have h := hVR.add hEY
    rw [zero_add] at h
    refine h.congr fun N => ?_
    simp only [abs_sub_comm]
  refine squeeze_zero (fun N => abs_nonneg _) (fun N => ?_) hE
  rw [rvs_tv (𝓕 N) (G N) (h𝓕 N) (R N) (hR N) (hR0 N) (hR1 N)]
  exact rvs_tv_error_bound (𝓕 N) (G N) (h𝓕 N) (R N) (V N) (Y N) (hRi N) (hV N) (hY N)

end RieszChaos.ProofsB
