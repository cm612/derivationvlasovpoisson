module

public import ChaosF.Final.Further

/-! # Part F: the tagged particle at radius `r` (TeX L186-189 and L11345-11352)

TeX, `coulomb-below-two-thirds/Coulomb-739.tex`, L186-189:
```
The second estimate gives by symmetry a bound $CN\eps^2$ on
the probability that a given particle enters the core of another
one, i.e.~$CN^{-239/500}$ at the endpoint.
```
and L11349-11352 (after `paths:results`, with `#C(r) <= C N^2 max(r,eps)^2`):
```
In particular the probability that a prescribed particle meets
any other within $r$ is at most $CN\max(r,\eps)^2$ by exchangeability.
It tends to zero for $r=o(N^{-1/2})$, and at the cutoff it is
$O(N\eps^2)$.
```
The exponential error of the main result (outside an event of probability `O(e^{-cp})`) is kept explicit.

`main_tagged_radius`: for every `r ≥ 0`, the probability that the prescribed particle `i` meets another one within `r` during `[0,T]`
is at most `C N max(r,ε)² + C e^{-c p}`, `ε = coreRadius β N`, `p = likelihoodScale N`.
`main_tagged_radius_tendsto`: for `r_N = o(N^{-1/2})` the supremum over the labels tends to `0`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

/-- **Tagged radius (TeX L186-189, L11349-11352).** For every `r ≥ 0`, every label `i`, `N ≥ 2`:
`P{∃ j ≠ i, ∃ t ∈ [0,T], |X_i(t) - X_j(t)| ≤ r} ≤ C N max(r,ε)² + C e^{-c p}`, with `ε = coreRadius β N` and `p = likelihoodScale N`. -/
theorem main_tagged_radius (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N, ∀ r : ℝ, 0 ≤ r →
      (productLaw f 0 N) {Z : Config N | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T,
        ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ ≤ r} ≤
      ENNReal.ofReal (C * N * (max r (coreRadius β N)) ^ 2 + C * Real.exp (-c * likelihoodScale N)) := by
  classical
  obtain ⟨C₁, c, hC₁, hc', hTr⟩ := main_trajectories ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc
  refine ⟨2 * C₁, c, by positivity, hc', ?_⟩
  intro f hf N hN i r hr
  have : NeZero N := ⟨by omega⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change productLaw f 0 N (ChaosF.Proofs.tagEnc ζ β T r i) ≤ _
  obtain ⟨φ, hφ⟩ := ChaosF.Proofs.tag_refFlow_exists hf
  have hbad := hTr f hf N hN φ hφ
  have : IsProbabilityMeasure (productLaw f 0 N) := ChaosF.Proofs.tag_productLaw_prob hf N
  -- on the good event, the particles with an encounter are at most `2 C₁ N² max(r,ε)²`
  have hgood : ∀ Z : Config N, Z ∉ {Z : Config N | ¬ TrajectoryGood ζ β T C₁ φ Z} →
      ((Finset.univ.filter fun k : Fin N => Z ∈ ChaosF.Proofs.tagEnc ζ β T r k).card : ℝ) ≤
        2 * C₁ * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2 := by
    intro Z hZ
    have hG : TrajectoryGood ζ β T C₁ φ Z := by
      by_contra h; exact hZ h
    have hcount := hG.2 r hr
    have h1 := ChaosF.Proofs.tag_card_le ζ β T r Z
    have h1' : ((Finset.univ.filter fun k : Fin N => Z ∈ ChaosF.Proofs.tagEnc ζ β T r k).card : ℝ) ≤
        2 * ((encounterPairs ζ β T r Z).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hsum := ChaosF.Proofs.tag_sum_le (productLaw f 0 N) (ChaosF.Proofs.tagEnc ζ β T r)
    (fun k => ChaosF.Proofs.tag_tagEnc_measurable ζ hζ β T r hT k)
    {Z | ¬ TrajectoryGood ζ β T C₁ φ Z} _ hgood
  have hsum' : ∑ k, productLaw f 0 N (ChaosF.Proofs.tagEnc ζ β T r k) =
      N * productLaw f 0 N (ChaosF.Proofs.tagEnc ζ β T r i) := by
    rw [Finset.sum_congr rfl (fun k _ => ChaosF.Proofs.tag_measure_eq f ζ hζ β T r hT N k i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum'] at hsum
  -- the exceptional event contributes `N C₁ e^{-cp}` after summation
  have hbad' : (N : ℝ≥0∞) * productLaw f 0 N {Z | ¬ TrajectoryGood ζ β T C₁ φ Z} ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (C₁ * Real.exp (-c * likelihoodScale N)) := by
    gcongr
  -- `ofReal (N X) + N ofReal Y = N ofReal (X + Y)` for `X, Y ≥ 0`
  have key : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      ENNReal.ofReal (N * X) + (N : ℝ≥0∞) * ENNReal.ofReal Y = (N : ℝ≥0∞) * ENNReal.ofReal (X + Y) := by
    intro X Y hX hY
    rw [ENNReal.ofReal_add hX hY, mul_add, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  have hX : 0 ≤ 2 * C₁ * (N : ℝ) * (max r (coreRadius β N)) ^ 2 := by positivity
  have hY : 0 ≤ C₁ * Real.exp (-c * likelihoodScale N) := by positivity
  have e1 : 2 * C₁ * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2 =
      (N : ℝ) * (2 * C₁ * (N : ℝ) * (max r (coreRadius β N)) ^ 2) := by ring
  have hNp : (N : ℝ≥0∞) * productLaw f 0 N (ChaosF.Proofs.tagEnc ζ β T r i) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (2 * C₁ * (N : ℝ) * (max r (coreRadius β N)) ^ 2 +
        C₁ * Real.exp (-c * likelihoodScale N)) := by
    rw [← key _ _ hX hY, ← e1]
    refine hsum.trans ?_
    exact add_le_add le_rfl hbad'
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by omega)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  calc productLaw f 0 N (ChaosF.Proofs.tagEnc ζ β T r i)
      = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * productLaw f 0 N (ChaosF.Proofs.tagEnc ζ β T r i)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
    _ ≤ (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal (2 * C₁ * (N : ℝ) * (max r (coreRadius β N)) ^ 2 +
        C₁ * Real.exp (-c * likelihoodScale N))) := by gcongr
    _ = ENNReal.ofReal (2 * C₁ * (N : ℝ) * (max r (coreRadius β N)) ^ 2 +
        C₁ * Real.exp (-c * likelihoodScale N)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have := Real.exp_pos (-c * likelihoodScale N)
        nlinarith

/-- `N ε² = N^{1-2β} → 0` for `β ≥ 7/10`, `ε = coreRadius β N`. -/
theorem ext_core_tendsto (β : ℝ) (hβ : 7 / 10 ≤ β) :
    Tendsto (fun N : ℕ => (N : ℝ) * coreRadius β N ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => x ^ (-(2 * β - 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hcomp := hlim.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hx0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (N : ℝ) * coreRadius β N ^ 2 = (N : ℝ) ^ (-(2 * β - 1)) := by
    unfold coreRadius
    rw [show -(2 * β - 1) = 1 + -β * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hx0, Real.rpow_one,
      ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  simp only [Function.comp_apply]
  rw [e]

/-- `(N^{-1/2})² = N^{-1}` for `N ≥ 1`. -/
theorem ext_sqrt_inv_sq (N : ℕ) (hN : 1 ≤ N) :
    (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) = (N : ℝ)⁻¹ := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  norm_num [Real.rpow_neg_one]

/-- **Tagged radius, consequence (TeX L11351).** If `r_N = o(N^{-1/2})` (`r_N ≥ 0`), the probability that a label
meets another within `r_N` during `[0,T]` tends to `0`, uniformly in the label `i`. -/
theorem main_tagged_radius_tendsto (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (r : ℕ → ℝ) (hr : ∀ N, 0 ≤ r N)
    (hlim : Tendsto (fun N : ℕ => r N / (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ⨆ i : Fin N, (productLaw f 0 N) {Z : Config N | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T,
        ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ ≤ r N}) atTop (𝓝 0) := by
  obtain ⟨C, c, hC', hc', h⟩ := main_tagged_radius ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc
  have hβ' : 7 / 10 ≤ β := hβ.1
  -- the bound `U N`, which tends to `0`
  have hsq : Tendsto (fun N : ℕ => (r N / (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) atTop (𝓝 0) := by
    simpa using hlim.pow 2
  have hls : Tendsto (fun N : ℕ => likelihoodScale N) atTop atTop := by
    have hy : (0 : ℝ) < 100315 * eta := by unfold eta; norm_num
    exact (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun N : ℕ => Real.exp (-c * likelihoodScale N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => c * likelihoodScale N) atTop atTop :=
      Tendsto.const_mul_atTop hc' hls
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    refine h2.congr fun N => ?_
    simp only [Function.comp_apply, neg_mul]
  have hU : Tendsto (fun N : ℕ => C * ((r N / (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 + (N : ℝ) * coreRadius β N ^ 2) +
      C * Real.exp (-c * likelihoodScale N)) atTop (𝓝 0) := by
    have := (((hsq.add (ext_core_tendsto β hβ')).const_mul C)).add (hexp.const_mul C)
    simpa using this
  have hUe : Tendsto (fun N : ℕ => ENNReal.ofReal (C * ((r N / (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 +
      (N : ℝ) * coreRadius β N ^ 2) + C * Real.exp (-c * likelihoodScale N))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hU
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUe
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  refine iSup_le fun i => ?_
  have hN1 : (1 : ℕ) ≤ N := by omega
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbound := h f hf N hN i (r N) (hr N)
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `max(r, ε)² ≤ r² + ε²`, and `N r² = (r / N^{-1/2})²`
  have hε : 0 ≤ coreRadius β N := by
    unfold coreRadius; exact Real.rpow_nonneg hx0.le _
  have hM : (max (r N) (coreRadius β N)) ^ 2 ≤ r N ^ 2 + coreRadius β N ^ 2 := by
    rcases max_choice (r N) (coreRadius β N) with e | e <;> rw [e] <;> nlinarith [hr N]
  have hdiv : (r N / (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = r N ^ 2 * N := by
    rw [div_pow, ext_sqrt_inv_sq N hN1, div_inv_eq_mul]
  have hNM : (N : ℝ) * (max (r N) (coreRadius β N)) ^ 2 ≤
      (r N / (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 + (N : ℝ) * coreRadius β N ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hM hx0.le
    rw [hdiv]
    linarith [show (N : ℝ) * (r N ^ 2 + coreRadius β N ^ 2) = r N ^ 2 * N + N * coreRadius β N ^ 2 by ring]
  have hCN : C * (N : ℝ) * (max (r N) (coreRadius β N)) ^ 2 ≤
      C * ((r N / (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 + (N : ℝ) * coreRadius β N ^ 2) := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_left hNM hC'.le
    linarith [show C * ((N : ℝ) * (max (r N) (coreRadius β N)) ^ 2) = C * (N : ℝ) * (max (r N) (coreRadius β N)) ^ 2 by ring]
  linarith [hCN]

end ChaosF
