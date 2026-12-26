module

public import RieszChaos.ProofsB.E4Disc.TransportSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]
variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}


/-- `L¹` bound for the repeated-pair part of the discarded force functional,
with the force kernel retained in `L¹` and the velocity gradient bounded
pointwise. -/
lemma lintegral_repeated_kernel_sup_le
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 3 ≤ N)
    {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {Mg Cρ : ℝ} (hMg0 : 0 ≤ Mg) (hCρ0 : 0 ≤ Cρ)
    (hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x = 1) :
    (∫⁻ W : Config N, ENNReal.ofReal
        (Mg * ((N : ℝ)⁻¹) ^ 2 *
          ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then
              ‖discardedForceKernel χ (exactTruncationScale N) (W i) (W j)‖
            else 0)
        ∂(productLaw f s N))
      ≤ ENNReal.ofReal (Mg * (Cρ * tailBallR (exactTruncationScale N))) := by
  classical
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs
  let μ : Measure Phase := vlasovMeasure f s
  let ν : Measure (Config N) := productLaw f s N
  let a : ℝ := exactTruncationScale N
  let Lk : Phase → Phase → Pos := discardedForceKernel χ a
  let h : Phase → Phase → ℝ := fun x y => ‖Lk x y‖
  have hNpos : 0 < N := by omega
  have ha0 : 0 < a := exactTruncationScale_pos hNpos
  have hLmeas : Measurable (Function.uncurry Lk) :=
    discardedForceKernel_measurable D.base.cutoff ha0
  have hh : Measurable (Function.uncurry h) := by
    have hfun : Function.uncurry h = fun p : Phase × Phase => ‖Lk p.1 p.2‖ := rfl
    rw [hfun]
    exact continuous_norm.measurable.comp hLmeas
  obtain ⟨hLint, hint⟩ :=
    discardedForceKernel_total_l1 D hs ha0 hCρ0 hρs hρint
  have hIntProd : Integrable (Function.uncurry h) (μ.prod μ) := by
    have hfun : Function.uncurry h = fun p : Phase × Phase => ‖Lk p.1 p.2‖ := rfl
    rw [hfun]
    exact hLint.norm
  have hint' : ∫ x : Phase, ∫ y : Phase, h x y ∂μ ∂μ ≤ Cρ * tailBallR a := by
    simpa [h, Lk, μ, a] using hint
  have hX0 : 0 ≤ Cρ * tailBallR a := mul_nonneg hCρ0 (tailBallR_nonneg a)
  let F : Fin N → Fin N → (Config N → ℝ) := fun i j W =>
    if i ≠ j then h (W i) (W j) else 0
  have hFint : ∀ i j : Fin N, Integrable (F i j) ν := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hzero : F i i = fun _ : Config N => (0 : ℝ) := by
        funext W
        simp [F]
      rw [hzero]
      exact integrable_zero _ _ _
    · have hne : i ≠ j := hij
      have hbase : Integrable (fun W : Fin N → Phase => h (W i) (W j))
          (Measure.pi fun _ : Fin N => μ) := by
        have h2 := inda_two_integrable μ ![i, j] (inda_pair_inj hne) h hh hIntProd
        simpa using h2
      have heq : F i j = fun W : Config N => h (W i) (W j) := by
        funext W
        simp [F, hne]
      have hpi : ν = Measure.pi (fun _ : Fin N => μ) := rfl
      rw [heq, hpi]
      exact hbase
  have hSumInt : Integrable (fun W : Config N => ∑ i : Fin N, ∑ j : Fin N, F i j W) ν := by
    refine integrable_finsetSum Finset.univ (fun i _ => ?_)
    exact integrable_finsetSum Finset.univ (fun j _ => hFint i j)
  have hRint : Integrable (fun W : Config N =>
      Mg * ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, ∑ j : Fin N, F i j W)) ν :=
    hSumInt.const_mul (Mg * ((N : ℝ)⁻¹) ^ 2)
  have hRnonneg : ∀ᵐ W ∂ν, 0 ≤ Mg * ((N : ℝ)⁻¹) ^ 2 *
      (∑ i : Fin N, ∑ j : Fin N, F i j W) := by
    refine Filter.Eventually.of_forall fun W => ?_
    have hc0 : 0 ≤ ((N : ℝ)⁻¹) ^ 2 := sq_nonneg _
    refine mul_nonneg (mul_nonneg hMg0 hc0) ?_
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    by_cases hij : i ≠ j
    · simp only [F, ite_eq_left hij]
      exact norm_nonneg _
    · have hEq : i = j := not_ne_iff.mp hij
      simp [F, hEq]
  have hpair_le : ∀ i j : Fin N, ∫ W : Config N, F i j W ∂ν ≤ Cρ * tailBallR a := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hzero : F i i = fun _ : Config N => (0 : ℝ) := by
        funext W
        simp [F]
      rw [hzero]
      simp only [integral_zero]
      exact hX0
    · have hne : i ≠ j := hij
      have heq : F i j = fun W : Config N => h (W i) (W j) := by
        funext W
        simp [F, hne]
      have hpi : ν = Measure.pi (fun _ : Fin N => μ) := rfl
      rw [heq, hpi]
      have hmarg := inda_two_marginal μ ![i, j] (inda_pair_inj hne) h hh
      have hmarg' : (∫ W : Fin N → Phase, h (W i) (W j)
            ∂(Measure.pi fun _ : Fin N => μ)) =
          ∫ p : Phase × Phase, h p.1 p.2 ∂(μ.prod μ) := by
        simpa using hmarg
      rw [hmarg']
      have hprod : (∫ p : Phase × Phase, h p.1 p.2 ∂(μ.prod μ)) =
          ∫ x : Phase, ∫ y : Phase, h x y ∂μ ∂μ := by
        simpa [Function.uncurry] using (integral_prod (Function.uncurry h) hIntProd)
      rw [hprod]
      exact hint'
  have hIntS : (∫ W : Config N, ∑ i : Fin N, ∑ j : Fin N, F i j W ∂ν) =
      ∑ i : Fin N, ∑ j : Fin N, ∫ W : Config N, F i j W ∂ν := by
    rw [integral_finset_sum_of_integrable Finset.univ
      (fun i W => ∑ j : Fin N, F i j W)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_finset_sum_of_integrable Finset.univ (fun j W => F i j W)
        (fun j _ => hFint i j)
    · intro i _
      exact integrable_finsetSum Finset.univ (fun j _ => hFint i j)
  have hIntS_le : (∫ W : Config N, ∑ i : Fin N, ∑ j : Fin N, F i j W ∂ν) ≤
      (N : ℝ) ^ 2 * (Cρ * tailBallR a) := by
    rw [hIntS]
    calc (∑ i : Fin N, ∑ j : Fin N, ∫ W : Config N, F i j W ∂ν)
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (Cρ * tailBallR a) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair_le i j
      _ = (N : ℝ) ^ 2 * (Cρ * tailBallR a) := by
          simp [Finset.sum_const, Finset.card_univ, pow_two]
          ring
  have hIntR_le : (∫ W : Config N,
        Mg * ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, ∑ j : Fin N, F i j W) ∂ν) ≤
      Mg * (Cρ * tailBallR a) := by
    have hc0 : 0 ≤ ((N : ℝ)⁻¹) ^ 2 := sq_nonneg _
    have hconst0 : 0 ≤ Mg * ((N : ℝ)⁻¹) ^ 2 := mul_nonneg hMg0 hc0
    calc (∫ W : Config N,
          Mg * ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, ∑ j : Fin N, F i j W) ∂ν)
        = (Mg * ((N : ℝ)⁻¹) ^ 2) *
            ∫ W : Config N, ∑ i : Fin N, ∑ j : Fin N, F i j W ∂ν := by
          rw [integral_const_mul]
      _ ≤ (Mg * ((N : ℝ)⁻¹) ^ 2) * ((N : ℝ) ^ 2 * (Cρ * tailBallR a)) :=
          mul_le_mul_of_nonneg_left hIntS_le hconst0
      _ = Mg * (Cρ * tailBallR a) := by
          have hcN : ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ 2 = 1 := by
            have hN0 : (N : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.pos_iff_ne_zero.mp hNpos)
            rw [inv_pow]
            field_simp
          calc (Mg * ((N : ℝ)⁻¹) ^ 2) * ((N : ℝ) ^ 2 * (Cρ * tailBallR a))
              = Mg * (((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ 2) * (Cρ * tailBallR a) := by ring
            _ = Mg * 1 * (Cρ * tailBallR a) := by rw [hcN]
            _ = Mg * (Cρ * tailBallR a) := by ring
  calc (∫⁻ W : Config N, ENNReal.ofReal
        (Mg * ((N : ℝ)⁻¹) ^ 2 *
          ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then
              ‖discardedForceKernel χ (exactTruncationScale N) (W i) (W j)‖
            else 0)
        ∂(productLaw f s N))
      = ∫⁻ W : Config N, ENNReal.ofReal
          (Mg * ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, ∑ j : Fin N, F i j W)) ∂ν := by
        rfl
    _ = ENNReal.ofReal (∫ W : Config N,
          Mg * ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, ∑ j : Fin N, F i j W) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hRint hRnonneg).symm
    _ ≤ ENNReal.ofReal (Mg * (Cρ * tailBallR a)) := ENNReal.ofReal_le_ofReal hIntR_le

end RieszChaos.ProofsB.E4Disc
