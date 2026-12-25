module
public import RepulsiveChaos.Fast.Passage.AffineExcursion
public import RepulsiveChaos.Fast.Passage.KineticRow

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem retained_constant_budget {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (k : ℝ) (hk : 0 ≤ k) (sel : Fin n → Fin n → ℝ × ℝ → Prop) :
    ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ sel i j e then ENNReal.ofReal k else 0) ≤
      ENNReal.ofReal (4*ell p H*(p.k:ℝ)^2*(p.N:ℝ)^(2*p.D)*k) := by
  classical
  have hell : 0 ≤ ell p H := by unfold ell; have hl := ha.valid.2.2.2.2.2.2.2.1; positivity
  let W := 4*(p.N:ℝ)^(2*p.D)*k
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hpair (i j : Fin n) :
      (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ sel i j e then ENNReal.ofReal k else 0) ≤ ENNReal.ofReal W := by
    obtain ⟨hfin,hcard⟩ := FastProofs.retained_card_le p a ha H s rho hH hs hrho i j
    let U := hfin.toFinset
    have hU (e : ℝ × ℝ) : e ∈ U ↔ retainedExcursion a H s rho i j e := by simp [U]
    rw [tsum_eq_sum (s:=U) (fun e he => if_neg (fun hh => he ((hU e).2 hh.1)))]
    calc
      _ ≤ ∑ e ∈ U, ENNReal.ofReal k := Finset.sum_le_sum (fun e _ => by split <;> simp)
      _ = ENNReal.ofReal ((U.card:ℝ)*k) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        change (U.card:ℝ≥0∞)*ENNReal.ofReal k=_
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (U.card:ℝ)),ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hc : (U.card:ℝ) ≤ 4*(p.N:ℝ)^(2*p.D) := by
          dsimp [U]
          rw [← Set.ncard_eq_toFinset_card _ hfin]
          exact hcard
        exact mul_le_mul_of_nonneg_right hc hk
  calc
    _ ≤ ENNReal.ofReal (ell p H)*(∑ i : Fin n,∑ j : Fin n,ENNReal.ofReal W) := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.sum_le_sum (fun j _ => hpair i j)).trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le))
    _ = ENNReal.ofReal (ell p H*((n:ℝ)^2*W)) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)),← ENNReal.ofReal_mul hell,mul_assoc]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hcount : (n:ℝ) ≤ p.k := by exact_mod_cast ha.count
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcount 2) hW) hell).trans_eq ?_
      dsimp [W]
      ring

theorem kappa_count_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (sel : Fin n → Fin n → ℝ × ℝ → Prop) :
    ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ sel i j e then ENNReal.ofReal (metricKappa p) else 0) ≤
      ENNReal.ofReal (4*ell p H*(p.k:ℝ)^2) := by
  refine (retained_constant_budget p a ha H s rho hH hs hrho (metricKappa p) (by unfold metricKappa; positivity) sel).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hN : (1:ℝ) ≤ p.N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) ha.valid.1)
  have hNp : 0 < (p.N:ℝ) := by linarith
  have hD := ha.valid.2.2.2.1
  have h : (p.N:ℝ)^(2*p.D)*metricKappa p ≤ 1 := by
    unfold metricKappa
    rw [← Real.rpow_add hNp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  rw [mul_assoc (4*ell p H*(p.k:ℝ)^2)]
  exact mul_le_of_le_one_right (by unfold ell; have hl := ha.valid.2.2.2.2.2.2.2.1; positivity) h

end RepulsiveChaos
