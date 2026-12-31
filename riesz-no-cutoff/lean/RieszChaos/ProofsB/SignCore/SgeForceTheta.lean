module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase07

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_iteratedDeriv_gammaS_bound :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ2 : ℝ, 0 < θ2 → θ2 ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      |iteratedDeriv j (fun r : ℝ => ((1 + r) * (θ2 + r))⁻¹) s| ≤
        C * (1 + s)⁻¹ * (θ2 + s) ^ (-((j : ℝ) + 1)) := by
  intro j
  let Cj : ℝ := ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ)
  have hCj0 : 0 ≤ Cj := by positivity
  refine ⟨Cj, hCj0, ?_⟩
  intro θ2 hθ2pos hθ2le s hs
  have h1s : 0 < 1 + s := by linarith
  have h2s : 0 < θ2 + s := by linarith
  have hfun : (fun r : ℝ => ((1 + r) * (θ2 + r))⁻¹) =
      fun r : ℝ => (1 / (1 + r)) * (1 / (θ2 + r)) := by
    funext r; field_simp
  have hcd1 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun r : ℝ => 1 / (1 + r)) s :=
    contDiffAt_one_div_const_add (1 : ℝ) (by linarith)
  have hcd2 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun r : ℝ => 1 / (θ2 + r)) s :=
    contDiffAt_one_div_const_add θ2 (by linarith)
  have hmul := iteratedDeriv_mul hcd1 hcd2
  have hrewrite : iteratedDeriv j (fun r : ℝ => (1 / (1 + r)) * (1 / (θ2 + r))) s =
      ∑ i ∈ Finset.range (j + 1),
        (Nat.choose j i : ℝ) * iteratedDeriv i (fun r : ℝ => 1 / (1 + r)) s *
          iteratedDeriv (j - i) (fun r : ℝ => 1 / (θ2 + r)) s := by
    change iteratedDeriv j ((fun r : ℝ => 1 / (1 + r)) *
      (fun r : ℝ => 1 / (θ2 + r))) s = _
    exact hmul
  have hterm : ∀ i ∈ Finset.range (j + 1),
      |(Nat.choose j i : ℝ) * iteratedDeriv i (fun r : ℝ => 1 / (1 + r)) s *
        iteratedDeriv (j - i) (fun r : ℝ => 1 / (θ2 + r)) s| =
      (Nat.choose j i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ) *
        (1 + s) ^ (-(1 + (i : ℝ))) * (θ2 + s) ^ (-(1 + ((j - i : ℕ) : ℝ))) := by
    intro i hi
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Nat.choose j i : ℝ))]
    rw [iteratedDeriv_one_div_const_add, iteratedDeriv_one_div_const_add]
    have hp1 : 0 < (1 + s) ^ (-(1 + (i : ℝ))) := Real.rpow_pos_of_pos h1s _
    have hp2 : 0 < (θ2 + s) ^ (-(1 + ((j - i : ℕ) : ℝ))) := Real.rpow_pos_of_pos h2s _
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hp1, abs_of_pos hp2,
      abs_of_pos (by positivity : (0:ℝ) < (i.factorial : ℝ)),
      abs_of_pos (by positivity : (0:ℝ) < ((j - i).factorial : ℝ))]
    ring
  have hsum_bound : |iteratedDeriv j (fun r : ℝ => ((1 + r) * (θ2 + r))⁻¹) s| ≤
      ∑ i ∈ Finset.range (j + 1),
        (j.factorial : ℝ) * ((1 + s)⁻¹ * ((θ2 + s)⁻¹) ^ (j + 1)) := by
    rw [hfun, hrewrite]
    calc |∑ i ∈ Finset.range (j + 1),
          (Nat.choose j i : ℝ) * iteratedDeriv i (fun r : ℝ => 1 / (1 + r)) s *
            iteratedDeriv (j - i) (fun r : ℝ => 1 / (θ2 + r)) s|
        ≤ ∑ i ∈ Finset.range (j + 1),
            |(Nat.choose j i : ℝ) * iteratedDeriv i (fun r : ℝ => 1 / (1 + r)) s *
              iteratedDeriv (j - i) (fun r : ℝ => 1 / (θ2 + r)) s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1),
            (j.factorial : ℝ) * ((1 + s)⁻¹ * ((θ2 + s)⁻¹) ^ (j + 1)) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          rw [hterm i hi]
          have hic : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hchoose_fac : (Nat.choose j i : ℝ) * (i.factorial : ℝ) *
              ((j - i).factorial : ℝ) = (j.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hic
          rw [hchoose_fac]
          have hu : 0 < (1 + s)⁻¹ := by positivity
          have hv : 0 < (θ2 + s)⁻¹ := by positivity
          have hpow_eq : (1 + s) ^ (-(1 + (i : ℝ))) = (1 + s)⁻¹ *
              ((1 + s)⁻¹) ^ i := by
            rw [Real.rpow_neg h1s.le, Real.rpow_add h1s (1 : ℝ) (i : ℝ),
              Real.rpow_one, Real.rpow_natCast, mul_inv_rev, _root_.inv_pow]
            ring
          have hpow_eq2 : (θ2 + s) ^ (-(1 + ((j - i : ℕ) : ℝ))) =
              (θ2 + s)⁻¹ * ((θ2 + s)⁻¹) ^ (j - i) := by
            rw [Real.rpow_neg h2s.le, Real.rpow_add h2s (1 : ℝ) ((j - i : ℕ) : ℝ),
              Real.rpow_one, Real.rpow_natCast, mul_inv_rev, _root_.inv_pow]
            ring
          rw [hpow_eq, hpow_eq2]
          have hleinv : (1 + s)⁻¹ ≤ (θ2 + s)⁻¹ := by
            exact inv_anti₀ h2s (by linarith : θ2 + s ≤ 1 + s)
          have hpowle : ((1 + s)⁻¹) ^ i * ((θ2 + s)⁻¹) ^ (j - i) ≤
              ((θ2 + s)⁻¹) ^ j := by
            have h1 : ((1 + s)⁻¹) ^ i ≤ ((θ2 + s)⁻¹) ^ i :=
              pow_le_pow_left₀ hu.le hleinv i
            have h2 : ((θ2 + s)⁻¹) ^ i * ((θ2 + s)⁻¹) ^ (j - i) =
                ((θ2 + s)⁻¹) ^ j := by
              rw [← pow_add, Nat.add_sub_of_le hic]
            calc ((1 + s)⁻¹) ^ i * ((θ2 + s)⁻¹) ^ (j - i)
                ≤ ((θ2 + s)⁻¹) ^ i * ((θ2 + s)⁻¹) ^ (j - i) :=
                  mul_le_mul_of_nonneg_right h1 (pow_nonneg hv.le _)
              _ = ((θ2 + s)⁻¹) ^ j := h2
          have hfac_nonneg : (0:ℝ) ≤ (j.factorial : ℝ) := by positivity
          have hstep : (j.factorial : ℝ) * ((1 + s)⁻¹ * ((1 + s)⁻¹) ^ i) *
                ((θ2 + s)⁻¹ * ((θ2 + s)⁻¹) ^ (j - i)) ≤
              (j.factorial : ℝ) * ((1 + s)⁻¹ * ((θ2 + s)⁻¹) ^ (j + 1)) := by
            have hrew : (j.factorial : ℝ) * ((1 + s)⁻¹ * ((1 + s)⁻¹) ^ i) *
                ((θ2 + s)⁻¹ * ((θ2 + s)⁻¹) ^ (j - i)) =
                (j.factorial : ℝ) * ((1 + s)⁻¹ * (θ2 + s)⁻¹) *
                  (((1 + s)⁻¹) ^ i * ((θ2 + s)⁻¹) ^ (j - i)) := by ring
            rw [hrew]
            calc (j.factorial : ℝ) * ((1 + s)⁻¹ * (θ2 + s)⁻¹) *
                  (((1 + s)⁻¹) ^ i * ((θ2 + s)⁻¹) ^ (j - i))
                ≤ (j.factorial : ℝ) * ((1 + s)⁻¹ * (θ2 + s)⁻¹) *
                    ((θ2 + s)⁻¹) ^ j := by
                  refine mul_le_mul_of_nonneg_left hpowle ?_
                  exact mul_nonneg hfac_nonneg (mul_nonneg hu.le hv.le)
              _ = (j.factorial : ℝ) * ((1 + s)⁻¹ * ((θ2 + s)⁻¹) ^ (j + 1)) := by
                  rw [pow_succ']
                  ring
          exact hstep
  have hconv : ((θ2 + s)⁻¹) ^ (j + 1) = (θ2 + s) ^ (-((j : ℝ) + 1)) := by
    rw [show -((j : ℝ) + 1) = -(((j + 1 : ℕ) : ℝ)) by push_cast; ring]
    rw [Real.rpow_neg h2s.le, Real.rpow_natCast, _root_.inv_pow]
  calc |iteratedDeriv j (fun r : ℝ => ((1 + r) * (θ2 + r))⁻¹) s|
      ≤ ∑ i ∈ Finset.range (j + 1),
          (j.factorial : ℝ) * ((1 + s)⁻¹ * ((θ2 + s)⁻¹) ^ (j + 1)) := hsum_bound
    _ = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) *
          ((1 + s)⁻¹ * (θ2 + s) ^ (-((j : ℝ) + 1))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hconv]
        ring
    _ = Cj * (1 + s)⁻¹ * (θ2 + s) ^ (-((j : ℝ) + 1)) := by
        simp [Cj]
        ring

lemma sge_iteratedDeriv_alphaS_bound :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ2 : ℝ, 0 < θ2 → θ2 ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      |iteratedDeriv j (fun r : ℝ => r * ((1 + r) * (θ2 + r))⁻¹) s| ≤
        C * (1 + s)⁻¹ * (θ2 + s) ^ (-(j : ℝ)) := by
  choose Cg hCg0 hCg using sge_iteratedDeriv_gammaS_bound
  intro j
  rcases j with _ | k
  · refine ⟨1, by norm_num, ?_⟩
    intro θ2 hθ2pos hθ2le s hs
    have h1s : 0 < 1 + s := by linarith
    have h2s : 0 < θ2 + s := by linarith
    simp only [iteratedDeriv_zero]
    have hnonneg : 0 ≤ s * ((1 + s) * (θ2 + s))⁻¹ := by positivity
    rw [abs_of_nonneg hnonneg]
    have hfun : s * ((1 + s) * (θ2 + s))⁻¹ = s / ((1 + s) * (θ2 + s)) := by
      rw [div_eq_mul_inv, mul_inv_rev]
    rw [hfun]
    have heq : s / ((1 + s) * (θ2 + s)) = (1 + s)⁻¹ * (s / (θ2 + s)) := by
      field_simp [h1s.ne', h2s.ne']
    rw [heq]
    have hratio : s / (θ2 + s) ≤ 1 := (div_le_one h2s).mpr (by linarith)
    have hzero : (θ2 + s) ^ (-(((0 : ℕ) : ℝ))) = 1 := by norm_num
    rw [hzero]
    calc (1 + s)⁻¹ * (s / (θ2 + s)) ≤ (1 + s)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 1 * (1 + s)⁻¹ * 1 := by ring
  · refine ⟨Cg (k + 1) + ((k + 1 : ℕ) : ℝ) * Cg k, ?_, ?_⟩
    · exact add_nonneg (hCg0 _) (mul_nonneg (by positivity) (hCg0 _))
    · intro θ2 hθ2pos hθ2le s hs
      set γ : ℝ → ℝ := fun r : ℝ => ((1 + r) * (θ2 + r))⁻¹ with hγ
      have hcdid : ContDiffAt ℝ (k + 1 : WithTop ℕ∞) (fun r : ℝ => r) s := contDiffAt_id
      have hcdg : ContDiffAt ℝ (k + 1 : WithTop ℕ∞) γ s := by
        rw [hγ]; exact (contDiffAt_gammaS θ2 hs hθ2pos).of_le (by exact_mod_cast le_top)
      have hmul := iteratedDeriv_mul hcdid hcdg
      have hformula : iteratedDeriv (k + 1) (fun r : ℝ => r * γ r) s =
          s * iteratedDeriv (k + 1) γ s + ((k + 1 : ℕ) : ℝ) * iteratedDeriv k γ s := by
        have hfun_eq : (fun r : ℝ => r * γ r) = (fun r : ℝ => r) * γ := rfl
        rw [hfun_eq, hmul]
        have hsum_eq : (∑ i ∈ Finset.range (k + 1 + 1),
            (Nat.choose (k + 1) i : ℝ) * iteratedDeriv i (fun r : ℝ => r) s *
              iteratedDeriv (k + 1 - i) γ s) =
            s * iteratedDeriv (k + 1) γ s +
              ((k + 1 : ℕ) : ℝ) * iteratedDeriv k γ s := by
          refine (Finset.sum_eq_add (0 : ℕ) (1 : ℕ) (by norm_num) ?_ ?_ ?_).trans ?_
          · intro c hc hne
            have hc0 : c ≠ 0 := hne.1
            have hc1 : c ≠ 1 := hne.2
            have hid0 : iteratedDeriv c (fun r : ℝ => r) s = 0 := by
              have h := iteratedDeriv_id (n := c) (x := s) (𝕜 := ℝ)
              simp [hc0, hc1] at h
              exact h
            simp [hid0]
          · intro hnot; simp at hnot
          · intro hnot; simp at hnot
          · simp [iteratedDeriv_id]
        exact hsum_eq
      have hgamma_fun : (fun r : ℝ => r * ((1 + r) * (θ2 + r))⁻¹) =
          fun r : ℝ => r * γ r := by rw [hγ]
      rw [hgamma_fun, hformula]
      have hg1 := hCg (k + 1) θ2 hθ2pos hθ2le s hs
      have hg0 := hCg k θ2 hθ2pos hθ2le s hs
      have h1s : 0 < 1 + s := by linarith
      have h2s : 0 < θ2 + s := by linarith
      have hu0 : 0 ≤ (1 + s)⁻¹ := by positivity
      have htri := abs_add_le
        (s * iteratedDeriv (k + 1) γ s) (((k + 1 : ℕ) : ℝ) * iteratedDeriv k γ s)
      have hterm1 : |s * iteratedDeriv (k + 1) γ s| ≤
          Cg (k + 1) * (1 + s)⁻¹ * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) := by
        rw [abs_mul, abs_of_nonneg hs]
        have h1 : s * |iteratedDeriv (k + 1) γ s| ≤
            s * (Cg (k + 1) * (1 + s)⁻¹ * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ) + 1))) := by
          exact mul_le_mul_of_nonneg_left hg1 hs
        refine h1.trans ?_
        have hpow : s * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ) + 1)) ≤
            (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) := by
          have hle : s ≤ θ2 + s := by linarith
          have hmul := mul_le_mul_of_nonneg_right hle
            (Real.rpow_nonneg h2s.le (-(((k + 1 : ℕ) : ℝ) + 1)))
          have heq : (θ2 + s) * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ) + 1)) =
              (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) := by
            calc (θ2 + s) * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ) + 1))
                = (θ2 + s) ^ (1 : ℝ) * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ) + 1)) := by
                  rw [Real.rpow_one]
              _ = (θ2 + s) ^ ((1 : ℝ) + -(((k + 1 : ℕ) : ℝ) + 1)) := by
                  rw [Real.rpow_add h2s]
              _ = (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) := by congr 1; ring
          linarith
        calc s * (Cg (k + 1) * (1 + s)⁻¹ * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ) + 1)))
            = Cg (k + 1) * (1 + s)⁻¹ *
                (s * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ) + 1))) := by ring
          _ ≤ Cg (k + 1) * (1 + s)⁻¹ * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) := by
              refine mul_le_mul_of_nonneg_left hpow ?_
              exact mul_nonneg (hCg0 (k + 1)) hu0
      have hterm2 : |((k + 1 : ℕ) : ℝ) * iteratedDeriv k γ s| ≤
          ((k + 1 : ℕ) : ℝ) * Cg k * (1 + s)⁻¹ * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        have h1 := mul_le_mul_of_nonneg_left hg0
          (by positivity : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ))
        refine h1.trans (le_of_eq ?_)
        have hcast : ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ)) := by push_cast; ring
        rw [hcast]
        ring
      calc |s * iteratedDeriv (k + 1) γ s + ((k + 1 : ℕ) : ℝ) * iteratedDeriv k γ s|
          ≤ |s * iteratedDeriv (k + 1) γ s| +
              |((k + 1 : ℕ) : ℝ) * iteratedDeriv k γ s| := htri
        _ ≤ Cg (k + 1) * (1 + s)⁻¹ * (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) +
              ((k + 1 : ℕ) : ℝ) * Cg k * (1 + s)⁻¹ *
                (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) := add_le_add hterm1 hterm2
        _ = (Cg (k + 1) + ((k + 1 : ℕ) : ℝ) * Cg k) * (1 + s)⁻¹ *
              (θ2 + s) ^ (-(((k + 1 : ℕ) : ℝ))) := by ring

#print axioms sge_iteratedDeriv_gammaS_bound
#print axioms sge_iteratedDeriv_alphaS_bound

end RieszChaos.ProofsB
