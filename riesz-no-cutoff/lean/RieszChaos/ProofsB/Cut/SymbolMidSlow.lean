module

public import RieszChaos.ProofsB.Cut.SymbolAdaptive

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter

/-- In this sufficient condition the velocity and spatial symbol jets of
every fixed order are bounded by every small power, simultaneously in N. -/
def cut_symbol_mid_slow : Prop :=
  ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, BaseProfile 2 T f → UniformPolynomialLogDerivativeBounds T f →
    ∀ a, UniformPolynomialSymbolBounds T a → ∀ χ, SmoothCutoff χ →
    ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow 2 (S N)) →
    let K := Icc (95 / 1000 : ℝ) (5457 / 10000)
    let sc := expScalesCoulomb
    ∀ R : ℕ → ℝ, cut_symbol_slow T a χ R → ∃ P : ℝ → (N : ℕ) → SymbolCorrectionFamily N,
    (∀ z ∈ K, ∀ N, SmoothSymmetricCorrection T (S N) (P z N f a)) ∧
    (∀ z ∈ K, ∀ N s, s ∈ Icc 0 T →
      MicroIntegrable T f (S N) (P z N f a) (cut_mid_Q T f (mthree_truncated_symbol χ (R N) a) χ ((sc z).r N)) s) ∧
    (∃ B : ℝ → ℕ → ℝ, (∀ z ∈ K, ∀ N s, s ∈ Icc 0 T → ∀ Z, |P z N f a s Z| ≤ B z N) ∧
      ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
    UniformShellTimeStarBound K T (fun z N s => configL1Norm f s (P z N f a s))
      (fun z N => Real.sqrt ((sc z).h N) + (sc z).L N * (sc z).H N) ∧
    (∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
      (fun z N s => midResidualL1 T f (S N) (P z N f a) (cut_mid_Q T f (mthree_truncated_symbol χ (R N) a) χ ((sc z).r N)) s)
      (fun z N => (sc z).h N ^ (-(1 : ℝ)/2) + (N : ℝ)^(-σ) * (sc z).H N)) ∧
    ∀ z ∈ K, ∀ N s, s ∈ Icc 0 T → ∀ g b,
      EqOn f g (Icc 0 (s + max ((sc z).h N / 4) ((sc z).L N))) →
      EqOn a b (Icc 0 (s + max ((sc z).h N / 4) ((sc z).L N))) → P z N f a s = P z N g b s

set_option maxHeartbeats 620000 in
theorem cut_symbol_mid_of_slow (hh : cut_symbol_mid_slow) : cut_symbol_mid_truncated := by
  intro T f hf hp a ha χ hχ S hS K sc
  obtain ⟨V,hV,C,hC,H⟩ := cut_symbol_radius_comparison hf ha hχ
  obtain ⟨P,hsm,hi,hb,hfirst,⟨σ,hσ,hres⟩,hloc⟩ := hh hf hp a ha χ hχ S hS V hV
  have hprob (s : ℝ) (hs : s ∈ Icc 0 T) : IsProbabilityMeasure (vlasovMeasure f s) := by
    obtain ⟨D,_,_,hT,hg,_,_,hF,_⟩ := cut_symbol_trial hf hp a ha χ hχ S hS
    have h := D.prob 1 le_rfl s (by rw [hT]; exact profileTimeInterval_subset hs)
    rwa [hF] at h
  let Q := fun z (N : ℕ) => cut_mid_Q T f (mthree_truncated_symbol χ ((N:ℝ)^(1:ℝ)) a) χ ((sc z).r N)
  let W := fun z (N : ℕ) => cut_mid_Q T f (mthree_truncated_symbol χ (V N) a) χ ((sc z).r N)
  have hh (z : ℝ) (hz : z ∈ K) (N : ℕ) (hn : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 T) :
      MicroIntegrable T f (S N) (P z N f a) (Q z N) s ∧
      midResidualL1 T f (S N) (P z N f a) (Q z N) s ≤
        midResidualL1 T f (S N) (P z N f a) (W z N) s + C := by
    let _ := hprob s hs
    obtain ⟨hd,hnorm⟩ := H N hn s (profileTimeInterval_subset hs) z hz
    obtain ⟨h₁,h₂⟩ := cut_symbol_mid_add_error (Q := Q z N) (K := W z N) (hi z hz N s hs) hd
    exact ⟨h₁,h₂.trans (add_le_add le_rfl hnorm)⟩
  refine ⟨1,one_pos,P,hsm,?_,hb,hfirst,⟨σ,hσ,?_⟩,hloc⟩
  · intro z hz N s hs
    by_cases hn : 1 ≤ N
    · exact (hh z hz N hn s hs).1
    refine (cut_symbol_mid_add_error (Q := Q z N) (K := W z N) (hi z hz N s hs) ?_).1
    simp only [pairKernelAverage_of_le_one (show N ≤ 1 by omega),sub_self]
    exact integrable_zero _ _ _
  · intro ε hε
    obtain ⟨B,hB,HB⟩ := hres ε hε
    refine ⟨B+C,by positivity,?_⟩
    filter_upwards [HB,eventually_ge_atTop (1:ℕ)] with N HN hn
    intro z hz s hs
    let R := (sc z).h N ^ (-(1:ℝ)/2) + (N:ℝ)^(-σ) * (sc z).H N
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
    have hr : 1 ≤ R := by
      have hm : (sc z).h N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by
        change -((95:ℝ)/1000) ≤ 0
        norm_num)
      have hv : 0 < (sc z).h N := by
        change 0 < (N:ℝ)^(-((95:ℝ)/1000))
        positivity
      have hH : 0 ≤ (sc z).H N := Real.rpow_nonneg (by positivity) _
      exact (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv hm (by norm_num)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) hH))
    have hR : 1 ≤ ‖R‖ := hr.trans (le_abs_self _)
    have hx := Real.one_le_rpow hn' hε.le
    have hnon : 0 ≤ midResidualL1 T f (S N) (P z N f a) (Q z N) s :=
      integral_nonneg fun _ => abs_nonneg _
    rw [Real.norm_of_nonneg hnon]
    refine (hh z hz N hn s hs).2.trans ?_
    rw [add_mul,add_mul]
    exact add_le_add ((le_abs_self _).trans (HN z hz s hs))
      ((le_mul_of_one_le_right hC hx).trans (le_mul_of_one_le_right (by positivity) hR))

end RieszChaos.ProofsB
