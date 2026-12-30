module

public import RieszChaos.ProofsB.S11.Weighted.Sums
public import RieszChaos.Proofs.BeApplyCent
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public import RieszChaos.ProofsB.S11.Weighted.Bounds02

/-!
# S11 expectation estimates for the truncated relative kernels

This module proves the two expectation estimates for the truncated relative
kernels `k_l = (a + |Y^*|)^{-l+d} 1_{|Y^*| <= 2 R_*}`, `l = 2, 3`, on the
good event `G` of TeX 1676--1685:

* `fiber_expect_bound`: `E_j 1_G (u k_3 + k_2) ≲_* (u + R_*) R_*^d`;
* `fiber_weighted_expect_bound`:
  `E_j 1_G (u k_3 + k_2) |K(x_j - ζ)| ≲_* R_*^d (a + u)^{-1+d}`,

together with integrability of the integrands.  The unweighted estimate uses
the one-particle `r^3` bound of S7; the force-weighted estimate combines the
two-parameter `eq:twopred` bound of S7 with the dyadic shell decomposition of
`|K(x_j - ζ)|`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7
lemma one_le_natCast_rpow {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) :
    (1 : ℝ) ≤ (N : ℝ) ^ η := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hN1 hη.le
  simpa using this

/-- The unweighted expectation estimate of TeX 1683:
`E_j 1_G (u k_3 + k_2) ≲_* (u + R_*) R_*^d`. -/
theorem fiber_expect_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N →
        ∀ (Z : Config N), S5FiberInput α T f χ row flow n s N i j u Z →
          Integrable (fiberGoodK α χ row flow n s N i j u Z) (oneParticleMeasure (f s)) ∧
          (∫ z : Phase, fiberGoodK α χ row flow n s N i j u Z z
              ∂(oneParticleMeasure (f s))) ≤
            C * (N : ℝ) ^ η * ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
  intro η hη
  obtain ⟨Cdec, hCdec0, hCdec⟩ := exists_profile_velocity_majorant hf
  obtain ⟨Clog, hClog0, hClog⟩ := exists_log_ratio_bound row hrow hη
  have hd_lt_half := predictionRow_d_lt_half hrow
  have hd_lt_one := predictionRow_d_lt_one hrow
  have hd_nonneg := predictionRow_d_nonneg hrow
  rcases eq_or_lt_of_le hd_nonneg with hdzero | hdpos
  · -- `d = 0` (Coulomb row)
    have hd0 : (row.d : ℝ) = 0 := hdzero.symm
    let K3 : ℝ := 20 * Cdec * dirichletI2
    have hK3nn : 0 ≤ K3 := by
      rw [show K3 = 20 * Cdec * dirichletI2 from rfl]
      exact mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg
    let C2 : ℝ := 8 * K3 * (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7)
    let C3 : ℝ := 32 * K3 * Clog
    have hC2nn : 0 ≤ C2 := by
      have hden : 0 < 1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)) :=
        one_sub_half_rpow_pos (by linarith)
      have hpos : 0 ≤ 2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) := by positivity
      exact mul_nonneg (by positivity) (by linarith [show (0 : ℝ) ≤ 8 / 7 by norm_num])
    have hC3nn : 0 ≤ C3 := by positivity
    refine ⟨max C2 C3, le_trans hC2nn (le_max_left _ _), ?_⟩
    filter_upwards [hClog] with N hClogN
    intro flow n s i j hij hN hs u hu0 huh Z hS5
    have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have hCdec_s : ∀ z : Phase, f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) :=
      fun z => hCdec s hsprof z
    have hNη : (1 : ℝ) ≤ (N : ℝ) ^ η := one_le_natCast_rpow hN hη
    have hμfin : IsFiniteMeasure (oneParticleMeasure (f s)) :=
      isFiniteMeasure_oneParticleMeasure_of_strong hf hs
    have hintK := integrable_fiberGoodK α χ row flow n s N i j u Z
      (hf := hf) (hrow := hrow) hN hs hS5
    refine ⟨hintK, ?_⟩
    -- real integral decomposition
    have h3int := integrable_fiberGoodSingle 3 α χ row flow n s N i j u Z hf hN hs hS5 (by linarith)
    have h2int := integrable_fiberGoodSingle 2 α χ row flow n s N i j u Z hf hN hs hS5 (by linarith)
    have hIntEq : (∫ z : Phase, fiberGoodK α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) =
        u * (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) +
          (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (f s))) := by
      have hfun : fiberGoodK α χ row flow n s N i j u Z =
          fun z : Phase => u * fiberGoodSingle 3 α χ row flow n s N i j u Z z +
            fiberGoodSingle 2 α χ row flow n s N i j u Z z := by
        funext z; exact fiberGoodK_eq_combination
      rw [hfun, integral_add (h3int.const_mul u) h2int, integral_const_mul]
    rw [hIntEq]
    -- bound the `l = 2` term
    have hI2 := integral_fiberGoodSingle_le (hf := hf) (row := row) (flow := flow)
      (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := (2 : ℝ)) (by linarith)
    have hS2 : (∑' m : ℕ,
        (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(2 - (row.d : ℝ))) *
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
        (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
          (signRstar row N) ^ (1 + (row.d : ℝ)) := by
      set β : ℝ := 2 - (row.d : ℝ) with hβdef
      have hβ0 : 0 < β := by rw [hβdef]; linarith
      have hβ3 : β < 3 := by rw [hβdef]; linarith
      have ha : 0 < signA row N := signA_pos row hN
      have hRpos : 0 < signRstar row N := signRstar_pos row hN
      have hL : 0 < 2 * signRstar row N := by positivity
      have h := tsum_dyadic_rpow_mul_cube_le ha hL hβ0 hβ3
      have h3β : 3 - β = 1 + (row.d : ℝ) := by rw [hβdef]; ring
      have hpowL : (2 * signRstar row N) ^ (1 + (row.d : ℝ)) =
          2 ^ (1 + (row.d : ℝ)) * (signRstar row N) ^ (1 + (row.d : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hRpos.le]
      have hpowR : (signA row N) ^ (1 + (row.d : ℝ)) ≤
          (signRstar row N) ^ (1 + (row.d : ℝ)) :=
        Real.rpow_le_rpow ha.le (signA_le_signRstar hrow hN) (by linarith)
      calc (∑' m : ℕ,
            (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-β) *
              ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)
          ≤ (2 * signRstar row N) ^ (3 - β) /
                (1 - (1 / 2 : ℝ) ^ (3 - β)) + (8 / 7 : ℝ) * (signA row N) ^ (3 - β) := h
        _ = (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)))) *
              (signRstar row N) ^ (1 + (row.d : ℝ)) +
              (8 / 7 : ℝ) * (signA row N) ^ (1 + (row.d : ℝ)) := by
            rw [h3β, hpowL]; ring
        _ ≤ (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)))) *
              (signRstar row N) ^ (1 + (row.d : ℝ)) +
              (8 / 7 : ℝ) * (signRstar row N) ^ (1 + (row.d : ℝ)) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpowR (by norm_num))
        _ = (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
              (signRstar row N) ^ (1 + (row.d : ℝ)) := by ring
    have hI2b : (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤ C2 * (signRstar row N) ^ (1 + (row.d : ℝ)) := by
      have hstep : 8 * K3 * (∑' m : ℕ,
          (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(2 - (row.d : ℝ))) *
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
          8 * K3 * ((2 ^ (1 + (row.d : ℝ)) /
              (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
              (signRstar row N) ^ (1 + (row.d : ℝ))) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
      exact hI2.trans (hstep.trans (le_of_eq (by
        show 8 * K3 * ((2 ^ (1 + (row.d : ℝ)) /
              (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
              (signRstar row N) ^ (1 + (row.d : ℝ))) = C2 * (signRstar row N) ^ (1 + (row.d : ℝ))
        ring)))
    -- bound the `l = 3` term (logarithmic since `d = 0`)
    have hI3 := integral_fiberGoodSingle_le (hf := hf) (row := row) (flow := flow)
      (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := (3 : ℝ)) (by linarith)
    have hS3 : (∑' m : ℕ,
        (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(3 - (row.d : ℝ))) *
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
        4 * (1 + Real.log ((2 * signRstar row N) / signA row N)) := by
      have ha : 0 < signA row N := signA_pos row hN
      have hRpos : 0 < signRstar row N := signRstar_pos row hN
      have hL : 0 < 2 * signRstar row N := by positivity
      have haL : signA row N ≤ 2 * signRstar row N := by
        have := signA_le_signRstar hrow hN; linarith
      have h := tsum_dyadic_rpow_mul_cube_three_le ha hL haL
      simpa [hd0] using h
    have hI3b : (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤ 32 * K3 * Clog * (N : ℝ) ^ η := by
      have hlog := hClogN
      have hstep1 : 8 * K3 * (∑' m : ℕ,
          (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(3 - (row.d : ℝ))) *
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
          8 * K3 * (4 * (1 + Real.log ((2 * signRstar row N) / signA row N))) :=
        mul_le_mul_of_nonneg_left hS3 (by positivity)
      have hstep2 : 8 * K3 * (4 * (1 + Real.log ((2 * signRstar row N) / signA row N))) =
          32 * K3 * (1 + Real.log ((2 * signRstar row N) / signA row N)) := by ring
      have hstep3 : 32 * K3 * (1 + Real.log ((2 * signRstar row N) / signA row N)) ≤
          32 * K3 * (Clog * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have hstep4 : 32 * K3 * (Clog * (N : ℝ) ^ η) = 32 * K3 * Clog * (N : ℝ) ^ η := by ring
      exact hI3.trans (hstep1.trans (hstep2.le.trans (hstep3.trans (le_of_eq hstep4))))
    -- combine (`d = 0` case)
    have hI2c : (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤ C2 * signRstar row N := by
      have h := hI2b
      rw [hd0, add_zero, Real.rpow_one] at h
      exact h
    have hI3c : (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤ C3 * (N : ℝ) ^ η := by
      change _ ≤ (32 * K3 * Clog) * (N : ℝ) ^ η
      exact hI3b
    have hRpowd : (signRstar row N) ^ (row.d : ℝ) = 1 := by rw [hd0]; simp
    have hI3u := mul_le_mul_of_nonneg_left hI3c hu0.le
    have hC2le : C2 ≤ max C2 C3 := le_max_left _ _
    have hC3le : C3 ≤ max C2 C3 := le_max_right _ _
    have hRnn : 0 ≤ signRstar row N := signRstar_nonneg row hN
    have hNηnn : 0 ≤ (N : ℝ) ^ η := by positivity
    have h1 : u * (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤ max C2 C3 * (N : ℝ) ^ η * u := by
      refine hI3u.trans ?_
      calc u * (C3 * (N : ℝ) ^ η) = C3 * (N : ℝ) ^ η * u := by ring
        _ ≤ max C2 C3 * (N : ℝ) ^ η * u := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC3le hNηnn) hu0.le
    have h2 : (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤ max C2 C3 * (N : ℝ) ^ η * signRstar row N := by
      refine hI2c.trans ?_
      calc C2 * signRstar row N ≤ max C2 C3 * signRstar row N :=
            mul_le_mul_of_nonneg_right hC2le hRnn
        _ ≤ max C2 C3 * (N : ℝ) ^ η * signRstar row N := by
            have := mul_le_mul_of_nonneg_left hNη hRnn
            nlinarith [show 0 ≤ max C2 C3 by linarith]
    have hsum_le : u * (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) +
        (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤
        max C2 C3 * (N : ℝ) ^ η * ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
      rw [hRpowd, mul_one]
      calc u * (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (f s))) +
          (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (f s)))
          ≤ max C2 C3 * (N : ℝ) ^ η * u +
              max C2 C3 * (N : ℝ) ^ η * signRstar row N := add_le_add h1 h2
        _ = max C2 C3 * (N : ℝ) ^ η * (u + signRstar row N) := by ring
    exact hsum_le
  · -- `d > 0` (subcritical row)
    let K3 : ℝ := 20 * Cdec * dirichletI2
    have hK3nn : 0 ≤ K3 := by
      rw [show K3 = 20 * Cdec * dirichletI2 from rfl]
      exact mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg
    let C2 : ℝ := 8 * K3 * (2 ^ (1 + (row.d : ℝ)) /
      (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7)
    let C3 : ℝ := 8 * K3 * (2 ^ (row.d : ℝ) /
      (1 - (1 / 2 : ℝ) ^ (row.d : ℝ)) + 8 / 7)
    have hC2nn : 0 ≤ C2 := by
      have hden : 0 < 1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)) := one_sub_half_rpow_pos (by linarith)
      have hpos : 0 ≤ 2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) := by positivity
      exact mul_nonneg (by positivity) (by linarith [show (0 : ℝ) ≤ 8 / 7 by norm_num])
    have hC3nn : 0 ≤ C3 := by
      have hden : 0 < 1 - (1 / 2 : ℝ) ^ (row.d : ℝ) := one_sub_half_rpow_pos hdpos
      have hpos : 0 ≤ 2 ^ (row.d : ℝ) / (1 - (1 / 2 : ℝ) ^ (row.d : ℝ)) := by positivity
      exact mul_nonneg (by positivity) (by linarith [show (0 : ℝ) ≤ 8 / 7 by norm_num])
    refine ⟨max C2 C3, le_trans hC2nn (le_max_left _ _), ?_⟩
    filter_upwards with N
    intro flow n s i j hij hN hs u hu0 huh Z hS5
    have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have hCdec_s : ∀ z : Phase, f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) :=
      fun z => hCdec s hsprof z
    have hNη : (1 : ℝ) ≤ (N : ℝ) ^ η := one_le_natCast_rpow hN hη
    have hintK := integrable_fiberGoodK α χ row flow n s N i j u Z
      (hf := hf) (hrow := hrow) hN hs hS5
    refine ⟨hintK, ?_⟩
    have h3int := integrable_fiberGoodSingle 3 α χ row flow n s N i j u Z hf hN hs hS5 (by linarith)
    have h2int := integrable_fiberGoodSingle 2 α χ row flow n s N i j u Z hf hN hs hS5 (by linarith)
    have hIntEq : (∫ z : Phase, fiberGoodK α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) =
        u * (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) +
          (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (f s))) := by
      have hfun : fiberGoodK α χ row flow n s N i j u Z =
          fun z : Phase => u * fiberGoodSingle 3 α χ row flow n s N i j u Z z +
            fiberGoodSingle 2 α χ row flow n s N i j u Z z := by
        funext z; exact fiberGoodK_eq_combination
      rw [hfun, integral_add (h3int.const_mul u) h2int, integral_const_mul]
    rw [hIntEq]
    have hI2 := integral_fiberGoodSingle_le (hf := hf) (row := row) (flow := flow)
      (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := (2 : ℝ)) (by linarith)
    have hI3 := integral_fiberGoodSingle_le (hf := hf) (row := row) (flow := flow)
      (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec_s (l := (3 : ℝ)) (by linarith)
    have hS2 : (∑' m : ℕ,
        (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(2 - (row.d : ℝ))) *
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
        (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
          (signRstar row N) ^ (1 + (row.d : ℝ)) := by
      set β : ℝ := 2 - (row.d : ℝ) with hβdef
      have hβ0 : 0 < β := by rw [hβdef]; linarith
      have hβ3 : β < 3 := by rw [hβdef]; linarith
      have ha : 0 < signA row N := signA_pos row hN
      have hRpos : 0 < signRstar row N := signRstar_pos row hN
      have hL : 0 < 2 * signRstar row N := by positivity
      have h := tsum_dyadic_rpow_mul_cube_le ha hL hβ0 hβ3
      have h3β : 3 - β = 1 + (row.d : ℝ) := by rw [hβdef]; ring
      have hpowL : (2 * signRstar row N) ^ (1 + (row.d : ℝ)) =
          2 ^ (1 + (row.d : ℝ)) * (signRstar row N) ^ (1 + (row.d : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hRpos.le]
      have hpowR : (signA row N) ^ (1 + (row.d : ℝ)) ≤
          (signRstar row N) ^ (1 + (row.d : ℝ)) :=
        Real.rpow_le_rpow ha.le (signA_le_signRstar hrow hN) (by linarith)
      calc (∑' m : ℕ,
            (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-β) *
              ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)
          ≤ (2 * signRstar row N) ^ (3 - β) /
                (1 - (1 / 2 : ℝ) ^ (3 - β)) + (8 / 7 : ℝ) * (signA row N) ^ (3 - β) := h
        _ = (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)))) *
              (signRstar row N) ^ (1 + (row.d : ℝ)) +
              (8 / 7 : ℝ) * (signA row N) ^ (1 + (row.d : ℝ)) := by rw [h3β, hpowL]; ring
        _ ≤ (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)))) *
              (signRstar row N) ^ (1 + (row.d : ℝ)) +
              (8 / 7 : ℝ) * (signRstar row N) ^ (1 + (row.d : ℝ)) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpowR (by norm_num))
        _ = (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
              (signRstar row N) ^ (1 + (row.d : ℝ)) := by ring
    have hS3 : (∑' m : ℕ,
        (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(3 - (row.d : ℝ))) *
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
        (2 ^ (row.d : ℝ) / (1 - (1 / 2 : ℝ) ^ (row.d : ℝ)) + 8 / 7) *
          (signRstar row N) ^ (row.d : ℝ) := by
      set β : ℝ := 3 - (row.d : ℝ) with hβdef
      have hβ0 : 0 < β := by rw [hβdef]; linarith
      have hβ3 : β < 3 := by rw [hβdef]; linarith
      have ha : 0 < signA row N := signA_pos row hN
      have hRpos : 0 < signRstar row N := signRstar_pos row hN
      have hL : 0 < 2 * signRstar row N := by positivity
      have h := tsum_dyadic_rpow_mul_cube_le ha hL hβ0 hβ3
      have h3β : 3 - β = (row.d : ℝ) := by rw [hβdef]; ring
      have hpowL : (2 * signRstar row N) ^ (row.d : ℝ) =
          2 ^ (row.d : ℝ) * (signRstar row N) ^ (row.d : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hRpos.le]
      have hpowR : (signA row N) ^ (row.d : ℝ) ≤ (signRstar row N) ^ (row.d : ℝ) :=
        Real.rpow_le_rpow ha.le (signA_le_signRstar hrow hN) hdpos.le
      calc (∑' m : ℕ,
            (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-β) *
              ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)
          ≤ (2 * signRstar row N) ^ (3 - β) /
                (1 - (1 / 2 : ℝ) ^ (3 - β)) + (8 / 7 : ℝ) * (signA row N) ^ (3 - β) := h
        _ = (2 ^ (row.d : ℝ) / (1 - (1 / 2 : ℝ) ^ (row.d : ℝ))) *
              (signRstar row N) ^ (row.d : ℝ) +
              (8 / 7 : ℝ) * (signA row N) ^ (row.d : ℝ) := by rw [h3β, hpowL]; ring
        _ ≤ (2 ^ (row.d : ℝ) / (1 - (1 / 2 : ℝ) ^ (row.d : ℝ))) *
              (signRstar row N) ^ (row.d : ℝ) +
              (8 / 7 : ℝ) * (signRstar row N) ^ (row.d : ℝ) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpowR (by norm_num))
        _ = (2 ^ (row.d : ℝ) / (1 - (1 / 2 : ℝ) ^ (row.d : ℝ)) + 8 / 7) *
              (signRstar row N) ^ (row.d : ℝ) := by ring
    have hI2b : (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤
        C2 * (signRstar row N) ^ (1 + (row.d : ℝ)) := by
      have hstep : 8 * K3 * (∑' m : ℕ,
          (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(2 - (row.d : ℝ))) *
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
          8 * K3 * ((2 ^ (1 + (row.d : ℝ)) /
              (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
              (signRstar row N) ^ (1 + (row.d : ℝ))) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
      exact hI2.trans (hstep.trans (le_of_eq (by
        show 8 * K3 * ((2 ^ (1 + (row.d : ℝ)) /
              (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
              (signRstar row N) ^ (1 + (row.d : ℝ))) = C2 * (signRstar row N) ^ (1 + (row.d : ℝ))
        ring)))
    have hI3b : (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤
        C3 * (signRstar row N) ^ (row.d : ℝ) := by
      have hstep : 8 * K3 * (∑' m : ℕ,
          (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(3 - (row.d : ℝ))) *
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) ≤
          8 * K3 * ((2 ^ (row.d : ℝ) /
              (1 - (1 / 2 : ℝ) ^ (row.d : ℝ)) + 8 / 7) *
              (signRstar row N) ^ (row.d : ℝ)) :=
        mul_le_mul_of_nonneg_left hS3 (by positivity)
      exact hI3.trans (hstep.trans (le_of_eq (by
        show 8 * K3 * ((2 ^ (row.d : ℝ) /
              (1 - (1 / 2 : ℝ) ^ (row.d : ℝ)) + 8 / 7) *
              (signRstar row N) ^ (row.d : ℝ)) = C3 * (signRstar row N) ^ (row.d : ℝ)
        ring)))
    have hRpow : (signRstar row N) ^ (1 + (row.d : ℝ)) =
        (signRstar row N) ^ (row.d : ℝ) * signRstar row N := by
      rw [add_comm, Real.rpow_add (signRstar_pos row hN)]
      rw [Real.rpow_one]
    have hRnn : 0 ≤ signRstar row N := signRstar_nonneg row hN
    have hRpow_nn : 0 ≤ (signRstar row N) ^ (row.d : ℝ) := Real.rpow_nonneg hRnn _
    have hNηnn : 0 ≤ (N : ℝ) ^ η := by positivity
    have hC2le : C2 ≤ max C2 C3 := le_max_left _ _
    have hC3le : C3 ≤ max C2 C3 := le_max_right _ _
    have h2le : (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤
        max C2 C3 * (N : ℝ) ^ η * (signRstar row N * (signRstar row N) ^ (row.d : ℝ)) := by
      have hI2c := hI2b
      rw [hRpow] at hI2c
      refine hI2c.trans ?_
      have hbase : 0 ≤ signRstar row N * (signRstar row N) ^ (row.d : ℝ) := by positivity
      calc C2 * ((signRstar row N) ^ (row.d : ℝ) * signRstar row N)
          = C2 * (signRstar row N * (signRstar row N) ^ (row.d : ℝ)) := by ring
        _ ≤ max C2 C3 * (signRstar row N * (signRstar row N) ^ (row.d : ℝ)) :=
            mul_le_mul_of_nonneg_right hC2le hbase
        _ ≤ max C2 C3 * (N : ℝ) ^ η * (signRstar row N * (signRstar row N) ^ (row.d : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hNη hbase
            nlinarith [show 0 ≤ max C2 C3 by linarith]
    have h3le : u * (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤
        max C2 C3 * (N : ℝ) ^ η * (u * (signRstar row N) ^ (row.d : ℝ)) := by
      have hI3u := mul_le_mul_of_nonneg_left hI3b hu0.le
      refine hI3u.trans ?_
      have huRnn : 0 ≤ u * (signRstar row N) ^ (row.d : ℝ) := by positivity
      calc u * (C3 * (signRstar row N) ^ (row.d : ℝ))
          = C3 * (u * (signRstar row N) ^ (row.d : ℝ)) := by ring
        _ ≤ max C2 C3 * (u * (signRstar row N) ^ (row.d : ℝ)) :=
            mul_le_mul_of_nonneg_right hC3le huRnn
        _ ≤ max C2 C3 * (N : ℝ) ^ η * (u * (signRstar row N) ^ (row.d : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hNη huRnn
            nlinarith [show 0 ≤ max C2 C3 by linarith]
    have hsum_le : u * (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) +
        (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
          ∂(oneParticleMeasure (f s))) ≤
        max C2 C3 * (N : ℝ) ^ η * ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
      calc u * (∫ z : Phase, fiberGoodSingle 3 α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (f s))) +
          (∫ z : Phase, fiberGoodSingle 2 α χ row flow n s N i j u Z z
            ∂(oneParticleMeasure (f s)))
          ≤ max C2 C3 * (N : ℝ) ^ η * (u * (signRstar row N) ^ (row.d : ℝ)) +
              max C2 C3 * (N : ℝ) ^ η *
                (signRstar row N * (signRstar row N) ^ (row.d : ℝ)) :=
            add_le_add h3le h2le
        _ = max C2 C3 * (N : ℝ) ^ η *
              ((u + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by ring
    exact hsum_le

end RieszChaos.ProofsB.S11
