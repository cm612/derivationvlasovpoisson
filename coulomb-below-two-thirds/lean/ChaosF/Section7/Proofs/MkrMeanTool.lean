module

public import ChaosF.Section7.Proofs.MkrMeanGate
public import ChaosF.Section7.Proofs.MkrMeanMarker
public import ChaosF.Section7.Proofs.SignedIncrRowDensity
public import ChaosF.Section7.Proofs.SignedIncrMarkerSupport
public import ChaosF.Section6.Proofs.PairCap
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Range and jet tools for multiplier and marker. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric MeasureTheory ChaosF.Proofs S6
open CoulombCutoff (Pos)
open scoped ContDiff

theorem mkr_radial_jets {φ : ℝ → ℝ} (h : RepulsiveChaos.RadialCutoff φ) (j : ℕ) :
    ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ j φ t‖ ≤ C := by
  have hs : ContDiff ℝ ∞ φ := h.smooth
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨1, fun t => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (h.range t).1]
    exact (h.range t).2
  refine (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := (1:ℝ)) (b := 2)) fun t ht => ?_
  have hev : ∃ c : ℝ, φ =ᶠ[nhds t] fun _ => c := by
    rcases lt_or_ge t 1 with h1 | h1
    · refine ⟨1, ?_⟩
      filter_upwards [Iio_mem_nhds h1] with u hu
      exact h.inner u (le_of_lt hu)
    · have h2 : 2 < t := by
        by_contra hc
        exact ht ⟨h1, not_lt.mp hc⟩
      refine ⟨0, ?_⟩
      filter_upwards [Ioi_mem_nhds h2] with u hu
      exact h.outer u (le_of_lt hu)
  obtain ⟨c, hc⟩ := hev
  rw [(hc.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj.ne']
  rfl

/-- The jets of a composition are linear in the jets of the inner function. -/
theorem mkr_comp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (G : ℝ) (hG : ∀ j, 1 ≤ j → j ≤ 8 → ∀ t, ‖iteratedFDeriv ℝ j g t‖ ≤ G)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) (q Q : ℝ) (hq : 0 ≤ q) (hqQ : q ≤ Q)
    (hb : ∀ m, 1 ≤ m → m ≤ 8 → ‖iteratedFDeriv ℝ m f x‖ ≤ q) :
    ∀ n, 1 ≤ n → n ≤ 8 → ‖iteratedFDeriv ℝ n (fun y => g (f y)) x‖ ≤ 256 * 40320 * G * max 1 Q ^ 8 * q := by
  intro n hn hn8
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have le_inf : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ∞ := fun k => WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 1 le_rfl (by norm_num) 0)
  set D := max 1 Q with hD
  have hD1 : (1:ℝ) ≤ D := le_max_left _ _
  have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hfd : fderiv ℝ (fun y => g (f y)) = fun y => (deriv g (f y)) • fderiv ℝ f y := by
    funext y
    exact (((hg.differentiable (by simp)) (f y)).hasDerivAt.comp_hasFDerivAt y
      ((hf.differentiable (by simp)) y).hasFDerivAt).fderiv
  rw [← norm_iteratedFDeriv_fderiv, hfd]
  have h1 : ContDiff ℝ ∞ (fun y => deriv g (f y)) := hdg.comp hf
  have h2 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_smul_le (N := ∞) h1 h2 x (le_inf m)).trans ?_
  have hterm : ∀ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fun y => deriv g (f y)) x‖ *
      ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ f) x‖ ≤ (m.choose a : ℝ) * (40320 * G * D ^ 8 * q) := by
    intro a ha
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : ‖iteratedFDeriv ℝ a (fun y => deriv g (f y)) x‖ ≤ (a.factorial : ℝ) * G * D ^ a := by
      refine norm_iteratedFDeriv_comp_le (N := ∞) hdg hf (le_inf a) x (fun i hi => ?_) (fun i hi hia => ?_)
      · have he : ‖iteratedFDeriv ℝ i (deriv g) (f x)‖ = ‖iteratedFDeriv ℝ (i + 1) g (f x)‖ := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            iteratedDeriv_succ']
        rw [he]
        exact hG (i + 1) (by omega) (by omega) _
      · exact (hb i hi (by omega)).trans (hqQ.trans ((le_max_right _ _).trans
          (le_self_pow₀ hD1 (by omega))))
    have h4 : ‖iteratedFDeriv ℝ (m - a) (fderiv ℝ f) x‖ ≤ q := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb _ (by omega) (by omega)
    have h5 : (a.factorial : ℝ) ≤ 40320 := by
      have : a.factorial ≤ Nat.factorial 8 := Nat.factorial_le (by omega)
      exact_mod_cast this
    have h6 : D ^ a ≤ D ^ 8 := pow_le_pow_right₀ hD1 (by omega)
    refine mul_le_mul (h3.trans ?_) h4 (norm_nonneg _) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h5 hG0) h6 (by positivity) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) = 2 ^ m := by exact_mod_cast Nat.sum_range_choose m
  rw [hsum]
  have h7 : (2:ℝ) ^ m ≤ 256 := (pow_le_pow_right₀ (by norm_num) (by omega : m ≤ 8)).trans_eq (by norm_num)
  have h8 : 0 ≤ 40320 * G * D ^ 8 * q := by positivity
  exact (mul_le_mul_of_nonneg_right h7 h8).trans_eq (by ring)

theorem mkr_mult_mem_aux {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hP : F.P.Ok) (i j : Fin N) :
    0 ≤ F.mult s Z i j ∧ F.mult s Z i j ≤ 1 := by
  unfold Pred.mult
  have h : ∀ k : Fin N, 0 ≤ F.P.χ (gz 2 N * F.Lrow s Z i k) * F.P.χ (gz 2 N * F.Lrow s Z j k) ∧
      F.P.χ (gz 2 N * F.Lrow s Z i k) * F.P.χ (gz 2 N * F.Lrow s Z j k) ≤ 1 := fun k =>
    ⟨mul_nonneg (hP.χ.range _).1 (hP.χ.range _).1,
      (mul_le_of_le_one_left (hP.χ.range _).1 (hP.χ.range _).2).trans (hP.χ.range _).2⟩
  exact ⟨Finset.prod_nonneg fun k _ => (h k).1, Finset.prod_le_one₀ (fun k _ => (h k).1) fun k _ => (h k).2⟩

theorem mkr_mw_mem_aux {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hP : F.P.Ok) (E : ℝ → ℝ)
    (hE : ∀ t, E t ∈ Icc (0:ℝ) 1) (i k : Fin N) : 0 ≤ F.mw s Z E i k ∧ F.mw s Z E i k ≤ 1 := by
  unfold Pred.mw PartF.Level1.markerW
  set g : Pos → ℝ := fun ξ => ⨆ t : Icc F.α F.θ,
    E t * F.P.ωm ((scRf N)⁻¹ * ‖(F.rel s Z i k t).1 + scRf N • ξ‖) with hg
  have hg01 : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1 := by
    intro ξ
    have h1 : ∀ t : Icc F.α F.θ, 0 ≤ E t * F.P.ωm ((scRf N)⁻¹ * ‖(F.rel s Z i k t).1 + scRf N • ξ‖) ∧
        E t * F.P.ωm ((scRf N)⁻¹ * ‖(F.rel s Z i k t).1 + scRf N • ξ‖) ≤ 1 := fun t =>
      mul_unit_bounds (hE t) (hP.ωm.2.1 _)
    refine ⟨Real.iSup_nonneg fun t => (h1 t).1, Real.iSup_le (fun t => (h1 t).2) zero_le_one⟩
  have hψ0 := hP.ψm.nonneg
  have hψi : Integrable F.P.ψm := by
    refine hP.ψm.smooth.continuous.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0:Pos) 1) fun y hy => hP.ψm.support y ?_
    have : 1 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
    linarith
  refine ⟨integral_nonneg fun ξ => mul_nonneg (hψ0 ξ) (hg01 ξ).1, ?_⟩
  exact (integral_mono_of_nonneg (ae_of_all _ fun ξ => mul_nonneg (hψ0 ξ) (hg01 ξ).1) hψi
    (ae_of_all _ fun ξ => mul_le_of_le_one_right (hψ0 ξ) (hg01 ξ).2)).trans_eq hP.ψm.one

theorem mkr_mark_mem_aux {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hP : F.P.Ok) (E : ℝ → ℝ)
    (hE : ∀ t, E t ∈ Icc (0:ℝ) 1) (i j : Fin N) : 0 ≤ F.mark s Z E i j ∧ F.mark s Z E i j ≤ 1 := by
  unfold Pred.mark
  have h : ∀ k : Fin N, 0 ≤ (1 - F.mw s Z E i k) * (1 - F.mw s Z E j k) ∧
      (1 - F.mw s Z E i k) * (1 - F.mw s Z E j k) ≤ 1 := by
    intro k
    have h1 := mkr_mw_mem_aux s Z hP E hE i k
    have h2 := mkr_mw_mem_aux s Z hP E hE j k
    exact mul_unit_bounds ⟨by linarith [h1.2], by linarith [h1.1]⟩ ⟨by linarith [h2.2], by linarith [h2.1]⟩
  exact ⟨Finset.prod_nonneg fun k _ => (h k).1, Finset.prod_le_one₀ (fun k _ => (h k).1) fun k _ => (h k).2⟩

theorem mkr_chi_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (G : ℝ) (hG : ∀ j ≤ 8, ∀ t, ‖iteratedFDeriv ℝ j g t‖ ≤ G) (a CR B Q : ℝ) (L : E → ℝ)
    (hL : ContDiff ℝ ∞ L) (x : E) (ha : 0 ≤ a) (hCR : 0 ≤ CR) (hB : 0 ≤ B) (hQ : CR * (a * B) ≤ Q)
    (hb : ∀ m, 1 ≤ m → m ≤ 8 → ‖iteratedFDeriv ℝ m L x‖ ≤ CR * B) (n : ℕ) (hn : 1 ≤ n) (hn8 : n ≤ 8) :
    ‖iteratedFDeriv ℝ n (fun y => g (a * L y)) x‖ ≤ 256 * 40320 * G * max 1 Q ^ 8 * (CR * (a * B)) := by
  refine mkr_comp_linear g hg G (fun j _ hj t => hG j hj t) (fun y => a * L y) (contDiff_const.mul hL) x
    (CR * (a * B)) Q (mul_nonneg hCR (mul_nonneg ha hB)) hQ (fun m hm1 hm8 => ?_) n hn hn8
  have le_inf : ((m:ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞) ≤ ⊤)
  have he : iteratedFDeriv ℝ m (fun y => a * L y) x = a • iteratedFDeriv ℝ m L x :=
    iteratedFDeriv_const_smul_apply' (a := a) (hL.of_le le_inf).contDiffAt
  rw [he, norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (hb m hm1 hm8) ha).trans_eq (by ring)

end ChaosF.S7
