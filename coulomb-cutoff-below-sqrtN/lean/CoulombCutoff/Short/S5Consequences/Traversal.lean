module

public import CoulombCutoff.Short.S5Consequences.Neighbours
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Remark 6: traversal of the annulus

Realises "A visiting pair contributes at least one to `H_ij(0) + r⁻¹ ∫_0^T H_ij(t) dt` by
traversal of the annulus" (rev4 L781-782, R4.5.2, Q12; node A.S5.7).

Lean form: a deterministic statement about any particle flow, with *no* hypothesis on the
cutoff kernel and no restriction `r ≥ ε`: if `|x_i - x_j| ≤ r` at some `t ∈ [0, T]`, then either
`|x_i - x_j|(0) ≤ 2r` (so `H_ij(0) ≥ 1`) or the pair crosses the annulus `r ≤ |x| ≤ 2r`, which
takes `∫ |v_i| + |v_j| ≥ ∫ |ẋ_i - ẋ_j| ≥ r` over a time set where `|x_i - x_j| ≤ 2r`, so that
`r⁻¹ ∫ H_ij ≥ 1`.
Differs from the paper (Q12): the paper speaks of near-rectilinear motion; the proof only
needs `|ẋ_i - ẋ_j| ≤ |v_i| + |v_j|`, which holds for the particle system whatever `K_ε`.

Main declarations: `visit_contributes_to_H`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Traversal of the annulus** (rev4 R4.5.2; A.S5.7): if the pair `(i, j)` is within `r` at some
time of `[0, T]`, then `1 ≤ H_ij(0) + r⁻¹ ∫_0^T H_ij(t) dt`. -/
theorem visit_contributes_to_H {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (Z₀ : Config N) (i j : Fin N) {T r : ℝ} (hT : 0 ≤ T)
    (hr : 0 < r)
    (hvisit : ∃ t ∈ Set.Icc (0 : ℝ) T, ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ ≤ r) :
    1 ≤ pairH r Z₀ i j + r⁻¹ * ∫ t in Set.Icc (0 : ℝ) T, pairH r (Φ t Z₀) i j := by
  obtain ⟨t₁, ht₁, hd₁⟩ := hvisit
  -- regularity of the two trajectories
  have hZ : ∀ k t, HasDerivAt (fun s => Φ s Z₀ k) ((Φ t Z₀ k).2, particleForce Kε (Φ t Z₀) k) t :=
    fun k t => hasDerivAt_pi.1 (hΦ.deriv Z₀ t) k
  set y : ℝ → Pos := fun t => (Φ t Z₀ i).1 - (Φ t Z₀ j).1 with hydef
  set y' : ℝ → Pos := fun t => (Φ t Z₀ i).2 - (Φ t Z₀ j).2 with hy'def
  have hy : ∀ t, HasDerivAt y (y' t) t := by
    intro t
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt t (hZ i t)
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt t (hZ j t)
    exact h1.sub h2
  have hZc : ∀ k, Continuous fun s => Φ s Z₀ k := fun k =>
    continuous_iff_continuousAt.2 fun t => (hZ k t).continuousAt
  have hyc : Continuous y := (continuous_fst.comp (hZc i)).sub (continuous_fst.comp (hZc j))
  have hy'c : Continuous y' := (continuous_snd.comp (hZc i)).sub (continuous_snd.comp (hZc j))
  set H : ℝ → ℝ := fun t => pairH r (Φ t Z₀) i j with hHdef
  set G : ℝ → ℝ := fun t => 1 + ‖(Φ t Z₀ i).2‖ + ‖(Φ t Z₀ j).2‖ with hGdef
  have hGc : Continuous G :=
    (continuous_const.add (continuous_snd.comp (hZc i)).norm).add (continuous_snd.comp (hZc j)).norm
  have hG1 : ∀ t, 1 ≤ G t := fun t => by
    simp only [hGdef]; linarith [norm_nonneg (Φ t Z₀ i).2, norm_nonneg (Φ t Z₀ j).2]
  have hH_eq : ∀ t, H t = G t * if ‖y t‖ ≤ 2 * r then 1 else 0 := fun t => rfl
  have hH_nn : ∀ t, 0 ≤ H t := fun t => by
    rw [hH_eq]; exact mul_nonneg (by linarith [hG1 t]) (by split_ifs <;> norm_num)
  have hH_le : ∀ t, H t ≤ G t := fun t => by
    rw [hH_eq]; split_ifs <;> linarith [hG1 t]
  have hH_meas : Measurable H := by
    have hs : MeasurableSet {t | ‖y t‖ ≤ 2 * r} :=
      (isClosed_le hyc.norm continuous_const).measurableSet
    have : H = fun t => G t * Set.indicator {t | ‖y t‖ ≤ 2 * r} (fun _ => (1 : ℝ)) t := by
      funext t; rw [hH_eq]; simp [Set.indicator_apply]
    rw [this]
    exact hGc.measurable.mul (measurable_const.indicator hs)
  have hH_int : IntegrableOn H (Set.Icc (0 : ℝ) T) := by
    refine Integrable.mono' (hGc.continuousOn.integrableOn_compact isCompact_Icc)
      hH_meas.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn t)]; exact hH_le t
  have hI_nn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) T, H t :=
    setIntegral_nonneg measurableSet_Icc fun t _ => hH_nn t
  by_cases h0 : ‖y 0‖ ≤ 2 * r
  · have : 1 ≤ pairH r Z₀ i j := by
      have hz : Φ 0 Z₀ = Z₀ := hΦ.zero Z₀
      have := hH_eq 0
      simp only [hHdef, hz, h0, ite_true, mul_one] at this
      rw [this]; simpa [hGdef, hz] using hG1 0
    have : 0 ≤ r⁻¹ * ∫ t in Set.Icc (0 : ℝ) T, H t := mul_nonneg (inv_nonneg.2 hr.le) hI_nn
    linarith
  push Not at h0
  -- the last time before `t₁` at which `|y| ≥ 2r`
  set S : Set ℝ := Set.Icc 0 t₁ ∩ {s | 2 * r ≤ ‖y s‖} with hSdef
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hyc.norm)
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁.1⟩, h0.le⟩
  set s₀ := sSup S with hs₀def
  have hs₀S : s₀ ∈ S := hSc.sSup_mem ⟨0, hS0⟩
  have hs₀t : s₀ < t₁ := by
    rcases hs₀S.1.2.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := hs₀S.2
      have h2 : ‖y t₁‖ ≤ r := hd₁
      rw [h] at h1; have h3 : 2 * r ≤ ‖y t₁‖ := h1; linarith
  have hafter : ∀ s ∈ Set.Ioc s₀ t₁, ‖y s‖ ≤ 2 * r := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have hsS : s ∈ S := ⟨⟨(hs₀S.1.1).trans hs.1.le, hs.2⟩, hcon.le⟩
    have := le_csSup hSc.bddAbove hsS
    linarith [hs.1]
  -- `r ≤ ∫_{s₀}^{t₁} |y'|`
  have hftc : ∫ s in s₀..t₁, y' s = y t₁ - y s₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hy s)
      (hy'c.intervalIntegrable _ _)
  have hr_le : r ≤ ∫ s in s₀..t₁, ‖y' s‖ := by
    have h1 : ‖y t₁ - y s₀‖ ≤ ∫ s in s₀..t₁, ‖y' s‖ := by
      rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hs₀t.le
    have h2 : ‖y s₀‖ - ‖y t₁‖ ≤ ‖y t₁ - y s₀‖ := by
      rw [norm_sub_rev (y t₁) (y s₀)]; exact norm_sub_norm_le _ _
    have h3 : 2 * r ≤ ‖y s₀‖ := hs₀S.2
    have h4 : ‖y t₁‖ ≤ r := hd₁
    linarith
  have hy'G : ∀ s, ‖y' s‖ ≤ G s := fun s => by
    have := norm_sub_le (Φ s Z₀ i).2 (Φ s Z₀ j).2
    simp only [hy'def, hGdef]; linarith
  have hsub : Set.Ioc s₀ t₁ ⊆ Set.Icc 0 T := fun s hs =>
    ⟨(hs₀S.1.1).trans hs.1.le, hs.2.trans ht₁.2⟩
  have hstep : ∫ s in s₀..t₁, ‖y' s‖ ≤ ∫ t in Set.Icc (0 : ℝ) T, H t := by
    rw [intervalIntegral.integral_of_le hs₀t.le]
    calc ∫ s in Set.Ioc s₀ t₁, ‖y' s‖ ≤ ∫ s in Set.Ioc s₀ t₁, H s := by
          refine setIntegral_mono_on (hy'c.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (hH_int.mono_set hsub) measurableSet_Ioc fun s hs => ?_
          simp only [hH_eq, hafter s hs, ite_true, mul_one]; exact hy'G s
      _ ≤ ∫ t in Set.Icc (0 : ℝ) T, H t :=
          setIntegral_mono_set hH_int (ae_of_all _ fun t => hH_nn t)
            (Filter.Eventually.of_forall hsub)
  have hP0 : 0 ≤ pairH r Z₀ i j := by
    have := hH_nn 0; simpa [hHdef, hΦ.zero Z₀] using this
  have : 1 ≤ r⁻¹ * ∫ t in Set.Icc (0 : ℝ) T, H t := by
    rw [le_inv_mul_iff₀ hr, mul_one]; linarith
  linarith

end CoulombCutoff
