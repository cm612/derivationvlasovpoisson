module

public import ChaosF.Final.Further

/-! # Part F: the class `SmoothCore` is non-empty (TeX L209-216)

TeX, `coulomb-below-two-thirds/Coulomb-739.tex`, L209-216 (Remark, smooth repulsive forces):
```
Fix $r_N=\exp(-p^2)$. Replace $g$ in~\eqref{eq:core} for
$\eps r<r_N$ by a smooth join to a linear profile at zero,
keeping the force bounded by $C\eps^{-2}$.
```

`smooth_core_exists`: for the parameters of `main_smooth_core` there is `C₁ ≥ 1` (here `C₁ = 4`) such that every `N ≥ 2`
admits a `SmoothCore ζ β C₁ N K`. Construction: `K x = k(‖x‖) • x` with the radial profile
`k(s) = (1 - φ s) g(s) + φ s · ε^{-2}/r`, where `g(s) = ε^{-2} coreProfile(s/ε)/s` is the core force, `ε = coreRadius β N`,
`r = exp(-p²)`, and `φ` is a smooth bump equal to `1` on `[0, r/2]` and `0` on `[r, ∞)`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The smooth bump `φ` of the join: `1` on `[-r/2, r/2]`, `0` outside `(-r, r)`. -/
noncomputable def ext_bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) :=
  ⟨r / 2, r, by positivity, by linarith⟩

theorem ext_bump_one (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r / 2) :
    ext_bump r hr s = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  show s ∈ Metric.closedBall (0 : ℝ) (r / 2)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hs]
  exact hsr

theorem ext_bump_zero (r : ℝ) (hr : 0 < r) (s : ℝ) (hsr : r ≤ s) : ext_bump r hr s = 0 := by
  apply ContDiffBump.zero_of_le_dist
  show r ≤ dist s 0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
  exact hsr

/-- The radial profile of the join. -/
noncomputable def ext_kk (ζ : ℝ → ℝ) (ε r : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - φ s) * (ε ^ (-2 : ℝ) * coreProfile ζ (s / ε) * s⁻¹) + φ s * (ε ^ (-2 : ℝ) / r)

/-- The core profile is nonnegative and at most `3` on `(0, ∞)`. -/
theorem ext_cp_bounds {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) :
    0 ≤ coreProfile ζ s ∧ coreProfile ζ s ≤ 3 := by
  have hσ : (0 : ℝ) ≤ 1 - sigmaStar := by unfold sigmaStar eta; norm_num
  have ha0 : 0 ≤ s ^ (1 - sigmaStar) := Real.rpow_nonneg hs.le _
  have hb : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
    rw [Real.rpow_neg hs.le, Real.rpow_two]
  have hb0 : 0 ≤ s ^ (-2 : ℝ) := Real.rpow_nonneg hs.le _
  have hz := hζ.mem_Icc s hs.le
  unfold coreProfile
  rcases le_or_gt s (3 / 4) with h1 | h1
  · rw [hζ.one_of_le s hs.le h1]
    have hs1 : s ≤ 1 := by linarith
    have ha1 : s ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hs.le hs1 hσ
    have e : (1 : ℝ) * s ^ (1 - sigmaStar) + (1 - 1) * s ^ (-2 : ℝ) = s ^ (1 - sigmaStar) := by ring
    rw [e]
    exact ⟨ha0, ha1.trans (by norm_num)⟩
  · rcases le_or_gt 1 s with h2 | h2
    · rw [hζ.zero_of_ge s h2]
      have e : (0 : ℝ) * s ^ (1 - sigmaStar) + (1 - 0) * s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
        rw [hb]; ring
      rw [e]
      have hs2 : 1 ≤ s ^ 2 := by nlinarith
      exact ⟨by positivity, (inv_le_one_of_one_le₀ hs2).trans (by norm_num)⟩
    · have hs1 : s ≤ 1 := h2.le
      have ha1 : s ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hs.le hs1 hσ
      have hs2 : (9 / 16 : ℝ) ≤ s ^ 2 := by nlinarith
      have hb2 : (s ^ 2)⁻¹ ≤ 16 / 9 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 16) hs2
        norm_num at this
        linarith
      have p1 : coreProfile ζ s ≥ 0 := by
        unfold coreProfile
        exact add_nonneg (mul_nonneg hz.1 ha0) (mul_nonneg (by linarith [hz.2]) hb0)
      refine ⟨p1, ?_⟩
      have q1 : ζ s * s ^ (1 - sigmaStar) ≤ 1 := by nlinarith [hz.1, hz.2]
      have q2 : (1 - ζ s) * s ^ (-2 : ℝ) ≤ 16 / 9 := by
        rw [hb]; nlinarith [hz.1, hz.2]
      linarith

/-- The core profile is smooth on `(0, ∞)`. -/
theorem ext_cp_smooth {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (coreProfile ζ) s := by
  have hz : ContDiffAt ℝ ∞ ζ s := hζ.smooth.contDiffAt (Ici_mem_nhds hs)
  have ha : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (1 - sigmaStar)) s :=
    Real.contDiffAt_rpow_const_of_ne hs.ne'
  have hb : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (-2 : ℝ)) s :=
    Real.contDiffAt_rpow_const_of_ne hs.ne'
  unfold coreProfile
  exact (hz.mul ha).add ((contDiffAt_const.sub hz).mul hb)

/-- `k(s) ≥ 0` for `s ≥ 0`. -/
theorem ext_kk_nonneg {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ext_kk ζ ε r φ s := by
  unfold ext_kk
  have hE : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hl : 0 ≤ ε ^ (-2 : ℝ) / r := by positivity
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    simp only [inv_zero, mul_zero, zero_add]
    exact mul_nonneg (hφ 0).1 hl
  · have hcp := ext_cp_bounds hζ (div_pos h hε)
    have h1 : 0 ≤ 1 - φ s := by linarith [(hφ s).2]
    have h2 : 0 ≤ ε ^ (-2 : ℝ) * coreProfile ζ (s / ε) * s⁻¹ :=
      mul_nonneg (mul_nonneg hE.le hcp.1) (inv_nonneg.2 hs)
    exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg (hφ s).1 hl)

/-- `s k(s) ≤ 4 ε^{-2}` for `s ≥ 0`. -/
theorem ext_kk_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {φ : ℝ → ℝ}
    (hφ : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1) (hφr : ∀ s, r ≤ s → φ s = 0) {s : ℝ} (hs : 0 ≤ s) :
    s * ext_kk ζ ε r φ s ≤ 4 * ε ^ (-2 : ℝ) := by
  unfold ext_kk
  have hE : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε _
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    simp only [zero_mul]
    linarith
  · have hcp := ext_cp_bounds hζ (div_pos h hε)
    have hsinv : s * s⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    have e : s * ((1 - φ s) * (ε ^ (-2 : ℝ) * coreProfile ζ (s / ε) * s⁻¹) + φ s * (ε ^ (-2 : ℝ) / r)) =
        (1 - φ s) * (ε ^ (-2 : ℝ) * coreProfile ζ (s / ε)) + φ s * (ε ^ (-2 : ℝ) / r) * s := by
      linear_combination ((1 - φ s) * (ε ^ (-2 : ℝ) * coreProfile ζ (s / ε))) * hsinv
    rw [e]
    have hX : 0 ≤ ε ^ (-2 : ℝ) * coreProfile ζ (s / ε) := mul_nonneg hE.le hcp.1
    have b1 : (1 - φ s) * (ε ^ (-2 : ℝ) * coreProfile ζ (s / ε)) ≤ 3 * ε ^ (-2 : ℝ) := by
      have u1 := mul_le_of_le_one_left hX (show 1 - φ s ≤ 1 by linarith [(hφ s).1])
      have u2 := mul_le_mul_of_nonneg_left hcp.2 hE.le
      linarith
    have b2 : φ s * (ε ^ (-2 : ℝ) / r) * s ≤ ε ^ (-2 : ℝ) := by
      rcases lt_or_ge s r with hsr | hsr
      · have hEr : 0 ≤ ε ^ (-2 : ℝ) / r * s := by positivity
        have u1 : φ s * (ε ^ (-2 : ℝ) / r * s) ≤ ε ^ (-2 : ℝ) / r * s :=
          mul_le_of_le_one_left hEr (hφ s).2
        have u2 : ε ^ (-2 : ℝ) / r * s ≤ ε ^ (-2 : ℝ) / r * r :=
          mul_le_mul_of_nonneg_left hsr.le (by positivity)
        have u3 : ε ^ (-2 : ℝ) / r * r = ε ^ (-2 : ℝ) := div_mul_cancel₀ _ hr.ne'
        rw [mul_assoc]
        linarith
      · rw [hφr s hsr, zero_mul, zero_mul]
        exact hE.le
    linarith

/-- The radial profile gives a smooth force on `Pos`. -/
theorem ext_smooth_of {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {φ : ℝ → ℝ}
    (hφs : ContDiff ℝ ∞ φ) (hφ1 : ∀ s, 0 ≤ s → s ≤ r / 2 → φ s = 1) :
    ContDiff ℝ ∞ (fun x : Pos => ext_kk ζ ε r φ ‖x‖ • x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hscal : ContDiffAt ℝ ∞ (fun y : Pos => ext_kk ζ ε r φ ‖y‖) x := by
    by_cases hx : ‖x‖ < r / 2
    · refine (contDiffAt_const (c := ε ^ (-2 : ℝ) / r)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      have hy' : ‖y‖ < r / 2 := hy
      unfold ext_kk
      rw [hφ1 ‖y‖ (norm_nonneg y) hy'.le]
      simp only [sub_self, zero_mul, one_mul, zero_add]
    · have hx' : r / 2 ≤ ‖x‖ := not_lt.1 hx
      have hx0 : x ≠ 0 := by
        intro h
        rw [h, norm_zero] at hx'
        linarith
      have hn : ContDiffAt ℝ ∞ (fun y : Pos => ‖y‖) x := contDiffAt_norm ℝ hx0
      have hφc : ContDiffAt ℝ ∞ (fun y : Pos => φ ‖y‖) x := hφs.contDiffAt.comp x hn
      have hcp : ContDiffAt ℝ ∞ (fun y : Pos => coreProfile ζ (‖y‖ / ε)) x :=
        ContDiffAt.comp x (ext_cp_smooth hζ (div_pos (norm_pos_iff.2 hx0) hε)) (hn.div_const ε)
      have hinv : ContDiffAt ℝ ∞ (fun y : Pos => ‖y‖⁻¹) x := hn.inv (norm_ne_zero_iff.2 hx0)
      unfold ext_kk
      exact ((contDiffAt_const.sub hφc).mul ((contDiffAt_const.mul hcp).mul hinv)).add
        (hφc.mul contDiffAt_const)
  exact hscal.smul contDiffAt_id

/-- The construction for general `ε, r > 0`: a smooth radial force equal to the core force outside radius `r`,
linear inside `r/2`, bounded by `4 ε^{-2}`. -/
theorem ext_core_of {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ K : Pos → Pos, ContDiff ℝ ∞ K ∧ (∃ k : ℝ → ℝ, (∀ t, 0 ≤ k t) ∧ ∀ x, K x = k ‖x‖ • x) ∧
      (∃ δ l : ℝ, 0 < δ ∧ ∀ x : Pos, ‖x‖ ≤ δ → K x = l • x) ∧
      (∀ x : Pos, r ≤ ‖x‖ → K x = coreForce ζ ε x) ∧ (∀ x : Pos, ‖K x‖ ≤ 4 * ε ^ (-2 : ℝ)) := by
  have hφs : ContDiff ℝ ∞ ⇑(ext_bump r hr) := (ext_bump r hr).contDiff
  have hφ01 : ∀ s, 0 ≤ (ext_bump r hr) s ∧ (ext_bump r hr) s ≤ 1 :=
    fun s => ⟨(ext_bump r hr).nonneg, (ext_bump r hr).le_one⟩
  have hφr : ∀ s, r ≤ s → (ext_bump r hr) s = 0 := fun s hsr => ext_bump_zero r hr s hsr
  have hφ1 : ∀ s, 0 ≤ s → s ≤ r / 2 → (ext_bump r hr) s = 1 := fun s hs hsr => ext_bump_one r hr s hs hsr
  have hE : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε _
  refine ⟨fun x => ext_kk ζ ε r ⇑(ext_bump r hr) ‖x‖ • x, ext_smooth_of hζ hε hr hφs hφ1,
    ⟨fun t => ext_kk ζ ε r ⇑(ext_bump r hr) |t|, fun t => ext_kk_nonneg hζ hε hr hφ01 (abs_nonneg t),
      fun x => by simp only [abs_norm]⟩,
    ⟨r / 2, ε ^ (-2 : ℝ) / r, by positivity, fun x hx => ?_⟩,
    fun x hxr => ?_, fun x => ?_⟩
  · have h1 := ext_bump_one r hr ‖x‖ (norm_nonneg x) hx
    simp only [ext_kk, h1, sub_self, zero_mul, one_mul, zero_add]
  · have hx0 : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hxr
      linarith
    have hk : ext_kk ζ ε r ⇑(ext_bump r hr) ‖x‖ = ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε) * ‖x‖⁻¹ := by
      unfold ext_kk
      rw [ext_bump_zero r hr ‖x‖ hxr]
      ring
    show ext_kk ζ ε r ⇑(ext_bump r hr) ‖x‖ • x = coreForce ζ ε x
    rw [hk]
    unfold coreForce
    rw [if_neg hx0, mul_smul]
  · have hn : 0 ≤ ‖x‖ := norm_nonneg x
    have hb := ext_kk_bound hζ hε hr hφ01 hφr hn
    have hK : ‖ext_kk ζ ε r ⇑(ext_bump r hr) ‖x‖ • x‖ = ext_kk ζ ε r ⇑(ext_bump r hr) ‖x‖ * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (ext_kk_nonneg hζ hε hr hφ01 hn), mul_comm]
    show ‖ext_kk ζ ε r ⇑(ext_bump r hr) ‖x‖ • x‖ ≤ _
    rw [hK]
    linarith

/-- **Smooth cores exist (TeX L209-216).** With `C₁ = 4 ≥ 1`, every `N ≥ 2` admits a `SmoothCore ζ β C₁ N K`. -/
theorem smooth_core_exists (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ N : ℕ, 2 ≤ N → ∃ K : Pos → Pos, SmoothCore ζ β C₁ N K := by
  refine ⟨4, by norm_num, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hN0 _
  have hr : 0 < Real.exp (-likelihoodScale N ^ 2) := Real.exp_pos _
  obtain ⟨K, h1, ⟨k, hk0, hk⟩, ⟨δ, l, hδ, hl⟩, h4, h5⟩ := ext_core_of hζ hε hr
  exact ⟨K, { smooth := h1
              radial := ⟨k, hk0, hk⟩
              linear := ⟨δ, l, hδ, hl⟩
              eq_core := fun x hx => h4 x hx
              bounded := fun x => h5 x }⟩

end ChaosF
