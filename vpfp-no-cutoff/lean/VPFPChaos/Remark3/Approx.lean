module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Smooth approximations of `min(·,Λ)` and of `(·)_+` (Remark 3, R3.12)

`phi_approx_of_pos`: the primitive `Φ(s) = ∫_0^s G`, `G(u) = smoothTransition(u/δ)`, is smooth, vanishes on `s ≤ 0`,
has `0 ≤ Φ' = G ≤ 1`, `Φ'' = G' ≥ 0`, and `|Φ(s) - s_+| ≤ δ`. `trunc_approx` uses `Θ(r) = r - Φ(r - Λ)`, which is concave
and satisfies `min(r,Λ) = r - (r-Λ)_+`. -/

@[expose] public section

namespace VPFPChaos.Remark3

open Set Filter Topology

/-- The derivative of the primitive `u ↦ ∫_a^u G` of a continuous `G`. -/
lemma integral_hasDerivAt_of_cont {G : ℝ → ℝ} (hG : Continuous G) (a r : ℝ) :
    HasDerivAt (fun u => ∫ x in a..u, G x) (G r) r :=
  (hG.integral_hasStrictDerivAt a r).hasDerivAt

/-- The primitive of a smooth function is smooth. -/
lemma contDiff_integral_of_contDiff {G : ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => ∫ x in a..u, G x) := by
  rw [contDiff_infty_iff_deriv]
  have hd : deriv (fun u => ∫ x in a..u, G x) = G := by
    funext r
    exact (integral_hasDerivAt_of_cont hG.continuous a r).deriv
  refine ⟨fun r => (integral_hasDerivAt_of_cont hG.continuous a r).differentiableAt, ?_⟩
  rw [hd]
  exact hG

/-- The smooth convex approximation of `s ↦ s_+` with error `δ`, vanishing on `s ≤ 0` (parametric form). -/
lemma phi_approx_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ s, s ≤ 0 → Φ s = 0) ∧
      (∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1) ∧ (∀ s, 0 ≤ iteratedDeriv 2 Φ s) ∧
      ∀ s, |Φ s - max 0 s| ≤ δ := by
  set G : ℝ → ℝ := fun u => Real.smoothTransition (u / δ) with hGdef
  have hGc : ContDiff ℝ (⊤ : ℕ∞) G :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  have hGcont : Continuous G := hGc.continuous
  have hGmono : Monotone G := fun a b hab =>
    Real.smoothTransition.monotone (by gcongr)
  have hGnn : ∀ u, 0 ≤ G u := fun u => Real.smoothTransition.nonneg _
  have hG1 : ∀ u, G u ≤ 1 := fun u => Real.smoothTransition.le_one _
  have hderiv : ∀ s, deriv (fun s => ∫ u in (0 : ℝ)..s, G u) s = G s :=
    fun s => (integral_hasDerivAt_of_cont hGcont 0 s).deriv
  have hzeroneg : ∀ s : ℝ, s ≤ 0 → (∫ u in (0 : ℝ)..s, G u) = 0 := by
    intro s hs
    have hz : ∀ u ∈ uIcc 0 s, G u = 0 := by
      intro u hu
      rw [uIcc_of_ge hs] at hu
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu.2 hδ.le)
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => hz u hu)]
    simp
  have hone : ∀ s : ℝ, δ ≤ s → (∫ u in δ..s, G u) = s - δ := by
    intro s hs
    have hc : ∀ u ∈ uIcc δ s, G u = 1 := by
      intro u hu
      rw [uIcc_of_le hs] at hu
      exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hu.1)
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun u hu => hc u hu)]
    simp
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 ≤ ∫ u in (0 : ℝ)..s, G u := fun s hs =>
    intervalIntegral.integral_nonneg hs (fun u _ => hGnn u)
  have hle : ∀ s : ℝ, 0 ≤ s → (∫ u in (0 : ℝ)..s, G u) ≤ s := by
    intro s hs
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs (hGcont.intervalIntegrable 0 s)
      (continuous_const.intervalIntegrable 0 s) (fun x _ => hG1 x)
    simpa using h
  have hlow : ∀ s : ℝ, 0 ≤ s → s - δ ≤ ∫ u in (0 : ℝ)..s, G u := by
    intro s hs
    rcases le_total s δ with h | h
    · linarith [hpos s hs]
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) (hGcont.intervalIntegrable (μ := MeasureTheory.volume) 0 δ)
        (hGcont.intervalIntegrable (μ := MeasureTheory.volume) δ s)
      have h0 := hpos δ hδ.le
      linarith [hone s h]
  refine ⟨fun s => ∫ u in (0 : ℝ)..s, G u, contDiff_integral_of_contDiff hGc 0, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact hzeroneg s hs
  · intro s
    rw [hderiv s]
    exact ⟨hGnn s, hG1 s⟩
  · intro s
    have hd2 : iteratedDeriv 2 (fun s => ∫ u in (0 : ℝ)..s, G u) s = deriv G s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have : deriv (fun s => ∫ u in (0 : ℝ)..s, G u) = G := funext hderiv
      rw [this]
    rw [hd2]
    exact hGmono.deriv_nonneg
  · intro s
    rcases le_total 0 s with hs | hs
    · rw [max_eq_right hs]
      exact abs_le.2 ⟨by linarith [hlow s hs], by linarith [hle s hs, hδ]⟩
    · rw [max_eq_left hs]
      show |(∫ u in (0 : ℝ)..s, G u) - 0| ≤ δ
      rw [hzeroneg s hs]
      simpa using hδ.le

/-- **Smooth convex approximation of `s_+`** (R3.12, `phi_approx`), with error `1/(n+1)`. -/
theorem phi_approx (n : ℕ) : ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ s, s ≤ 0 → Φ s = 0) ∧
    (∀ s, 0 ≤ deriv Φ s ∧ deriv Φ s ≤ 1) ∧ (∀ s, 0 ≤ iteratedDeriv 2 Φ s) ∧
    ∀ s, |Φ s - max 0 s| ≤ 1 / ((n : ℝ) + 1) :=
  phi_approx_of_pos (by positivity)

/-- **Smooth concave approximation of `min(·,Λ)`** (R3.12, `trunc_approx`), with error `1/(n+1)`:
`Θ(r) = r - Φ(r - Λ)`, where `Φ` is `phi_approx`. -/
theorem trunc_approx (Λ : ℝ) (n : ℕ) : ∃ Θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Θ ∧ (∀ r, iteratedDeriv 2 Θ r ≤ 0) ∧
    ∀ r, |Θ r - min r Λ| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨Φ, hΦc, -, -, hΦ2, hΦb⟩ := phi_approx n
  have hΦ1 : ContDiff ℝ (⊤ : ℕ∞) (deriv Φ) := (contDiff_infty_iff_deriv.1 hΦc).2
  have hΦdd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv Φ)) := (contDiff_infty_iff_deriv.1 hΦ1).2
  refine ⟨fun r => r - Φ (r - Λ), ?_, ?_, ?_⟩
  · exact contDiff_id.sub (hΦc.comp (contDiff_id.sub contDiff_const))
  · intro r
    have hd1 : deriv (fun r => r - Φ (r - Λ)) = fun r => 1 - deriv Φ (r - Λ) := by
      funext x
      have h1 : HasDerivAt (fun x => Φ (x - Λ)) (deriv Φ (x - Λ)) x :=
        (hΦc.differentiable (by simp) (x - Λ)).hasDerivAt.comp_sub_const x Λ
      exact ((hasDerivAt_id' x).sub h1).deriv
    have hd2 : deriv (deriv (fun r => r - Φ (r - Λ))) r = - deriv (deriv Φ) (r - Λ) := by
      rw [hd1]
      have h1 : HasDerivAt (fun x => deriv Φ (x - Λ)) (deriv (deriv Φ) (r - Λ)) r :=
        (hΦ1.differentiable (by simp) (r - Λ)).hasDerivAt.comp_sub_const r Λ
      exact (h1.const_sub (1 : ℝ)).deriv.trans (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]
    have := hΦ2 (r - Λ)
    have hdd : iteratedDeriv 2 Φ (r - Λ) = deriv (deriv Φ) (r - Λ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    linarith [this, hdd]
  · intro r
    have hmin : min r Λ = r - max 0 (r - Λ) := by
      rw [min_def, max_def]
      split_ifs <;> linarith
    have : r - Φ (r - Λ) - min r Λ = max 0 (r - Λ) - Φ (r - Λ) := by
      rw [hmin]; ring
    rw [this, abs_sub_comm]
    exact hΦb (r - Λ)

end VPFPChaos.Remark3
