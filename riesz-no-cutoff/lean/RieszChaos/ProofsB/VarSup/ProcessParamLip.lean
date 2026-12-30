module

public import RieszChaos.ProofsB.VarSup.ProcessParamDeriv
public import RieszChaos.Main.ProcessData

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- The phase derivative of a terminal-time integral is Lipschitz in its
terminal parameter if the integrand's phase derivatives are Lipschitz on
the common part of the two time intervals. -/
theorem varSup_param_lip (H : ℝ → ℝ → Phase → ℝ) {T B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hc : ∀ t ∈ processTimeInterval T, ContinuousOn (Function.uncurry (H t))
      (processTimeInterval T ×ˢ (univ : Set Phase)))
    (hcd : ∀ t ∈ processTimeInterval T, ∀ r ∈ processTimeInterval T,
      ContDiff ℝ 1 (H t r))
    (hb : ∀ t ∈ processTimeInterval T, ∀ r ∈ processTimeInterval T, ∀ z,
      ‖fderiv ℝ (H t r) z‖ ≤ B)
    (hl : ∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T,
      ∀ s ∈ processTimeInterval T, s ≤ u → s ≤ v → ∀ z,
      ‖fderiv ℝ (H u s) z - fderiv ℝ (H v s) z‖ ≤ L * dist u v) :
    let J := fun (t s : ℝ) (z : Phase) => ∫ r in s..t, H t r z
    ∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T,
      ∀ s ∈ processTimeInterval T, s ≤ u → s ≤ v → ∀ z,
      ‖fderiv ℝ (J u s) z - fderiv ℝ (J v s) z‖ ≤ (L * T + B) * dist u v := by
  intro J
  have hsub {a b : ℝ} (ha : a ∈ processTimeInterval T) (hb' : b ∈ processTimeInterval T) :
      Icc a b ⊆ processTimeInterval T := fun _ hr => ⟨ha.1.trans hr.1, hr.2.trans hb'.2⟩
  have hc' {t a b : ℝ} (ht : t ∈ processTimeInterval T)
      (ha : a ∈ processTimeInterval T) (hb' : b ∈ processTimeInterval T) :
      ContinuousOn (Function.uncurry (H t)) (Icc a b ×ˢ (univ : Set Phase)) :=
    (hc t ht).mono fun _ hp => ⟨hsub ha hb' hp.1, hp.2⟩
  have hi {t a b : ℝ} (ht : t ∈ processTimeInterval T)
      (ha : a ∈ processTimeInterval T) (hb' : b ∈ processTimeInterval T)
      (hab : a ≤ b) (z : Phase) : IntervalIntegrable (fun r => H t r z) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact (hc' ht ha hb').comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, mem_univ _⟩)
  have hreg {t a b : ℝ} (ht : t ∈ processTimeInterval T)
      (ha : a ∈ processTimeInterval T) (hb' : b ∈ processTimeInterval T) (hab : a ≤ b) :
      ContDiff ℝ 1 (fun z => ∫ r in a..b, H t r z) ∧
        ∀ z, ‖fderiv ℝ (fun w => ∫ r in a..b, H t r w) z‖ ≤ B * (b - a) :=
    varSup_param_deriv (H t) hab (hc' ht ha hb')
      (fun r hr => hcd t ht r (hsub ha hb' hr)) hB
      (fun r hr => hb t ht r (hsub ha hb' hr))
  have hordered (u v s : ℝ) (hu : u ∈ processTimeInterval T) (hv : v ∈ processTimeInterval T)
      (hs : s ∈ processTimeInterval T) (hsu : s ≤ u) (huv : u ≤ v) (z : Phase) :
      ‖fderiv ℝ (J u s) z - fderiv ℝ (J v s) z‖ ≤ (L * T + B) * dist u v := by
    have hsv : s ≤ v := hsu.trans huv
    let G (r : ℝ) (x : Phase) := H u r x - H v r x
    let M (x : Phase) := ∫ r in s..u, G r x
    let E (x : Phase) := ∫ r in u..v, H v r x
    have hGcd (r : ℝ) (hr : r ∈ Icc s u) : ContDiff ℝ 1 (G r) :=
      (hcd u hu r (hsub hs hu hr)).sub (hcd v hv r (hsub hs hu hr))
    have hGb (r : ℝ) (hr : r ∈ Icc s u) (x : Phase) :
        ‖fderiv ℝ (G r) x‖ ≤ L * dist u v := by
      have hr' := hsub hs hu hr
      unfold G
      rw [fderiv_fun_sub ((hcd u hu r hr').differentiable one_ne_zero x)
        ((hcd v hv r hr').differentiable one_ne_zero x)]
      exact hl u hu v hv r hr' hr.2 (hr.2.trans huv) x
    obtain ⟨hMc, hMb⟩ := varSup_param_deriv G hsu
      ((hc' hu hs hu).sub (hc' hv hs hu)) hGcd (mul_nonneg hL dist_nonneg) hGb
    obtain ⟨hEc, hEb⟩ := hreg hv hu hv huv
    have hJ : J u s - J v s = M - E := by
      funext x
      change (∫ r in s..u, H u r x) - (∫ r in s..v, H v r x) =
        (∫ r in s..u, H u r x - H v r x) - (∫ r in u..v, H v r x)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi hv hs hu hsu x) (hi hv hu hv huv x),
        intervalIntegral.integral_sub (hi hu hs hu hsu x) (hi hv hs hu hsu x)]
      ring
    have hder : fderiv ℝ (J u s) z - fderiv ℝ (J v s) z =
        fderiv ℝ M z - fderiv ℝ E z := by
      rw [← fderiv_sub ((hreg hu hs hu hsu).1.differentiable one_ne_zero z)
        ((hreg hv hs hv hsv).1.differentiable one_ne_zero z), hJ,
        fderiv_sub (hMc.differentiable one_ne_zero z) (hEc.differentiable one_ne_zero z)]
    have hdist : dist u v = v - u := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    rw [hder]
    calc
      _ ≤ ‖fderiv ℝ M z‖ + ‖fderiv ℝ E z‖ := norm_sub_le _ _
      _ ≤ (L * dist u v) * (u - s) + B * (v - u) := add_le_add (hMb z) (hEb z)
      _ ≤ (L * dist u v) * T + B * (v - u) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (show u - s ≤ T by linarith [hu.2, hs.1]) (mul_nonneg hL dist_nonneg)) le_rfl
      _ = _ := by rw [hdist]; ring
  intro u hu v hv s hs hsu hsv z
  rcases le_total u v with huv | hvu
  · exact hordered u v s hu hv hs hsu huv z
  · rw [norm_sub_rev, dist_comm]
    exact hordered v u s hv hu hs hsv hvu z

end RieszChaos.ProofsB
