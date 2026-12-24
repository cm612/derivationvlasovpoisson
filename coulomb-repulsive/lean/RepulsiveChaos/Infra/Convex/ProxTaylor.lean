module

public import RepulsiveChaos.Infra.Convex.ProxExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Integrate the uniform slope expansion along a segment. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval

private theorem segment_deriv {d : ℕ} {φ : Space d → ℝ} (x v ζ : Space d) (t : ℝ)
    (hζ : ζ ∈ supportSlopes φ (x+t • v))
    (ht : DifferentiableAt ℝ (fun s : ℝ => φ (x+s • v)) t) :
    deriv (fun s : ℝ => φ (x+s • v)) t = inner ℝ ζ v := by
  let F (s : ℝ) := φ (x+s • v) - s * inner ℝ ζ v
  have hm : IsMinOn F univ t := by
    intro s _
    have h := hζ (x+s • v)
    rw [show x+s • v-(x+t • v) = (s-t) • v by rw [sub_smul]; abel,
      real_inner_smul_right] at h
    dsimp [F]
    linarith
  have hlin : HasDerivAt (fun s : ℝ => s * inner ℝ ζ v) (inner ℝ ζ v) t := by
    simpa using (hasDerivAt_id t).mul_const (inner ℝ ζ v)
  exact sub_eq_zero.mp ((hm.isLocalMin univ_mem).hasDerivAt_eq_zero (ht.hasDerivAt.sub hlin))

private theorem quadratic_of_slopes {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (x ξ : Space d) (L : Space d →L[ℝ] Space d) {ε r : ℝ} (hε : 0 < ε)
    (hexp : ∀ y, ‖y-x‖ ≤ r → ∀ ζ ∈ supportSlopes φ y,
      ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖)
    (y : Space d) (hy : ‖y-x‖ ≤ r) :
    |φ y-φ x-inner ℝ ξ (y-x)-(1/2:ℝ)*inner ℝ (L (y-x)) (y-x)| ≤ ε * ‖y-x‖^2 := by
  let v := y-x
  let f (t : ℝ) := φ (x+t • v)
  let A := inner ℝ ξ v
  let B := inner ℝ (L v) v
  let p (t : ℝ) := t*A + (1/2:ℝ)*t^2*B
  let F (t : ℝ) := f t - p t
  have hline : LipschitzWith ⟨‖v‖,norm_nonneg _⟩ (fun t : ℝ => x+t • v) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro t s
    rw [dist_eq_norm, dist_eq_norm, show x+t • v-(x+s • v) = (t-s) • v by rw [sub_smul]; abel,
      norm_smul, mul_comm]
    rfl
  have hf := hφ.2.comp hline
  have hfa : AbsolutelyContinuousOnInterval f 0 1 := hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have hp (t : ℝ) : HasDerivAt p (A + t*B) t := by
    unfold p
    convert ((hasDerivAt_id t).mul_const A).add
      (((hasDerivAt_id t).pow 2).const_mul (1/2:ℝ) |>.mul_const B) using 1 <;>
      simp
    funext s
    rfl
  have hpc : Continuous (fun t : ℝ => A + t*B) := by fun_prop
  have hpa : AbsolutelyContinuousOnInterval p 0 1 := by
    have hc : ContDiff ℝ 1 p := contDiff_one_iff_deriv.mpr ⟨fun t => (hp t).differentiableAt,
      by convert hpc using 1; funext t; exact (hp t).deriv⟩
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  have hFa : AbsolutelyContinuousOnInterval F 0 1 := hfa.sub hpa
  have herr : ∀ᵐ t : ℝ, t ∈ uIoc (0:ℝ) 1 → ‖deriv F t‖ ≤ ε * ‖v‖^2 := by
    filter_upwards [hfa.ae_differentiableAt] with t ht hmem
    have hts : t ∈ Ioc (0:ℝ) 1 := by simpa [uIoc_of_le zero_le_one] using hmem
    have hdt := ht (uIoc_subset_uIcc hmem)
    obtain ⟨ζ,hζ⟩ := (supportSlopes_compact hφ (x+t • v)).1
    have hdist : ‖x+t • v-x‖ ≤ r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hts.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg v) hts.2).trans hy
    have hb := hexp (x+t • v) hdist ζ hζ
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hts.1.le] at hb
    have hF := (hdt.hasDerivAt.sub (hp t)).deriv
    change deriv F t = deriv f t - (A+t*B) at hF
    rw [hF, segment_deriv x v ζ t hζ hdt]
    have he : inner ℝ ζ v-(A+t*B) = inner ℝ (ζ-ξ-t • L v) v := by
      simp only [A, B, inner_sub_left, real_inner_smul_left]
      ring
    rw [he, Real.norm_eq_abs]
    calc
      |inner ℝ (ζ-ξ-t • L v) v| ≤ ‖ζ-ξ-t • L v‖ * ‖v‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (ε*(t*‖v‖))*‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ ≤ ε*‖v‖^2 := by
        rw [show (ε*(t*‖v‖))*‖v‖ = t*(ε*‖v‖^2) by ring]
        exact mul_le_of_le_one_left (by positivity) hts.2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae herr
  rw [hFa.integral_deriv_eq_sub, Real.norm_eq_abs] at h
  have he : F 1 - F 0 = φ y-φ x-A-(1/2:ℝ)*B := by
    simp [F, f, p, v, show x+(y-x) = y by abel]
    ring
  rw [he] at h
  simpa [A, B, v] using h

/-- The almost-everywhere expansion, including the quadratic expansion of the potential. -/
theorem subgradient_ae_expansion {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
        supportSlopes φ x = {ξ} ∧ SelfAdjointNonneg L ∧
        (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
          ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
        ∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
          |φ y-φ x-inner ℝ ξ (y-x)-(1/2:ℝ)*inner ℝ (L (y-x)) (y-x)| ≤
            ε * ‖y-x‖^2 := by
  filter_upwards [subgradient_ae_first_order φ hφ] with x hx
  obtain ⟨ξ,L,hξ,hL,he⟩ := hx
  refine ⟨ξ,L,hξ,hL,he,?_⟩
  intro ε hε
  obtain ⟨r,hr,hexp⟩ := he ε hε
  exact ⟨r,hr,quadratic_of_slopes hφ x ξ L hε hexp⟩
end RepulsiveChaos.ConvexProof
