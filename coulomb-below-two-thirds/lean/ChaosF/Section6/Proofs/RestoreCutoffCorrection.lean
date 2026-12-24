module
public import ChaosF.Section6.Proofs.RestoreSlidingPointwise
public import CoulombCutoff.Infra.Potential.LocalIntegrability

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory
open CoulombCutoff (Pos)

/-- Changing the radial switch between two cores costs only its
total variation and a Lipschitz bound on the fixed annular field. -/
theorem restore_cutoff_correction_pointwise
    (f f₀ : ℝ → ℝ) (hf : Antitone f) (hf₀ : Antitone f₀)
    (hfR : ∀ r, f r ∈ Icc (0:ℝ) 1) (hf₀R : ∀ r, f₀ r ∈ Icc (0:ℝ) 1)
    (hs : ∀ r, r < 3/4 ∨ 1 < r → f r = f₀ r)
    (H : Pos → Pos) (K L d : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hd₁ : d < 1/4)
    (hH : ∀ x, ‖x‖ ∈ Icc (1/2:ℝ) (5/4) → ‖H x‖ ≤ K)
    (hHL : ∀ x y, ‖x‖ ∈ Icc (1/2:ℝ) (5/4) → ‖y‖ ∈ Icc (1/2:ℝ) (5/4) →
      ‖x-y‖ ≤ d → ‖H x-H y‖ ≤ L*d)
    (x y : Pos) (hxy : ‖x-y‖ ≤ d) :
    let E (z : Pos) := (f ‖z‖-f₀ ‖z‖) • H z
    let U (z : Pos) := (ball (0:Pos) 2).indicator
      (fun w => L*d+K*((f (‖w‖-d)-f (‖w‖+d))+(f₀ (‖w‖-d)-f₀ (‖w‖+d)))) z
    ‖E x-E y‖ ≤ U x+U y := by
  classical
  dsimp only
  let E (z : Pos) := (f ‖z‖-f₀ ‖z‖) • H z
  let A (z : Pos) := f ‖z‖-f₀ ‖z‖
  let S (z : Pos) := (f (‖z‖-d)-f (‖z‖+d))+(f₀ (‖z‖-d)-f₀ (‖z‖+d))
  let U (z : Pos) := (ball (0:Pos) 2).indicator (fun w => L*d+K*S w) z
  change ‖E x-E y‖ ≤ U x+U y
  have hS (z : Pos) : 0 ≤ S z := by
    unfold S
    have hq : ‖z‖-d ≤ ‖z‖+d := by linarith
    exact add_nonneg (sub_nonneg.mpr (hf hq)) (sub_nonneg.mpr (hf₀ hq))
  have hU (z : Pos) : 0 ≤ U z := by unfold U; rw [indicator_apply]; split_ifs; exact add_nonneg (mul_nonneg hL hd) (mul_nonneg hK (hS z)); exact le_rfl
  by_cases hz : A x = 0 ∧ A y = 0
  · change ‖A x • H x-A y • H y‖ ≤ _
    simpa only [hz.1,hz.2,zero_smul,sub_self,norm_zero] using add_nonneg (hU x) (hU y)
  have hnorm : |‖x‖-‖y‖| ≤ d := (abs_norm_sub_norm_le x y).trans hxy
  have hxyz : ‖x‖ ∈ Icc (1/2:ℝ) (5/4) ∧ ‖y‖ ∈ Icc (1/2:ℝ) (5/4) := by
    have ha (z : Pos) (h : A z ≠ 0) : (3/4:ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
      constructor
      · by_contra! ht
        exact h (sub_eq_zero.mpr (hs _ (Or.inl ht)))
      · by_contra! ht
        exact h (sub_eq_zero.mpr (hs _ (Or.inr ht)))
    by_cases hx : A x = 0
    · have hh := ha y (fun hy => hz ⟨hx,hy⟩)
      exact ⟨⟨by linarith [hh.1,(abs_le.mp hnorm).1],by linarith [hh.2,(abs_le.mp hnorm).2]⟩,
        ⟨by linarith [hh.1],by linarith [hh.2]⟩⟩
    · have hh := ha x hx
      exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,
        ⟨by linarith [hh.1,(abs_le.mp hnorm).2],by linarith [hh.2,(abs_le.mp hnorm).1]⟩⟩
  have hxU : x ∈ ball (0:Pos) 2 := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith [hxyz.1.2]
  have hA : |A x| ≤ 1 := abs_le.mpr ⟨by linarith [(hfR ‖x‖).1,(hf₀R ‖x‖).2],
    by linarith [(hfR ‖x‖).2,(hf₀R ‖x‖).1]⟩
  have hΔ : |A x-A y| ≤ S x := by
    unfold A S
    rw [sub_sub_sub_comm]
    have htri := abs_sub_le (f ‖x‖-f ‖y‖) 0 (f₀ ‖x‖-f₀ ‖y‖)
    rw [sub_zero,zero_sub,abs_neg] at htri
    exact htri.trans (add_le_add (restore_monotone_sliding f hf _ _ d hd hnorm)
      (restore_monotone_sliding f₀ hf₀ _ _ d hd hnorm))
  have he : E x-E y = A x • (H x-H y)+(A x-A y) • H y := by
    change A x • H x-A y • H y = _
    rw [smul_sub (A x) (H x) (H y),sub_smul (A x) (A y) (H y)]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,show U x = _ from indicator_of_mem hxU _]
  have h₁ := mul_le_mul hA (hHL x y hxyz.1 hxyz.2 hxy) (norm_nonneg _) zero_le_one
  have h₂ := mul_le_mul hΔ (hH y hxyz.2) (norm_nonneg _) (hS x)
  nlinarith [hU y]

end ChaosF.S6
