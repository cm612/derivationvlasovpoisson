module
public import RepulsiveChaos.Restart.Shell.Taylor.Cost
public import RepulsiveChaos.Restart.Shell.Symm

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- The annulus and visit weights are symmetric regardless of direction. -/
theorem shellAnnulus_symm (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball : ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) (w : ℝ) :
    shellAnnulus δ N late sh ball φ t z z' w=shellAnnulus δ N late sh ball φ t z' z w := by
  unfold shellAnnulus
  split_ifs
  · congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun u _=>?_
    have h1 : ‖relRefPos φ t u z z'‖=‖relRefPos φ t u z' z‖ := by unfold relRefPos;exact norm_sub_rev _ _
    have h2 : ‖relRefVel φ t u z z'‖=‖relRefVel φ t u z' z‖ := by unfold relRefVel;exact norm_sub_rev _ _
    -- avoid rewriting dependent decidability instances under simp:
    by_cases h : |‖relRefPos φ t u z z'‖-sh.r|≤ball*sh.r*w ∧ ‖relRefPos φ t u z z'‖≤ball*sh.r
    · have h' : |‖relRefPos φ t u z' z‖-sh.r|≤ball*sh.r*w ∧ ‖relRefPos φ t u z' z‖≤ball*sh.r := by simpa only [← h1] using h
      rw [if_pos h,if_pos h',h2]
    · have h' : ¬ (|‖relRefPos φ t u z' z‖-sh.r|≤ball*sh.r*w ∧ ‖relRefPos φ t u z' z‖≤ball*sh.r) := by simpa only [← h1] using h
      rw [if_neg h,if_neg h']
  · rfl

theorem shellTaylorCost_symm (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball : ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) (w : ℝ) :
    shellTaylorCost δ N late sh ball φ t z z' w=shellTaylorCost δ N late sh ball φ t z' z w := by
  unfold shellTaylorCost
  rw [shellVisit_symm δ N late sh.r ball φ t z z',shellAnnulus_symm δ N late sh ball φ t z z']

/-- Monotonicity of the annulus cost and its nonnegative lower bound,
using the checked clamped integrand. -/
theorem shell_annulus_mono {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell)
    (ball t : ℝ) (z z' : Phase) (hball : 0≤ball) (hr : 0<sh.r) (hell : 0≤shellEll δ N late sh.r)
    (hell1 : shellEll δ N late sh.r≤1)
    (ha : (0:ℝ)∈paddedWindow T pad) (hb : T+pad/2∈paddedWindow T pad) (hab : 0≤T+pad/2)
    (ht : t∈paddedWindow T pad)
    (hLag : ∀ u∈Icc (lagStart δ N late) (lagEnd δ N late), 0≤t+u ∧ t+u≤T+pad/2) :
    (∀ w,0≤shellAnnulus δ N late sh ball φ t z z' w) ∧
    Monotone (shellAnnulus δ N late sh ball φ t z z') := by
  let ℓ := shellEll δ N late sh.r
  let g := fun w u => annG φ 0 (T+pad/2) t ball sh.r ℓ w z u z'
  have hi (w : ℝ) : IntegrableOn (g w) (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    Integrable.of_bound ((annG_measurable hφ ha hb hab ht ball sh.r ℓ w z).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 2
      (ae_of_all _ fun u=>by
        have h := annG_bounds φ 0 (T+pad/2) t ball sh.r ℓ w z z' u hr hell hell1
        rw [Real.norm_of_nonneg h.1];exact h.2)
  have hg0 (w u : ℝ) : 0≤g w u := (annG_bounds φ 0 (T+pad/2) t ball sh.r ℓ w z z' u hr hell hell1).1
  have hgmono (u : ℝ) : Monotone (fun w=>g w u) := by
    intro w v hw
    change g w u≤g v u
    unfold g annG
    split_ifs with h h' h'
    · exact le_rfl
    · exact False.elim (h' ⟨h.1.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hball hr.le)),h.2⟩)
    · exact add_nonneg hell (le_min zero_le_one (by positivity))
    · exact le_rfl
  by_cases hcross : sh.crossesCore=true
  · have he (w : ℝ) : shellAnnulus δ N late sh ball φ t z z' w=
      sh.r⁻¹*(∫ u in Icc (lagStart δ N late) (lagEnd δ N late),g w u) := by
      unfold shellAnnulus
      simp only [hcross,↓reduceIte]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun u hu=>?_
      exact (annG_on_lag φ ball sh.r ℓ w z z' (hLag u hu).1 (hLag u hu).2).symm
    constructor
    · intro w;rw [he];exact mul_nonneg (inv_nonneg.mpr hr.le) (integral_nonneg fun u=>hg0 w u)
    · intro x y hxy;rw [he,he];exact mul_le_mul_of_nonneg_left (integral_mono (hi x) (hi y) (fun u=>hgmono u hxy)) (inv_nonneg.mpr hr.le)
  · have hcross' : sh.crossesCore=false := by simpa using hcross
    simp [shellAnnulus,hcross',Monotone]

theorem shell_cost_mono_lower (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball : ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase)
    (hU : 0≤shellU δ N sh.r) (hI : 0≤shellVisit δ N late sh.r ball φ t z z')
    (hA : ∀ w,0≤shellAnnulus δ N late sh ball φ t z z' w)
    (hAm : Monotone (shellAnnulus δ N late sh ball φ t z z')) :
    MonotoneOn (shellTaylorCost δ N late sh ball φ t z z') (Ici 0) ∧
    ∀ w,0≤w→shellU δ N sh.r*shellVisit δ N late sh.r ball φ t z z'*w*min w 1≤shellTaylorCost δ N late sh ball φ t z z' w := by
  let U := shellU δ N sh.r
  let I := shellVisit δ N late sh.r ball φ t z z'
  let A := shellAnnulus δ N late sh ball φ t z z'
  constructor
  · intro x hx y hy hxy
    change U*x*(min x 1*I+A (min x 1))≤U*y*(min y 1*I+A (min y 1))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxy hU)
      (add_le_add (mul_le_mul_of_nonneg_right (min_le_min_right _ hxy) hI) (hAm (min_le_min_right _ hxy)))
      (add_nonneg (mul_nonneg (le_min hx zero_le_one) hI) (hA _)) (mul_nonneg hU hy)
  · intro w hw
    change U*I*w*min w 1≤U*w*(min w 1*I+A (min w 1))
    have h := mul_nonneg (mul_nonneg hU hw) (hA (min w 1))
    nlinarith only [h]

end RepulsiveChaos.RestartRest
