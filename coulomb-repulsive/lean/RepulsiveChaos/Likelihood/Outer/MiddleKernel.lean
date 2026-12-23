module

public import RepulsiveChaos.Likelihood.Outer.Regularity
public import Mathlib.Analysis.Calculus.FDeriv.Norm

/-! A05: smoothness and shell support of the actual middle force. -/

@[expose] public section
namespace RepulsiveChaos

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- A scalar transition has bounded derivative and that derivative is zero
off its transition interval. -/
theorem outer_cutoff_deriv (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ L : ℝ, 0 < L ∧ (∀ t, |deriv χ t| ≤ L) ∧
      (∀ t, t < 1 ∨ 2 < t → deriv χ t = 0) := by
  have hc : ContDiff ℝ 1 χ := hχ.smooth.of_le (by simp)
  have hd : Continuous (deriv χ) := hc.continuous_deriv_one
  have hzero (t : ℝ) (ht : t < 1 ∨ 2 < t) : deriv χ t = 0 := by
    rcases ht with hl | hr
    · have he : χ =ᶠ[𝓝 t] (fun _ : ℝ => (1:ℝ)) := by
        filter_upwards [gt_mem_nhds hl] with u hu
        exact hχ.inner u hu.le
      rw [he.deriv_eq,deriv_const]
    · have he : χ =ᶠ[𝓝 t] (fun _ : ℝ => (0:ℝ)) := by
        filter_upwards [lt_mem_nhds hr] with u hu
        exact hχ.outer u hu.le
      rw [he.deriv_eq,deriv_const]
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_,hzero⟩
  intro t
  by_cases ht : t ∈ Icc (1:ℝ) 2
  · exact (by simpa [Real.norm_eq_abs] using hM t ht : |deriv χ t| ≤ M).trans (le_max_right _ _)
  · rw [hzero t (by by_cases h : t < 1; exact Or.inl h; exact Or.inr (lt_of_not_ge (fun h₂ => ht ⟨le_of_not_gt h,h₂⟩))),abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- Differentiability of a radial transition away from the origin and its
sharp derivative bound: the factor 1/r is harmless on its transition shell. -/
theorem outer_radial_deriv {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    {L r : ℝ} (hL : 0 ≤ L) (hb : ∀ t, |deriv χ t| ≤ L)
    (hz : ∀ t, t < 1 ∨ 2 < t → deriv χ t = 0) (hr : 0 < r)
    (x : Pos) (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : Pos => χ (‖y‖/r)) x ∧
      ‖fderiv ℝ (fun y : Pos => χ (‖y‖/r)) x‖ ≤ (2*L)/‖x‖ := by
  have hc : ContDiff ℝ 1 χ := hχ.smooth.of_le (by simp)
  have hd := (hc.differentiable one_ne_zero (‖x‖/r)).hasDerivAt
  have hn := (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖) x)
  have hdn := hn.differentiableAt one_ne_zero
  have hin : HasFDerivAt (fun y : Pos => ‖y‖/r)
      (r⁻¹ • fderiv ℝ (fun y : Pos => ‖y‖) x) x := by
    convert hdn.hasFDerivAt.const_smul r⁻¹ using 1
    funext y; simp [div_eq_mul_inv,mul_comm]
  have h : HasFDerivAt (fun y => χ (‖y‖/r)) (deriv χ (‖x‖/r) • (r⁻¹ • fderiv ℝ (fun y : Pos => ‖y‖) x)) x := hd.comp_hasFDerivAt x hin
  refine ⟨h.differentiableAt,?_⟩
  rw [h.fderiv,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have hnorm := norm_fderiv_norm hdn
  rw [hnorm,mul_one]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_cases hxr : ‖x‖/r ≤ 2
  · have hx2 : ‖x‖ ≤ 2*r := (div_le_iff₀ hr).mp hxr
    have hh : r⁻¹ ≤ 2/‖x‖ := by
      rw [← one_div]
      exact (div_le_div_iff₀ hr hxpos).mpr (by linarith)
    calc _ ≤ L*r⁻¹ := mul_le_mul_of_nonneg_right (hb _) (inv_nonneg.mpr hr.le)
      _ ≤ L*(2/‖x‖) := mul_le_mul_of_nonneg_left hh hL
      _ = _ := by ring
  · rw [hz _ (Or.inr (lt_of_not_ge hxr)),abs_zero,zero_mul]
    positivity

/-- The actual middle kernel is the smooth Coulomb kernel multiplied by the
difference of the two transitions, since its support excludes the core.
Both it and its derivative vanish outside the closed middle annulus. -/
theorem outer_middle_smooth {δ σ : ℝ} {N : ℕ} {χ : ℝ → ℝ}
    (hχ : RadialCutoff χ) (hN : 1 ≤ N)
    (hRτ : radiusR δ N ≤ avgTau δ N) (hεR : coreRadius δ N < radiusR δ N) :
    let R := radiusR δ N
    let τ := avgTau δ N
    let K := middleForce χ δ σ N
    ContDiff ℝ 1 K ∧ (∀ x, K (-x) = -K x) ∧
      (∀ x, ‖K x‖ ≤ ‖coulombKernel 1 x‖) ∧
      ∀ x, ‖x‖ < R ∨ 2*τ < ‖x‖ → K x = 0 ∧ fderiv ℝ K x = 0 := by
  dsimp only
  let R := radiusR δ N
  let τ := avgTau δ N
  let ε := coreRadius δ N
  let K := middleForce χ δ σ N
  have hR : 0 < R := (coreRadius_pos hN δ).trans hεR
  have hτ : 0 < τ := hR.trans_le hRτ
  have hplateau (x : Pos) (hx : ‖x‖ ≤ R) :
      χ (‖x‖/τ) = 1 ∧ χ (‖x‖/R) = 1 :=
    ⟨hχ.inner _ ((div_le_iff₀ hτ).mpr (by simpa using hx.trans hRτ)),
      hχ.inner _ ((div_le_iff₀ hR).mpr (by simpa using hx))⟩
  have hfar (x : Pos) (hx : 2*τ ≤ ‖x‖) :
      χ (‖x‖/τ) = 0 ∧ χ (‖x‖/R) = 0 :=
    ⟨hχ.outer _ ((le_div_iff₀ hτ).mpr hx),
      hχ.outer _ ((le_div_iff₀ hR).mpr ((mul_le_mul_of_nonneg_left hRτ (by norm_num)).trans hx))⟩
  have he (x : Pos) : K x = (χ (‖x‖/τ)-χ (‖x‖/R)) • coulombKernel 1 x := by
    change radialForce χ (coreForce ε σ) τ x - radialForce χ (coreForce ε σ) R x = _
    unfold radialForce
    rw [← sub_smul]
    by_cases hx : ‖x‖ ≤ R
    · rw [(hplateau x hx).1,(hplateau x hx).2,sub_self,zero_smul,zero_smul]
    · rw [core_of_ge (coreRadius_pos hN δ) (hεR.le.trans (le_of_not_ge hx))]
  have hzero (x : Pos) (hx : ‖x‖ ≤ R ∨ 2*τ ≤ ‖x‖) : K x = 0 := by
    rw [he]
    rcases hx with h | h
    · rw [(hplateau x h).1,(hplateau x h).2,sub_self,zero_smul]
    · rw [(hfar x h).1,(hfar x h).2,sub_self,zero_smul]
  change ContDiff ℝ 1 K ∧ (∀ x, K (-x) = -K x) ∧
      (∀ x, ‖K x‖ ≤ ‖coulombKernel 1 x‖) ∧
      ∀ x, ‖x‖ < R ∨ 2*τ < ‖x‖ → K x = 0 ∧ fderiv ℝ K x = 0
  refine ⟨?_,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have hEq : K =ᶠ[𝓝 0] (fun _ : Pos => 0) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (show (0:Pos) ∈ {y | ‖y‖ < R} by simpa using hR)] with y hy
        exact hzero y (Or.inl (le_of_lt hy))
      exact contDiffAt_const.congr_of_eventuallyEq hEq
    · have hc : ContDiff ℝ 1 χ := hχ.smooth.of_le (by simp)
      have hn : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖) x := contDiffAt_norm ℝ hx
      have ht : ContDiffAt ℝ 1 (fun y : Pos => χ (‖y‖/τ)) x := hc.contDiffAt.comp x (hn.div_const τ)
      have hR' : ContDiffAt ℝ 1 (fun y : Pos => χ (‖y‖/R)) x := hc.contDiffAt.comp x (hn.div_const R)
      exact ((ht.sub hR').smul (contDiffAt_coulombKernel 1 hx)).congr_of_eventuallyEq
        (Eventually.of_forall he)
  · intro x; rw [he,he,norm_neg,coul_neg,smul_neg]
  · intro x
    rw [he,norm_smul,Real.norm_eq_abs]
    have h : |χ (‖x‖/τ)-χ (‖x‖/R)| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [(hχ.range (‖x‖/τ)).1,(hχ.range (‖x‖/τ)).2,
        (hχ.range (‖x‖/R)).1,(hχ.range (‖x‖/R)).2]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  · intro x hx
    have hEq : K =ᶠ[𝓝 x] (fun _ : Pos => 0) := by
      rcases hx with h | h
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (show x ∈ {y : Pos | ‖y‖ < R} from h)] with y hy
        exact hzero y (Or.inl (le_of_lt hy))
      · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show x ∈ {y : Pos | 2*τ < ‖y‖} from h)] with y hy
        exact hzero y (Or.inr (le_of_lt hy))
    refine ⟨hzero x (hx.imp le_of_lt le_of_lt),?_⟩
    rw [hEq.fderiv_eq]
    exact (hasFDerivAt_const (x:=x) (0:Pos)).fderiv


/-- Quantitative derivative estimate for the uncut kernel on its smooth side. -/
theorem outer_coulomb_deriv_bound (x : Pos) (hx : x ≠ 0) :
    ‖fderiv ℝ (coulombKernel 1) x‖ ≤ 4/(‖x‖^3) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e := ‖x‖/2
  have he : 0 < e := by positivity
  have hxe : e < ‖x‖ := by dsimp [e]; linarith
  have hEq : coreForce e (1/2) =ᶠ[𝓝 x] coulombKernel 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show x ∈ {y : Pos | e < ‖y‖} from hxe)] with y hy
    exact core_of_ge he (le_of_lt hy)
  rw [← hEq.fderiv_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [(core_outer_derivative (σ:=(1/2:ℝ)) he x hxe).2 v,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hh : ‖(3*inner ℝ x v/‖x‖^2) • x‖ ≤ 3*‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg ‖x‖),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    have hb := abs_real_inner_le_norm x v
    calc _ ≤ 3*(‖x‖*‖v‖)/‖x‖^2*‖x‖ := by gcongr
      _ = _ := by field_simp
  calc _ ≤ ‖x‖^(-3:ℝ)*(‖v‖ + ‖(3*inner ℝ x v/‖x‖^2) • x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ ‖x‖^(-3:ℝ)*(‖v‖+3*‖v‖) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hh)
      (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by
      rw [Real.rpow_neg (norm_nonneg _),show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
      ring

/-- Uniform R-independent pointwise derivative coefficient, localized to
the actual transition annulus. -/
theorem outer_middle_deriv (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (δ σ : ℝ) (N : ℕ), 1 ≤ N →
      radiusR δ N ≤ avgTau δ N → coreRadius δ N < radiusR δ N →
      ∀ x : Pos, x ≠ 0 →
      ‖fderiv ℝ (middleForce χ δ σ N) x‖ ≤ B / ‖x‖^3 := by
  obtain ⟨L,hL,hb,hzero⟩ := outer_cutoff_deriv χ hχ
  refine ⟨4+4*L,by positivity,?_⟩
  intro δ σ N hN hRτ hεR x hx
  let R := radiusR δ N
  let τ := avgTau δ N
  let ε := coreRadius δ N
  let K := middleForce χ δ σ N
  let m : Pos → ℝ := fun y => χ (‖y‖/τ)-χ (‖y‖/R)
  have hR : 0 < R := (coreRadius_pos hN δ).trans hεR
  have hτ : 0 < τ := hR.trans_le hRτ
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he (y : Pos) : K y = m y • coulombKernel 1 y := by
    change radialForce χ (coreForce ε σ) τ y - radialForce χ (coreForce ε σ) R y =
      (χ (‖y‖/τ)-χ (‖y‖/R)) • coulombKernel 1 y
    unfold radialForce
    rw [← sub_smul]
    by_cases hy : ‖y‖ ≤ R
    · have h₁ := hχ.inner (‖y‖/R) ((div_le_iff₀ hR).mpr (by simpa using hy))
      have h₂ := hχ.inner (‖y‖/τ) ((div_le_iff₀ hτ).mpr (by simpa using hy.trans hRτ))
      rw [h₁,h₂,sub_self,zero_smul,zero_smul]
    · rw [core_of_ge (coreRadius_pos hN δ) (hεR.le.trans (le_of_not_ge hy))]
  have hdmR := outer_radial_deriv hχ hL.le hb hzero hR x hx
  have hdmτ := outer_radial_deriv hχ hL.le hb hzero hτ x hx
  have hdm : DifferentiableAt ℝ m x := hdmτ.1.sub hdmR.1
  have hmb : ‖fderiv ℝ m x‖ ≤ 4*L/‖x‖ := by
    change ‖fderiv ℝ ((fun y : Pos => χ (‖y‖/τ)) - (fun y : Pos => χ (‖y‖/R))) x‖ ≤ _
    rw [fderiv_sub hdmτ.1 hdmR.1]
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add hdmτ.2 hdmR.2).trans_eq (by ring)
  have hm : |m x| ≤ 1 := by
    unfold m
    rw [abs_sub_le_iff]
    constructor <;> linarith [(hχ.range (‖x‖/τ)).1,(hχ.range (‖x‖/τ)).2,
      (hχ.range (‖x‖/R)).1,(hχ.range (‖x‖/R)).2]
  have hDc : DifferentiableAt ℝ (coulombKernel 1) x :=
    (contDiffAt_coulombKernel 1 hx).differentiableAt one_ne_zero
  have hKc : K = fun y => m y • coulombKernel 1 y := funext he
  change ‖fderiv ℝ K x‖ ≤ _
  rw [hKc,show fderiv ℝ (fun y => m y • coulombKernel 1 y) x =
    m x • fderiv ℝ (coulombKernel 1) x + (fderiv ℝ m x).smulRight (coulombKernel 1 x)
    from (hdm.hasFDerivAt.smul hDc.hasFDerivAt).fderiv]
  have hk : ‖coulombKernel 1 x‖ = (‖x‖^2)⁻¹ := by
    rw [norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  calc _ ≤ ‖m x • fderiv ℝ (coulombKernel 1) x‖ +
      ‖(fderiv ℝ m x).smulRight (coulombKernel 1 x)‖ := norm_add_le _ _
    _ = |m x| * ‖fderiv ℝ (coulombKernel 1) x‖ + ‖fderiv ℝ m x‖ * ‖coulombKernel 1 x‖ := by
      rw [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_smulRight_apply]
    _ ≤ 1*(4/‖x‖^3) + (4*L/‖x‖)*(‖x‖^2)⁻¹ := add_le_add
      (mul_le_mul hm (outer_coulomb_deriv_bound x hx) (norm_nonneg _) zero_le_one)
      (mul_le_mul hmb hk.le (norm_nonneg _) (by positivity))
    _ = _ := by field_simp


/-- Use radial integration against the uniformly bounded spatial marginal.
This permits an exponent just below the critical power 3. -/
theorem outer_radial_row {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (g : Pos → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    {S P s r : ℝ} (hS : ∀ y, g y ≤ S) (hP : 0 ≤ P) (hs : s < 3) (hr : 0 < r)
    (hpt : ∀ y, g y ≤ P * (Metric.ball 0 r).indicator (fun z : Pos => ‖z‖^(-s)) y) (x : Pos) :
    (∫ z, g (x-z.1) ∂markLaw f t) ≤
      (|C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))) * P * (4*Real.pi*r^(3-s)/(3-s)) := by
  let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
  let ρ := spatialDensity f t
  let w := (Metric.ball (0:Pos) r).indicator (fun z : Pos => ‖z‖^(-s))
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hρ0 (y : Pos) : 0 ≤ ρ y := integral_nonneg fun v => (hf.positive t ht (y,v)).le
  have hρ (y : Pos) : ρ y ≤ M := (le_abs_self _).trans (rho_bound' hf ht y)
  have hw : Integrable w := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_rpow_norm_ball hs hr)
  have hw0 (y : Pos) : 0 ≤ w y := by
    change 0 ≤ (Metric.ball (0:Pos) r).indicator (fun z : Pos => ‖z‖^(-s)) y
    by_cases hy : y ∈ Metric.ball (0:Pos) r
    · rw [indicator_of_mem hy]; exact Real.rpow_nonneg (norm_nonneg _) _
    · rw [indicator_of_notMem hy]
  have hg' : Measurable (fun y => g (x-y)) := hg.comp (measurable_const.sub measurable_id)
  rw [outer_mark_spatial hf ht (fun y => g (x-y)) hg' (M:=S)
    (fun y => by rw [Real.norm_of_nonneg (hg0 _)]; exact hS _)]
  have hi : Integrable (fun y => ρ y * g (x-y)) := by
    refine ((rho_integrable hf ht).norm.mul_const S).mono'
      ((rho_measurable hf ht).mul hg').aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by
      rw [norm_mul,Real.norm_of_nonneg (hg0 _)]
      exact mul_le_mul_of_nonneg_left (hS _) (norm_nonneg _)
  have hwi : Integrable (fun y => (M*P)*w (x-y)) :=
    ((volume.measurePreserving_sub_left x).integrable_comp_of_integrable hw).const_mul _
  calc _ ≤ ∫ y, (M*P)*w (x-y) := integral_mono hi hwi (fun y => by
      calc ρ y * g (x-y) ≤ ρ y * (P*w (x-y)) := mul_le_mul_of_nonneg_left (hpt _) (hρ0 _)
        _ ≤ M*(P*w (x-y)) := mul_le_mul_of_nonneg_right (hρ _) (mul_nonneg hP (hw0 _))
        _ = _ := by ring)
    _ = _ := by
      rw [integral_const_mul,integral_sub_left_eq_self]
      unfold w
      rw [integral_indicator measurableSet_ball,integral_rpow_norm_ball hs hr]

/-- Middle force and spatial derivative row estimates, using a subcritical
radial power of deficit 1/log(2N) to realize exactly the logarithmic bound. -/
theorem outer_middle_rows (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
      (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
      (δ σ : ℝ) (N : ℕ), 0 < δ → δ ≤ 1/100 → 2 ≤ N →
      let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
      let K := middleForce χ δ σ N
      ∀ x, (∫ z, ‖K (x-z.1)‖ ∂markLaw f t) ≤ B*M*avgTau δ N ∧
        (∫ z, ‖fderiv ℝ K (x-z.1)‖ ∂markLaw f t) ≤ B*M*logScale N := by
  obtain ⟨B,hB,hDb⟩ := outer_middle_deriv χ hχ
  let D := max (12*Real.pi) (36*Real.pi*B*Real.exp 1)
  refine ⟨D,lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro T pad C c f hf t ht δ σ N hδ hδ' hN
  dsimp only
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hn1
  let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
  let R := radiusR δ N
  let τ := avgTau δ N
  let K := middleForce χ δ σ N
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hRτ : R ≤ τ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hεR : coreRadius δ N < R := Real.rpow_lt_rpow_of_exponent_lt
    (by exact_mod_cast (show 1 < N by omega)) (by linarith)
  have hsm := outer_middle_smooth (σ:=σ) hχ (show 1 ≤ N by omega) hRτ hεR
  change ContDiff ℝ 1 K ∧ (∀ x, K (-x) = -K x) ∧
    (∀ x, ‖K x‖ ≤ ‖coulombKernel 1 x‖) ∧
    (∀ x, ‖x‖ < R ∨ 2*τ < ‖x‖ → K x = 0 ∧ fderiv ℝ K x = 0) at hsm
  have hKm : Measurable K := hsm.1.continuous.measurable
  have hDm : Measurable (fun y => fderiv ℝ K y) :=
    (hsm.1.continuous_fderiv one_ne_zero).measurable
  have hKsup (y : Pos) : ‖K y‖ ≤ R⁻¹^2 := by
    by_cases hy : ‖y‖ < R
    · rw [(hsm.2.2.2 y (Or.inl hy)).1,norm_zero]; positivity
    · have h := hsm.2.2.1 y
      rw [norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two,← inv_pow] at h
      exact h.trans (pow_le_pow_left₀ (by positivity) (inv_anti₀ hR (le_of_not_gt hy)) 2)
  have hDsup (y : Pos) : ‖fderiv ℝ K y‖ ≤ B/R^3 := by
    by_cases hy : ‖y‖ < R
    · rw [(hsm.2.2.2 y (Or.inl hy)).2,norm_zero]; positivity
    · have hyn : R ≤ ‖y‖ := le_of_not_gt hy
      exact (hDb δ σ N (by omega) hRτ hεR y (norm_pos_iff.mp (hR.trans_le hyn))).trans
        (div_le_div_of_nonneg_left hB.le (by positivity) (pow_le_pow_left₀ hR.le hyn 3))
  intro x
  refine ⟨?_,?_⟩
  · have hpt (y : Pos) : ‖K y‖ ≤ 1*(Metric.ball 0 (3*τ)).indicator (fun z : Pos => ‖z‖^(-(2:ℝ))) y := by
      by_cases hy : y ∈ Metric.ball (0:Pos) (3*τ)
      · rw [indicator_of_mem hy,one_mul]
        have h := hsm.2.2.1 y
        rwa [norm_coulombKernel_eq,abs_one,one_mul] at h
      · rw [indicator_of_notMem hy,mul_zero]
        have hh : 2*τ < ‖y‖ := by
          have hyn : 3*τ ≤ ‖y‖ := by simpa [Metric.mem_ball,dist_eq_norm,not_lt] using hy
          linarith
        rw [(hsm.2.2.2 y (Or.inr hh)).1,norm_zero]
    have h := outer_radial_row hf ht (fun y => ‖K y‖) hKm.norm (fun _ => norm_nonneg _)
      hKsup (P:=1) (s:=2) (r:=3*τ) (by norm_num) (by norm_num) (by positivity) hpt x
    calc _ ≤ M*1*(4*Real.pi*(3*τ)^(3-(2:ℝ))/(3-2)) := h
      _ = (12*Real.pi)*M*τ := by norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hτ.le
  · let ℓ := logScale N
    have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
      linarith
    have hℓ : 0 < ℓ := by
      unfold ℓ logScale
      exact Real.log_pos (by nlinarith)
    let α := ℓ⁻¹
    have hα : 0 < α := inv_pos.mpr hℓ
    have hα2 : α ≤ 2 := by
      have hℓ2 : 1/2 ≤ ℓ := hlog2.trans (Real.log_le_log (by norm_num) (by nlinarith))
      dsimp [α]
      rw [← one_div]
      exact (div_le_iff₀ hℓ).mpr (by linarith)
    have hRlo : (N:ℝ)^(-1:ℝ) ≤ R := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hp : R^(-α) ≤ Real.exp 1 := by
      have h₁ : R^(-α) ≤ ((N:ℝ)^(-1:ℝ))^(-α) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _) hRlo (neg_nonpos.mpr hα.le)
      calc _ ≤ ((N:ℝ)^(-1:ℝ))^(-α) := h₁
        _ = (N:ℝ)^α := by rw [← Real.rpow_mul hn.le]; congr 1; ring
        _ ≤ _ := by
          rw [Real.rpow_def_of_pos hn]
          apply Real.exp_le_exp.mpr
          dsimp [α]
          rw [← div_eq_mul_inv]
          apply (div_le_iff₀ hℓ).mpr
          rw [one_mul]
          exact Real.log_le_log hn (by nlinarith)
    have hpt (y : Pos) : ‖fderiv ℝ K y‖ ≤ (B*Real.exp 1)*(Metric.ball 0 3).indicator (fun z => ‖z‖^(-(3-α))) y := by
      by_cases hy : ‖y‖ < R ∨ 2*τ < ‖y‖
      · rw [(hsm.2.2.2 y hy).2,norm_zero]
        exact mul_nonneg (by positivity) (by by_cases h : y ∈ Metric.ball (0:Pos) 3 <;> simp [h,Real.rpow_nonneg, norm_nonneg])
      · push Not at hy
        have hny : 0 < ‖y‖ := hR.trans_le hy.1
        have hy3 : y ∈ Metric.ball (0:Pos) 3 := by
          rw [Metric.mem_ball,dist_eq_norm,sub_zero]
          linarith [hy.2,hτ1]
        rw [indicator_of_mem hy3]
        have he : (‖y‖^3)⁻¹ = ‖y‖^(-α)*‖y‖^(-(3-α)) := by
          rw [← Real.rpow_add hny,show -α+ -(3-α) = -3 by ring,
            Real.rpow_neg (norm_nonneg _),show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
        calc _ ≤ B/‖y‖^3 := hDb δ σ N (by omega) hRτ hεR y (norm_pos_iff.mp hny)
          _ = B*(‖y‖^(-α)*‖y‖^(-(3-α))) := by rw [div_eq_mul_inv,he]
          _ ≤ _ := by
            have hnyR := Real.rpow_le_rpow_of_nonpos hR hy.1 (neg_nonpos.mpr hα.le)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnyR.trans hp) hB.le)
              (Real.rpow_nonneg (norm_nonneg _) _)
    have h := outer_radial_row hf ht (fun y => ‖fderiv ℝ K y‖) hDm.norm
      (fun _ => norm_nonneg _) hDsup (P:=B*Real.exp 1) (s:=3-α) (r:=3)
      (by positivity) (by linarith) (by norm_num) hpt x
    have h3 : (3:ℝ)^α ≤ 9 := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hα2
      convert hh using 1 <;> norm_num
    have hrad : 4*Real.pi*(3:ℝ)^(3-(3-α))/(3-(3-α)) ≤ 36*Real.pi*ℓ := by
      rw [show 3-(3-α)=α by ring]
      have hh : 4*Real.pi*(3:ℝ)^α/α ≤ (4*Real.pi*9)/α := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hα.le
      calc _ ≤ (4*Real.pi*9)/α := hh
        _ = _ := by dsimp [α]; rw [div_inv_eq_mul]; ring
    calc _ ≤ M*(B*Real.exp 1)*(4*Real.pi*(3:ℝ)^(3-(3-α))/(3-(3-α))) := h
      _ ≤ M*(B*Real.exp 1)*(36*Real.pi*ℓ) := mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = (36*Real.pi*B*Real.exp 1)*M*ℓ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) hℓ.le

end RepulsiveChaos
