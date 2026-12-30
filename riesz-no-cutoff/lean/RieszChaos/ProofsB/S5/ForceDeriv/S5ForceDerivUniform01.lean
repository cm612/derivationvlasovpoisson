module
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Uniform weighted bounds for the scaled regularised force

The `WB` calculus keeps its derivative constant inside the predicate.  The
constructor `PredictionScaledForceDerivInput` needs a single constant family
uniform in the phase point.  This module exposes the constant (`WBu`),
proves its closure under sums, products, bilinear maps, smooth reparametrisation
and powers, and constructs the uniform transition-region bound for `Q_l` from
the smooth outer factors of `predictionQ_eq_explicit`.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


/-! ## Uniform derivative bounds of the smooth outer factors -/

lemma exists_bound_iteratedFDeriv_one_sub_smoothExtend {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ k (fun r : ℝ => 1 - smoothExtend χ r) u‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_smoothExtend hχ k
  refine ⟨1 + C, by positivity, ?_⟩
  intro u
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hu : 0 ≤ smoothExtend χ u := (smoothExtend_mem_Icc hχ u).1
    have hu1 : smoothExtend χ u ≤ 1 := (smoothExtend_mem_Icc hχ u).2
    have : |1 - smoothExtend χ u| = 1 - smoothExtend χ u := abs_of_nonneg (by linarith)
    rw [this]
    have hle : 1 - smoothExtend χ u ≤ 1 := by linarith
    linarith [hC0]
  | succ n =>
    have hdiff1 : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
        (fun r : ℝ => (1 : ℝ)) u := contDiffAt_const
    have hdiff2 : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
        (smoothExtend χ) u :=
      (contDiff_smoothExtend hχ).contDiffAt.of_le (by exact_mod_cast le_top)
    have hsub0 := iteratedFDeriv_sub_apply (𝕜 := ℝ)
      (f := fun _ : ℝ => (1 : ℝ)) (g := smoothExtend χ) (x := u) hdiff1 hdiff2
    change iteratedFDeriv ℝ (n + 1) (fun r : ℝ => 1 - smoothExtend χ r) u =
      iteratedFDeriv ℝ (n + 1) (fun r : ℝ => (1 : ℝ)) u -
        iteratedFDeriv ℝ (n + 1) (smoothExtend χ) u at hsub0
    rw [hsub0]
    have hconst : iteratedFDeriv ℝ (n + 1) (fun r : ℝ => (1 : ℝ)) u = 0 := by
      simpa using congrFun (iteratedFDeriv_succ_const (𝕜 := ℝ) n (1 : ℝ)) u
    rw [hconst, zero_sub, norm_neg]
    have := hC u
    linarith

lemma contDiff_mul_r_deriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => r * deriv (smoothExtend χ) r) :=
  contDiff_id.mul (contDiff_deriv_smoothExtend hχ)

lemma hasCompactSupport_mul_r_deriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    HasCompactSupport (fun r : ℝ => r * deriv (smoothExtend χ) r) := by
  have hsupp : Function.support (fun r : ℝ => r * deriv (smoothExtend χ) r) ⊆
      Set.Icc (1 : ℝ) 2 := by
    intro r hr
    by_contra hmem
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hlt | hgt
    · have hzero := deriv_smoothExtend_eq_zero_of_le_one hχ hlt.le
      exact hr (by simp [hzero])
    · have hzero := deriv_smoothExtend_eq_zero_of_two_le hχ hgt.le
      exact hr (by simp [hzero])
  exact IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure
    (closure_minimal hsupp isClosed_Icc)

lemma exists_bound_iteratedFDeriv_mul_r_deriv_smoothExtend {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ k (fun r : ℝ => r * deriv (smoothExtend χ) r) u‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    (hasCompactSupport_mul_r_deriv_smoothExtend hχ).exists_bound_iteratedFDeriv
      (contDiff_mul_r_deriv_smoothExtend hχ) k
  exact ⟨C, hC0, fun u => hC k le_rfl u⟩

/-! ## Weighted calculus helpers -/

lemma WB.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Phase} {B h e : ℝ} {f g : Phase → E}
    (hf : WB p B h e f) (hfg : ∀ q : Phase, g q = f q) :
    WB p B h e g := by
  rcases hf with ⟨hp, hh, hB0, hB1, hs, C, hC0, hC⟩
  have htrans : (fun q : Phase => g (wunscale h q)) =
      fun q : Phase => f (wunscale h q) := by
    funext q
    exact hfg _
  refine ⟨hp, hh, hB0, hB1, ?_, C, hC0, ?_⟩
  · rw [htrans]
    exact hs
  · intro k
    rw [htrans]
    exact hC k

lemma WB.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Phase} {B h e : ℝ} {f : Phase → E}
    (hf : WB p B h e f) : WB p B h e (fun q => -f q) := by
  have h := WB.const_smul (-1 : ℝ) hf
  have hfun : (fun q : Phase => (-1 : ℝ) • f q) = fun q => -f q := by
    funext q
    exact neg_one_smul ℝ (f q)
  rw [hfun] at h
  exact h

lemma WB.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Phase} {B h e : ℝ} {f g : Phase → E}
    (hf : WB p B h e f) (hg : WB p B h e g) :
    WB p B h e (fun q => f q - g q) := by
  have h := WB.add hf (WB.neg hg)
  have hfun : (fun q : Phase => f q + -g q) = fun q => f q - g q := by
    funext q
    rw [sub_eq_add_neg]
  rwa [hfun] at h

/-! ## The ratio `r = |Y| / B_l(W)` and its smooth outer compositions -/

lemma WB_r (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) {p : Phase} (hp : p.1 ≠ 0)
    (hBY : predictionRadius row N lval p.2 ≤ ‖p.1‖)
    (hY2B : ‖p.1‖ ≤ 2 * predictionRadius row N lval p.2) :
    WB p (predictionRadius row N lval p.2) (signH row N) 0
      (fun q : Phase => ‖q.1‖ / predictionRadius row N lval q.2) := by
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hnum : WB p (predictionRadius row N lval p.2) (signH row N) (-1)
      (fun q : Phase => ‖q.1‖) :=
    WB.norm_fst (α := α) hα hp hh hB0 hB1 hBY hY2B
  have hden : WB p (predictionRadius row N lval p.2) (signH row N) (-1)
      (fun q : Phase => predictionRadius row N lval q.2) :=
    WB.predictionRadius_snd row hrow hd hN hl hlh hp
  have hinv0 := WB.invPow 1 le_rfl hden rfl
    (fun q => predictionRadius_pos row hN hl q.2)
  have hinv : WB p (predictionRadius row N lval p.2) (signH row N) ((1 : ℕ) : ℝ)
      (fun q : Phase => (predictionRadius row N lval q.2)⁻¹) := by
    refine WB.congr hinv0 (fun q => ?_)
    rw [show (-((1 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hprod := WB.smul hnum hinv
  have hprod' : WB p (predictionRadius row N lval p.2) (signH row N) 0
      (fun q : Phase => ‖q.1‖ • (predictionRadius row N lval q.2)⁻¹) := by
    have hexp : (-1 : ℝ) + ((1 : ℕ) : ℝ) = 0 := by norm_num
    rwa [hexp] at hprod
  refine WB.congr hprod' (fun q => ?_)
  rw [div_eq_mul_inv]
  rfl

/-! ## Outer smooth factors composed with the ratio `r` -/

lemma WB_one_sub_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {p : Phase} {B h : ℝ} {r : Phase → ℝ} (hr : WB p B h 0 r) :
    WB p B h 0 (fun q : Phase => 1 - smoothExtend χ (r q)) := by
  refine WB.comp_bounded (E := ℝ) (g := fun u : ℝ => 1 - smoothExtend χ u)
    ?_ ?_ hr
  · exact contDiff_const.sub (contDiff_smoothExtend hχ)
  · intro k
    exact exists_bound_iteratedFDeriv_one_sub_smoothExtend hχ k

lemma WB_mul_r_deriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {p : Phase} {B h : ℝ} {r : Phase → ℝ} (hr : WB p B h 0 r) :
    WB p B h 0 (fun q : Phase => r q * deriv (smoothExtend χ) (r q)) := by
  refine WB.comp_bounded (E := ℝ) (g := fun u : ℝ => u * deriv (smoothExtend χ) u)
    ?_ ?_ hr
  · exact contDiff_mul_r_deriv_smoothExtend hχ
  · intro k
    exact exists_bound_iteratedFDeriv_mul_r_deriv_smoothExtend hχ k

/-! ## Decomposition of `Q_l` into `K` and the `Γ` curvature term -/

lemma predictionQ_eq_decomp {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (Y W : Pos) :
    predictionQ α χ row N lval Y W =
      (1 - smoothExtend χ (‖Y‖ / predictionRadius row N lval W)) • rieszKernel α Y +
      ((1 / 2 : ℝ) * (-(predictionP row) *
          (1 - predictionTheta row N lval ^ 2)) *
          ((‖Y‖ / predictionRadius row N lval W) *
            deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval W))) •
        (predictionQAlpha row N lval W • rieszKernel α Y -
          predictionQL row N lval W (rieszKernel α Y)) := by
  rw [predictionQ_eq_explicit hχ row hN hl Y W]
  rw [predictionGradRadius_eq_F_smul (row := row) hN hl W]
  set B : ℝ := predictionRadius row N lval W
  set r : ℝ := ‖Y‖ / B
  set Γ : ℝ := predictionQGamma row N lval W
  set θ : ℝ := predictionTheta row N lval
  set c : ℝ := -(predictionP row) * (1 - θ ^ 2)
  have hBne : B ≠ 0 := (predictionRadius_pos row hN hl W).ne'
  have hsecond :
      ((1 / 2 : ℝ) * (deriv (smoothExtend χ) r * ‖Y‖ / B ^ 2)) •
          crossPos ((c * (B * Γ)) • W) (crossPos (rieszKernel α Y) W) =
        ((1 / 2 : ℝ) * c * (r * deriv (smoothExtend χ) r)) •
          (predictionQAlpha row N lval W • rieszKernel α Y -
            predictionQL row N lval W (rieszKernel α Y)) := by
    rw [crossPos_smul_left, crossPos_triple]
    set X : Pos := ‖W‖ ^ 2 • rieszKernel α Y - ⟪rieszKernel α Y, W⟫_ℝ • W
    have hq : predictionQAlpha row N lval W • rieszKernel α Y -
          predictionQL row N lval W (rieszKernel α Y) = Γ • X := by
      simp only [predictionQAlpha, predictionQL_apply, Γ, X]
      rw [innerSL_apply_apply, real_inner_comm (rieszKernel α Y) W]
      simp only [smul_sub, smul_smul]
      ring_nf
    rw [hq]
    have hscalar :
        (1 / 2 : ℝ) * (deriv (smoothExtend χ) r * ‖Y‖ / B ^ 2) *
            (c * (B * Γ)) =
          (1 / 2 : ℝ) * c * (r * deriv (smoothExtend χ) r) * Γ := by
      simp only [r]
      field_simp [hBne]
    calc
      ((1 / 2 : ℝ) * (deriv (smoothExtend χ) r * ‖Y‖ / B ^ 2)) •
            ((c * (B * Γ)) • X)
          = ((1 / 2 : ℝ) * (deriv (smoothExtend χ) r * ‖Y‖ / B ^ 2) *
              (c * (B * Γ))) • X := by rw [smul_smul]
      _ = ((1 / 2 : ℝ) * c * (r * deriv (smoothExtend χ) r) * Γ) • X := by
            rw [hscalar]
      _ = ((1 / 2 : ℝ) * c * (r * deriv (smoothExtend χ) r)) • (Γ • X) := by
            rw [smul_smul]
  rw [hsecond]

/-! ## Weighted bound for the `Γ` curvature operator `predictionQL` -/

lemma contDiff_predictionQL (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ContDiff ℝ (⊤ : ℕ∞) (predictionQL row N lval) := by
  rw [contDiff_clm_apply_iff]
  intro K
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (predictionQGamma row N lval) :=
    contDiff_predictionQGamma row hrow hd hN hl hlh
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => (innerSL ℝ W) K) :=
    contDiff_innerSL_apply K
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => W) := contDiff_id
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => (innerSL ℝ W) K • W) :=
    hinner.smul hW
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Pos => predictionQGamma row N lval W • ((innerSL ℝ W) K • W)) :=
    hγ.smul h1
  refine contDiffOn_univ.mp ?_
  exact h2.contDiffOn.congr (fun W _ => predictionQL_apply row N lval W K)

lemma predictionQL_iteratedFDeriv_clm_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Pos,
      ‖iteratedFDeriv ℝ m (predictionQL row N lval) W‖ ≤
        C * ((1 + ‖W‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2))) := by
  obtain ⟨C, hC0, hC⟩ :=
    predictionQL_apply_iteratedFDeriv_le row hrow hd hN hl hlh m
  refine ⟨C, hC0, ?_⟩
  intro W
  have hcd : ContDiffAt ℝ (m : WithTop ℕ∞) (predictionQL row N lval) W :=
    (contDiff_predictionQL row hrow hd hN hl hlh).contDiffAt.of_le
      (by exact_mod_cast le_top)
  have hfac0 : 0 ≤ (1 + ‖W‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2)) := by
    have h1 : 0 ≤ (1 + ‖W‖ ^ 2)⁻¹ := by positivity
    have h2 : 0 ≤ (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2)) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg h1 h2
  have hCpos : 0 ≤ C * ((1 + ‖W‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2))) :=
    mul_nonneg hC0 hfac0
  refine norm_iteratedFDeriv_clm_le_of_apply hCpos hcd ?_
  intro K
  have h := hC W K
  simpa [mul_assoc] using h

lemma WB_predictionQL_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) {p : Phase} (hp : p.1 ≠ 0) :
    WB p (predictionRadius row N lval p.2) (signH row N) 0
      (fun q : Phase => predictionQL row N lval q.2) := by
  choose C hC0 hC using
    predictionQL_iteratedFDeriv_clm_le row hrow hd hN hl hlh
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  refine WB.of_snd_smooth (F := Pos →L[ℝ] Pos)
    (g := predictionQL row N lval) (C := C) hp hh hB0 hB1
    (contDiff_predictionQL row hrow hd hN hl hlh) ?_ hC0
  intro k
  have hbound := hC k p.2
  have hfactor := norm_sq_factor_le_rho (row := row) hN hl p.2 k 0
  have hfactor' : (1 + ‖p.2‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2 + (0 : ℕ))) ≤
      (predictionRho row N lval p.2) ^ (-((k : ℝ) + 2 * ((0 : ℕ) : ℝ))) := hfactor
  have hfactor'' : (1 + ‖p.2‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2)) ≤
      (predictionRho row N lval p.2) ^ (-(k : ℝ)) := by
    simpa using hfactor'
  have hrho := predictionRho_rpow_neg_le_hB (row := row) hd hN hl hlh p.2 k
  calc ‖iteratedFDeriv ℝ k (predictionQL row N lval) p.2‖
      ≤ C k * ((1 + ‖p.2‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2))) := hbound
    _ ≤ C k * (predictionRho row N lval p.2) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor'' (hC0 k)
    _ ≤ C k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left hrho (hC0 k)
    _ = C k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(0 : ℝ) - (k : ℝ)) := by
        rw [show -(0 : ℝ) - (k : ℝ) = -(k : ℝ) by ring]
        ring

lemma WB_predictionQL_kernel {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {p : Phase} (hp : p.1 ≠ 0)
    (hBY : predictionRadius row N lval p.2 ≤ ‖p.1‖)
    (_hY2B : ‖p.1‖ ≤ 2 * predictionRadius row N lval p.2) :
    WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase => predictionQL row N lval q.2 (rieszKernel α q.1)) := by
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hop : WB p (predictionRadius row N lval p.2) (signH row N) 0
      (fun q : Phase => predictionQL row N lval q.2) :=
    WB_predictionQL_snd row hrow hd hN hl hlh hp
  have hk : WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase => rieszKernel α q.1) :=
    WB.kernel_fst hα.pos hp hh hB0 hB1 hBY
  let L : (Pos →L[ℝ] Pos) →L[ℝ] Pos →L[ℝ] Pos :=
    (ContinuousLinearMap.apply ℝ Pos).flip
  have hbil := WB.bilinear (L := L) hop hk
  have hbil' : WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase => L (predictionQL row N lval q.2) (rieszKernel α q.1)) := by
    simpa using hbil
  refine WB.congr hbil' (fun q => ?_)
  simp [L]

lemma WB_predictionQGammaCurl {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {p : Phase} (hp : p.1 ≠ 0)
    (hBY : predictionRadius row N lval p.2 ≤ ‖p.1‖)
    (hY2B : ‖p.1‖ ≤ 2 * predictionRadius row N lval p.2) :
    WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase =>
        predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
          predictionQL row N lval q.2 (rieszKernel α q.1)) := by
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hAlpha := WB.predictionQAlpha_snd row hrow hd hN hl hlh hp
  have hk : WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase => rieszKernel α q.1) :=
    WB.kernel_fst hα.pos hp hh hB0 hB1 hBY
  have hterm1 := WB.smul hAlpha hk
  have hterm1' : WB p (predictionRadius row N lval p.2) (signH row N) α
      (fun q : Phase => predictionQAlpha row N lval q.2 • rieszKernel α q.1) := by
    simpa using hterm1
  have hterm2 := WB_predictionQL_kernel hα row hrow hd hN hl hlh hp hBY hY2B
  exact WB.sub hterm1' hterm2


end RieszChaos
