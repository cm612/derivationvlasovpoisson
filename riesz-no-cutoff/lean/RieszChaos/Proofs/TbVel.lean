module

public import RieszChaos.Setting.PathLossProfile
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Velocity nondegeneracy for the tube lemma (brief File 1, `tb_velocities`, `tb_open`)

For a `PathLossProfile` we show that the velocity score `ψ_s(z) = ∇_v log f_s(z)`
is not a constant along the velocity variable at time `0`: there are two velocities
`v, v'` with `|v - v'| ≥ M` and a unit direction `e ⟂ (v - v')` in which the
score difference `ψ_0(0,v) - ψ_0(0,v')` has a positive component.

Proof strategy (`tb_velocities`, by contradiction):
* `tb_parallel_of_perp`: a vector orthogonal to every unit `e ⟂ w` is a multiple of `w`.
* `tb_equal_of_perp`: under the negated conclusion, the score difference is parallel to
  `v - v'` for far apart velocities, hence bounded by `2C/|v - v'|`; letting `v₃ = R ω`
  with `R → ∞` and `ω ⟂ u` shows `⟪ψ v₁ - ψ v₂, u⟫ = 0` for all `u`, so `ψ` is constant.
* `ψ` constant means `v ↦ log f_0(0,v)` has constant gradient, so `log f_0(0,v) - ⟪c,v⟫`
  is constant; then `f_0(0,v) + f_0(0,-v) ≥ 2 f_0(0,0)`, contradicting the decay of `f_0`.

`tb_open` extends the strict positivity to a neighbourhood using joint continuity of
the score in `(s, z)` on `[0,T+1] × Phase` (`tb_score_continuousOn`, adapted from
`soft_velocityScore_continuousOn`; uses only `PathLossProfile` fields).

Sign convention: the score difference is always written `⟪ψ(·) - ψ(·), e⟫`, with the
difference first and the unit direction `e` second.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Time zero lies in the profile interval `[0, T+1]`. -/
lemma tb_zero_mem_profile (h : PathLossProfile T f) : (0 : ℝ) ∈ profileTimeInterval T :=
  ⟨le_rfl, by linarith [h.hT]⟩

/-- Joint continuity of the velocity score in `(t, z)` on `[0, T+1] × Phase`. -/
lemma tb_score_continuousOn (h : PathLossProfile T f) :
    ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  set S := profileTimeInterval T ×ˢ (univ : Set Phase) with hS
  have hSdiff : UniqueDiffOn ℝ S := by
    have hI : UniqueDiffOn ℝ (profileTimeInterval T) :=
      uniqueDiffOn_Icc (by linarith [h.hT])
    rw [hS]
    exact UniqueDiffOn.prod hI uniqueDiffOn_univ
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) S :=
    h.classical.contDiffOn
  let J : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  let D : ℝ × Phase → (Pos →L[ℝ] ℝ) := fun p =>
    (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S p).comp J
  have hD : ContinuousOn D S :=
    (hF.continuousOn_fderivWithin hSdiff (by norm_num)).clm_comp continuousOn_const
  have hkey : ∀ p ∈ S, velocityScore f p.1 p.2 =
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p) := by
    rintro ⟨t, z⟩ hp
    have ht : t ∈ profileTimeInterval T := hp.1
    have hpos : 0 < f t z := h.positive t ht z
    have hQ : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) J z.2 := by
      have h1 : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase))
          ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))
          z.2 :=
        (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
      convert h1 using 1
      refine ContinuousLinearMap.ext fun w => ?_
      simp [J]
    have hQS : ∀ w : Pos, ((t, (z.1, w)) : ℝ × Phase) ∈ S := fun w => ⟨ht, mem_univ _⟩
    have hFd : HasFDerivWithinAt (fun q : ℝ × Phase => f q.1 q.2)
        (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)) S (t, z) :=
      (hF.differentiableOn (by norm_num) (t, z) hp).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt ((fun q : ℝ × Phase => f q.1 q.2) ∘
        (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) univ z.2 :=
      HasFDerivWithinAt.comp z.2 hFd hQ.hasFDerivWithinAt (fun w _ => hQS w)
    have hG : HasFDerivAt (fun w : Pos => f t (z.1, w))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) z.2 :=
      hasFDerivWithinAt_univ.1 hcomp
    have hlog := hG.log (show f t (z.1, z.2) ≠ 0 from hpos.ne')
    rw [velocityScore_of_pos f t z hpos]
    unfold gradient
    have hfd : fderiv ℝ (fun w : Pos => Real.log (f t (z.1, w))) z.2 =
        (f t z)⁻¹ • (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J :=
      hlog.fderiv
    rw [hfd, map_smul]
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p)) S :=
    ((hF.continuousOn.inv₀ (fun p hp => (h.positive p.1 hp.1 p.2).ne')).smul
      ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hD))
  exact hcont.congr (fun p hp => hkey p hp)

/-- A vector `x` whose inner product with every unit vector orthogonal to `w` vanishes
is a multiple of `w`. -/
lemma tb_parallel_of_perp (x w : Pos)
    (h : ∀ e : Pos, ‖e‖ = 1 → ⟪w, e⟫_ℝ = 0 → ⟪x, e⟫_ℝ = 0) :
    ∃ a : ℝ, x = a • w := by
  set a : ℝ := ⟪w, x⟫_ℝ / ‖w‖ ^ 2 with ha
  set d : Pos := x - a • w with hd
  have hwd : ⟪w, d⟫_ℝ = 0 := by
    by_cases hw : w = 0
    · simp [hd, hw]
    · have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      rw [hd, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha,
        div_mul_cancel₀ _ hw2, sub_self]
  have hd0 : d = 0 := by
    by_contra hne
    have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    set e : Pos := ‖d‖⁻¹ • d with he_def
    have he1 : ‖e‖ = 1 := by
      rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn]
    have hwe : ⟪w, e⟫_ℝ = 0 := by
      rw [he_def, real_inner_smul_right, hwd, mul_zero]
    have hxe := h e he1 hwe
    have hde : ⟪d, e⟫_ℝ = ‖d‖ := by
      rw [he_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hae : ⟪a • w, e⟫_ℝ = 0 := by
      rw [real_inner_smul_left, hwe, mul_zero]
    have hxe' : ⟪x, e⟫_ℝ = ‖d‖ := by
      have hx : x = d + a • w := by rw [hd]; abel
      rw [hx, inner_add_left, hde, hae, add_zero]
    rw [hxe] at hxe'
    exact hdn hxe'.symm
  refine ⟨a, ?_⟩
  have : x - a • w = 0 := hd0
  exact sub_eq_zero.mp this

/-- For every `u : Pos` there is a unit vector orthogonal to `u`. -/
lemma tb_perp_exists (u : Pos) : ∃ ω : Pos, ‖ω‖ = 1 ∧ ⟪ω, u⟫_ℝ = 0 := by
  by_cases hu : u = 0
  · refine ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp, ?_⟩
    simp [hu]
  · have : Fact (Module.finrank ℝ Pos = 2 + 1) := ⟨by simp [Pos]⟩
    have hdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 := by
      rw [Submodule.finrank_orthogonal_span_singleton (n := 2) hu]
    have hne : (ℝ ∙ u)ᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      norm_num at hdim
    obtain ⟨ω, hωmem, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hωu : ⟪u, ω⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hωmem
    have hωn : ‖ω‖ ≠ 0 := norm_ne_zero_iff.mpr hω0
    refine ⟨‖ω‖⁻¹ • ω, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hωn]
    · have hωu' : ⟪ω, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hωu
      rw [real_inner_smul_left, hωu', mul_zero]

/-- If the score differences of far-apart velocities are orthogonal to every unit direction
`e ⟂ (v - v')`, then the score map `P` is constant.  Proof: such differences are multiples
of `v - v'` with coefficient `≤ 2C/|v - v'|`; testing against `u` with `v₃ = R ω`,
`ω ⟂ u`, `ω` unit, gives `⟪P v₁ - P v₂, u⟫ = O(1/R)`, hence `0`. -/
lemma tb_equal_of_perp {P : Pos → Pos} {C M : ℝ} (hCb : ∀ v, ‖P v‖ ≤ C)
    (hperp : ∀ v v' e : Pos, M ≤ ‖v - v'‖ → ‖e‖ = 1 → ⟪v - v', e⟫_ℝ = 0 →
      ⟪P v - P v', e⟫_ℝ = 0) (v₁ v₂ : Pos) : P v₁ = P v₂ := by
  have hpar : ∀ v v' : Pos, M ≤ ‖v - v'‖ → ∃ a : ℝ, P v - P v' = a • (v - v') ∧
      |a| * ‖v - v'‖ ≤ 2 * C := by
    intro v v' hM
    obtain ⟨a, ha⟩ := tb_parallel_of_perp (P v - P v') (v - v')
      (fun e he hor => hperp v v' e hM he hor)
    refine ⟨a, ha, ?_⟩
    have hn : ‖P v - P v'‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans (by linarith [hCb v, hCb v'])
    rw [ha, norm_smul, Real.norm_eq_abs] at hn
    exact hn
  have hinner : ∀ u : Pos, ⟪P v₁ - P v₂, u⟫_ℝ = 0 := by
    intro u
    obtain ⟨ω, hω1, hωu⟩ := tb_perp_exists u
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (‖v₁‖ + ‖v₂‖) * ‖u‖ := ⟨_, rfl⟩
    obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = 2 * (‖v₁‖ + ‖v₂‖ + |M| + 1) := ⟨_, rfl⟩
    have hR₀pos : 0 < R₀ := by rw [hR₀]; positivity
    have key : ∀ R : ℝ, R₀ ≤ R → |⟪P v₁ - P v₂, u⟫_ℝ| ≤ 4 * C * B / R := by
      intro R hR
      have hRpos : 0 < R := lt_of_lt_of_le hR₀pos hR
      obtain ⟨v₃, hv₃⟩ : ∃ v₃ : Pos, v₃ = R • ω := ⟨_, rfl⟩
      have hv₃n : ‖v₃‖ = R := by
        rw [hv₃, norm_smul, hω1, mul_one, Real.norm_eq_abs, abs_of_pos hRpos]
      have hwi : ∀ v : Pos, ‖v‖ ≤ ‖v₁‖ + ‖v₂‖ → R / 2 ≤ ‖v - v₃‖ := by
        intro v hv
        have h1 := norm_sub_norm_le v₃ v
        rw [norm_sub_rev, hv₃n] at h1
        have := abs_nonneg M
        rw [hR₀] at hR
        linarith
      have hv1 : ‖v₁‖ ≤ ‖v₁‖ + ‖v₂‖ := by linarith [norm_nonneg v₂]
      have hv2 : ‖v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := by linarith [norm_nonneg v₁]
      have hw1 : R / 2 ≤ ‖v₁ - v₃‖ := hwi v₁ hv1
      have hw2 : R / 2 ≤ ‖v₂ - v₃‖ := hwi v₂ hv2
      have hMR : |M| + 1 ≤ R / 2 := by
        rw [hR₀] at hR
        linarith [norm_nonneg v₁, norm_nonneg v₂]
      have hM1 : M ≤ ‖v₁ - v₃‖ := by linarith [le_abs_self M]
      have hM2 : M ≤ ‖v₂ - v₃‖ := by linarith [le_abs_self M]
      obtain ⟨a₁, ha₁, hb₁⟩ := hpar v₁ v₃ hM1
      obtain ⟨a₂, ha₂, hb₂⟩ := hpar v₂ v₃ hM2
      have hA₁ : |a₁| ≤ 4 * C / R := by
        rw [le_div_iff₀ hRpos]
        have := mul_le_mul_of_nonneg_left hw1 (abs_nonneg a₁)
        nlinarith
      have hA₂ : |a₂| ≤ 4 * C / R := by
        rw [le_div_iff₀ hRpos]
        have := mul_le_mul_of_nonneg_left hw2 (abs_nonneg a₂)
        nlinarith
      have hdecomp : P v₁ - P v₂ = a₁ • (v₁ - v₃) - a₂ • (v₂ - v₃) := by
        rw [← ha₁, ← ha₂]; abel
      have hperpv : ∀ v : Pos, ⟪v - v₃, u⟫_ℝ = ⟪v, u⟫_ℝ := by
        intro v
        rw [hv₃, inner_sub_left, real_inner_smul_left, hωu, mul_zero, sub_zero]
      have hinner_eq : ⟪P v₁ - P v₂, u⟫_ℝ = a₁ * ⟪v₁, u⟫_ℝ - a₂ * ⟪v₂, u⟫_ℝ := by
        rw [hdecomp, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hperpv,
          hperpv]
      have hb : |⟪P v₁ - P v₂, u⟫_ℝ| ≤ |a₁| * (‖v₁‖ * ‖u‖) + |a₂| * (‖v₂‖ * ‖u‖) := by
        rw [hinner_eq]
        calc |a₁ * ⟪v₁, u⟫_ℝ - a₂ * ⟪v₂, u⟫_ℝ|
            ≤ |a₁ * ⟪v₁, u⟫_ℝ| + |a₂ * ⟪v₂, u⟫_ℝ| := abs_sub _ _
          _ = |a₁| * |⟪v₁, u⟫_ℝ| + |a₂| * |⟪v₂, u⟫_ℝ| := by rw [abs_mul, abs_mul]
          _ ≤ |a₁| * (‖v₁‖ * ‖u‖) + |a₂| * (‖v₂‖ * ‖u‖) :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v₁ u) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v₂ u) (abs_nonneg _))
      calc |⟪P v₁ - P v₂, u⟫_ℝ|
          ≤ |a₁| * (‖v₁‖ * ‖u‖) + |a₂| * (‖v₂‖ * ‖u‖) := hb
        _ ≤ (4 * C / R) * (‖v₁‖ * ‖u‖) + (4 * C / R) * (‖v₂‖ * ‖u‖) :=
          add_le_add (mul_le_mul_of_nonneg_right hA₁ (by positivity))
            (mul_le_mul_of_nonneg_right hA₂ (by positivity))
        _ = 4 * C * B / R := by rw [hB]; ring
    by_contra hne
    have hεpos : 0 < |⟪P v₁ - P v₂, u⟫_ℝ| := abs_pos.mpr hne
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max R₀ (4 * C * B / |⟪P v₁ - P v₂, u⟫_ℝ| + 1) :=
      ⟨_, rfl⟩
    have hRR₀ : R₀ ≤ R := by rw [hR]; exact le_max_left _ _
    have hRgt : 4 * C * B / |⟪P v₁ - P v₂, u⟫_ℝ| + 1 ≤ R := by
      rw [hR]; exact le_max_right _ _
    have hRpos : 0 < R := lt_of_lt_of_le hR₀pos hRR₀
    have h1 := key R hRR₀
    have h3 : 4 * C * B / |⟪P v₁ - P v₂, u⟫_ℝ| < R := by linarith
    rw [div_lt_iff₀ hεpos] at h3
    have h2 : 4 * C * B / R < |⟪P v₁ - P v₂, u⟫_ℝ| := by
      rw [div_lt_iff₀ hRpos]
      linarith
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (P v₁ - P v₂)))

/-- Lemma `tb_velocities` (brief File 1). If `v ↦ ψ_0(0,v)` were parallel to `v - v'`
for all far pairs, then `v ↦ log f_0(0,v)` would be affine, contradicting the decay of `f_0`
together with positivity. -/
theorem tb_velocities {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) (M : ℝ) :
    ∃ (x₀ v v' e : Pos) (κ : ℝ), 0 < κ ∧ ‖e‖ = 1 ∧ ⟪e, v - v'⟫_ℝ = 0 ∧ M ≤ ‖v - v'‖ ∧
      κ ≤ ⟪velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'), e⟫_ℝ := by
  by_contra hcon
  have ht0 : (0 : ℝ) ∈ profileTimeInterval T := tb_zero_mem_profile h
  obtain ⟨C, hC0, hCb⟩ := h.score_boundedLipschitz.bounded
  have hCb0 : ∀ v : Pos, ‖velocityScore f 0 (0, v)‖ ≤ C := fun v => hCb 0 ht0 (0, v)
  have hperp : ∀ v v' e : Pos, M ≤ ‖v - v'‖ → ‖e‖ = 1 → ⟪v - v', e⟫_ℝ = 0 →
      ⟪velocityScore f 0 (0, v) - velocityScore f 0 (0, v'), e⟫_ℝ = 0 := by
    intro v v' e hM he hor
    have hor' : ⟪e, v - v'⟫_ℝ = 0 := by rw [real_inner_comm]; exact hor
    have hle : ⟪velocityScore f 0 (0, v) - velocityScore f 0 (0, v'), e⟫_ℝ ≤ 0 := by
      by_contra hpos'
      have hpos := not_le.mp hpos'
      exact hcon ⟨0, v, v', e, _, hpos, he, hor', hM, le_rfl⟩
    have hle' : ⟪velocityScore f 0 (0, v) - velocityScore f 0 (0, v'), -e⟫_ℝ ≤ 0 := by
      by_contra hpos'
      have hpos := not_le.mp hpos'
      refine hcon ⟨0, v, v', -e, _, hpos, by rw [norm_neg, he], ?_, hM, le_rfl⟩
      rw [inner_neg_left, hor', neg_zero]
    rw [inner_neg_right] at hle'
    exact le_antisymm hle (by linarith)
  have hconst : ∀ v₁ v₂ : Pos, velocityScore f 0 (0, v₁) = velocityScore f 0 (0, v₂) :=
    fun v₁ v₂ => tb_equal_of_perp (P := fun v => velocityScore f 0 (0, v)) hCb0 hperp v₁ v₂
  have hPc : ∀ v : Pos, velocityScore f 0 (0, v) = velocityScore f 0 (0, 0) :=
    fun v => hconst v 0
  have hpos : ∀ v : Pos, 0 < f 0 (0, v) := fun v => h.positive 0 ht0 (0, v)
  have hdiff : Differentiable ℝ (fun v : Pos => f 0 (0, v)) := by
    have hc2 : ContDiff ℝ 2 (f 0) := h.contDiff_two 0 ht0
    have hmap : ContDiff ℝ 2 (fun v : Pos => ((0 : Pos), v) : Pos → Phase) :=
      contDiff_const.prodMk contDiff_id
    exact (hc2.comp hmap).differentiable (by norm_num)
  have hlogd : Differentiable ℝ (fun v : Pos => Real.log (f 0 (0, v))) :=
    fun v => (hdiff v).log (hpos v).ne'
  have hfd : ∀ v : Pos, fderiv ℝ (fun w : Pos => Real.log (f 0 (0, w)))
      v = InnerProductSpace.toDual ℝ Pos (velocityScore f 0 (0, 0)) := by
    intro v
    have hg : gradient (fun w : Pos => Real.log (f 0 (0, w))) v = velocityScore f 0 (0, 0) := by
      have h1 : velocityScore f 0 (0, v) = gradient (fun w : Pos => Real.log (f 0 (0, w))) v :=
        velocityScore_of_pos f 0 (0, v) (hpos v)
      rw [← h1, hPc v]
    unfold gradient at hg
    rw [← hg, LinearIsometryEquiv.apply_symm_apply]
  have hLd : ∀ w : Pos, HasFDerivAt (fun w : Pos => ⟪velocityScore f 0 (0, 0), w⟫_ℝ)
      (InnerProductSpace.toDual ℝ Pos (velocityScore f 0 (0, 0))) w :=
    fun w => (InnerProductSpace.toDual ℝ Pos (velocityScore f 0 (0, 0))).hasFDerivAt
  have hk : ∀ v : Pos, fderiv ℝ (fun w : Pos =>
      Real.log (f 0 (0, w)) - ⟪velocityScore f 0 (0, 0), w⟫_ℝ) v = 0 := by
    intro v
    have hsub : fderiv ℝ (fun w : Pos => Real.log (f 0 (0, w)) - ⟪velocityScore f 0 (0, 0), w⟫_ℝ) v =
        fderiv ℝ (fun w : Pos => Real.log (f 0 (0, w))) v -
          fderiv ℝ (fun w : Pos => ⟪velocityScore f 0 (0, 0), w⟫_ℝ) v :=
      fderiv_sub (hlogd v) (hLd v).differentiableAt
    rw [hsub, hfd v, (hLd v).fderiv, sub_self]
  have hdk : Differentiable ℝ (fun w : Pos =>
      Real.log (f 0 (0, w)) - ⟪velocityScore f 0 (0, 0), w⟫_ℝ) :=
    fun w => (hlogd w).sub (hLd w).differentiableAt
  have hconstk : ∀ v : Pos, Real.log (f 0 (0, v)) - ⟪velocityScore f 0 (0, 0), v⟫_ℝ =
      Real.log (f 0 (0, 0)) - ⟪velocityScore f 0 (0, 0), (0 : Pos)⟫_ℝ :=
    fun v => is_const_of_fderiv_eq_zero hdk hk v 0
  have hFpos : 0 < f 0 (0, 0) := hpos 0
  have hexp : ∀ v : Pos, f 0 (0, v) =
      f 0 (0, 0) * Real.exp ⟪velocityScore f 0 (0, 0), v⟫_ℝ := by
    intro v
    have hk0 := hconstk v
    simp only [inner_zero_right, sub_zero] at hk0
    have hlog : Real.log (f 0 (0, v)) = Real.log (f 0 (0, 0)) + ⟪velocityScore f 0 (0, 0), v⟫_ℝ := by
      linarith
    calc f 0 (0, v) = Real.exp (Real.log (f 0 (0, v))) := (Real.exp_log (hpos v)).symm
      _ = Real.exp (Real.log (f 0 (0, 0)) + ⟪velocityScore f 0 (0, 0), v⟫_ℝ) := by rw [hlog]
      _ = f 0 (0, 0) * Real.exp ⟪velocityScore f 0 (0, 0), v⟫_ℝ := by
        rw [Real.exp_add, Real.exp_log hFpos]
  have hsum : ∀ v : Pos, 2 * f 0 (0, 0) ≤ f 0 (0, v) + f 0 (0, -v) := by
    intro v
    rw [hexp v, hexp (-v), inner_neg_right]
    have h1 := Real.add_one_le_exp ⟪velocityScore f 0 (0, 0), v⟫_ℝ
    have h2 := Real.add_one_le_exp (-⟪velocityScore f 0 (0, 0), v⟫_ℝ)
    have h3 : 2 ≤ Real.exp ⟪velocityScore f 0 (0, 0), v⟫_ℝ +
        Real.exp (-⟪velocityScore f 0 (0, 0), v⟫_ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hFpos.le
    nlinarith
  obtain ⟨Cd, hCd0, hCd⟩ := h.rapid_decay_two 0 (by norm_num) 1
  have hbr : ∀ v : Pos, ∀ R : ℝ, 0 ≤ R → R ≤ ‖v‖ → R ≤ japaneseBracket (0, v) := by
    intro v R hR hRv
    calc R ≤ ‖v‖ := hRv
      _ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = japaneseBracket (0, v) := by simp [japaneseBracket, phaseNormSq]
  have hdecay : ∀ v : Pos, f 0 (0, v) * japaneseBracket (0, v) ≤ Cd := by
    intro v
    have := hCd 0 ht0 (0, v)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hpos v), pow_one,
      mul_comm] at this
    exact this
  obtain ⟨w, hw1⟩ : ∃ w : Pos, ‖w‖ = 1 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Cd / f 0 (0, 0) + 1 := ⟨_, rfl⟩
  have hRpos : 0 < R := by
    have := div_nonneg hCd0 hFpos.le
    rw [hR]; linarith
  have hvn : ‖R • w‖ = R := by
    rw [norm_smul, hw1, mul_one, Real.norm_eq_abs, abs_of_pos hRpos]
  have hA : f 0 (0, R • w) * R ≤ Cd :=
    calc f 0 (0, R • w) * R ≤ f 0 (0, R • w) * japaneseBracket (0, R • w) :=
          mul_le_mul_of_nonneg_left (hbr (R • w) R hRpos.le (le_of_eq hvn.symm)) (hpos _).le
      _ ≤ Cd := hdecay (R • w)
  have hB : f 0 (0, -(R • w)) * R ≤ Cd :=
    calc f 0 (0, -(R • w)) * R ≤ f 0 (0, -(R • w)) * japaneseBracket (0, -(R • w)) :=
          mul_le_mul_of_nonneg_left
            (hbr (-(R • w)) R hRpos.le (le_of_eq (by rw [norm_neg, hvn]))) (hpos _).le
      _ ≤ Cd := hdecay (-(R • w))
  have hs := hsum (R • w)
  have hs' := mul_le_mul_of_nonneg_right hs hRpos.le
  have h4 : 2 * (f 0 (0, 0) * R) ≤ 2 * Cd := by nlinarith
  have h5 : f 0 (0, 0) * R = Cd + f 0 (0, 0) := by
    rw [hR]
    field_simp
  linarith

/-- Lemma `tb_open` (brief File 1, second statement). The strict positivity from
`tb_velocities` persists on a neighbourhood: joint continuity of the score on
`[0, T+1] × Phase` gives a uniform `δ`, with `s ∈ [0, δ]` and both phase points within `δ`
of the chosen velocities at `x₀`. -/
theorem tb_open {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) (M : ℝ) :
    ∃ (x₀ v v' e : Pos) (κ δ : ℝ), 0 < κ ∧ ‖e‖ = 1 ∧ ⟪e, v - v'⟫_ℝ = 0 ∧ M ≤ ‖v - v'‖ ∧
      κ ≤ ⟪velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'), e⟫_ℝ ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) δ, ∀ z z' : Phase, ‖z - (x₀, v)‖ ≤ δ → ‖z' - (x₀, v')‖ ≤ δ →
        κ / 2 ≤ ⟪velocityScore f s z - velocityScore f s z', e⟫_ℝ := by
  obtain ⟨x₀, v, v', e, κ, hκ, he, hor, hM, hκe⟩ := tb_velocities h M
  have ht0 : (0 : ℝ) ∈ profileTimeInterval T := tb_zero_mem_profile h
  set S : Set (ℝ × (Phase × Phase)) := profileTimeInterval T ×ˢ (univ ×ˢ univ) with hS
  have hg : Continuous (fun p : ℝ × (Phase × Phase) => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hg' : Continuous (fun p : ℝ × (Phase × Phase) => (p.1, p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hmaps : MapsTo (fun p : ℝ × (Phase × Phase) => (p.1, p.2.1)) S
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  have hmaps' : MapsTo (fun p : ℝ × (Phase × Phase) => (p.1, p.2.2)) S
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  have hA : ContinuousOn (fun p : ℝ × (Phase × Phase) => velocityScore f p.1 p.2.1) S :=
    ContinuousOn.comp (tb_score_continuousOn h) hg.continuousOn hmaps
  have hB : ContinuousOn (fun p : ℝ × (Phase × Phase) => velocityScore f p.1 p.2.2) S :=
    ContinuousOn.comp (tb_score_continuousOn h) hg'.continuousOn hmaps'
  have hΦ : ContinuousOn (fun p : ℝ × (Phase × Phase) =>
      ⟪velocityScore f p.1 p.2.1 - velocityScore f p.1 p.2.2, e⟫_ℝ) S :=
    ContinuousOn.inner (hA.sub hB) continuousOn_const
  have hp0S : ((0 : ℝ), ((x₀, v), (x₀, v'))) ∈ S := ⟨ht0, mem_univ _, mem_univ _⟩
  have hΦ0 : κ / 2 < ⟪velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'), e⟫_ℝ := by
    linarith [hκe]
  have hlim : Tendsto (fun p : ℝ × (Phase × Phase) =>
      ⟪velocityScore f p.1 p.2.1 - velocityScore f p.1 p.2.2, e⟫_ℝ) (𝓝[S] ((0 : ℝ), ((x₀, v), (x₀, v')))) (𝓝
      ⟪velocityScore f 0 (x₀, v) - velocityScore f 0 (x₀, v'), e⟫_ℝ) :=
    hΦ _ hp0S
  have hev := Tendsto.eventually hlim (lt_mem_nhds hΦ0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨x₀, v, v', e, κ, min (ε / 2) 1, hκ, he, hor, hM, hκe, lt_min (by linarith) one_pos,
    min_le_right _ _, ?_⟩
  intro s hs z z' hz hz'
  have hδ : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  have hmemS : ((s, (z, z')) : ℝ × (Phase × Phase)) ∈ S := by
    refine ⟨⟨hs.1, ?_⟩, mem_univ _, mem_univ _⟩
    linarith [hs.2, min_le_right (ε / 2) (1 : ℝ), h.hT]
  have hdist : dist ((s, (z, z')) : ℝ × (Phase × Phase)) ((0 : ℝ), ((x₀, v), (x₀, v'))) < ε := by
    rw [Prod.dist_eq, Prod.dist_eq]
    apply max_lt
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2]
    · apply max_lt
      · rw [dist_eq_norm]; linarith [hz]
      · rw [dist_eq_norm]; linarith [hz']
  exact (hball hdist hmemS).le

end RieszChaos
