module

public import VPFPChaos.Limit.Estimates

/-!
# Group G, part 6: the translation estimates (E3), (E4) and `S_estimates`

(E3) `‖S_τ h(· + ξ) - S_τ h‖_B ≤ C ‖ξ‖ τ^{-3/2} ‖h‖_B` and (E4) `‖S_τ ∇_v·g (· + ξ) - S_τ ∇_v·g‖_B ≤ C ‖ξ‖ τ^{-2} ‖g‖_B`
for `0 < τ ≤ 1`, proved by the same route: the translation `z ↦ z + (ξ, 0)` of the phase variable
becomes the translation `a ↦ a + ξ` of the kernel (`integral_shear_shift`), the difference of the kernels is
`∫_0^1 ∂_s Γ(a + sξ, b) ds` (`gam_diff_bound`, `gamD_diff_bound`, from the explicit derivatives
`hasDerivAt_gam_shift`, `hasDerivAt_gamD_shift`), the a.e. identity on the domain follows from the
Tonelli bound `ae_integrable_shear` (via `shear_lintegral_core`), and the `a`-integral is removed by the
translation invariance in `(ξ s, 0)` (`trans_fubini`). The bound on the kernel moments is `gam_moments`.

Main declarations: `gam_diff_bound`, `gamD_diff_bound`, `trans_L1`, `trans_L1_vec`,
`Sfree_translate_bound` (E3), `SdivV_translate_bound` (E4), `S_estimates` (G5).
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal


theorem gamA_continuous (σ τ : ℝ) : Continuous (gamA σ τ) := by
  unfold gamA; fun_prop

theorem gamB_continuous (σ τ : ℝ) : Continuous (gamB σ τ) := by
  unfold gamB; fun_prop

theorem gam_continuous (σ τ : ℝ) : Continuous (gam σ τ) := by
  have e : gam σ τ = fun q : Pos × Pos => gamA σ τ (q.1 - (τ / 2) • q.2) * gamB σ τ q.2 :=
    funext (gam_eq σ τ)
  rw [e]
  have h1 := gamA_continuous σ τ
  have h2 := gamB_continuous σ τ
  have h3 : Continuous (fun q : Pos × Pos => q.1 - (τ / 2) • q.2) := by fun_prop
  exact (h1.comp h3).mul (h2.comp continuous_snd)

theorem gamX_continuous (σ τ : ℝ) : Continuous (gamX σ τ) := by
  unfold gamX
  have hc : Continuous (fun q : Pos × Pos => (6 / (σ * τ ^ 3)) • (q.1 - (τ / 2) • q.2)) := by
    fun_prop
  exact (gam_continuous σ τ).neg.smul hc

theorem gam_eq_gauss (σ τ : ℝ) (q : Pos × Pos) :
    gam σ τ q = (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(3 / (σ * τ ^ 3)) * ‖q.1 - (τ / 2) • q.2‖ ^ 2) * gamB σ τ q.2 := by
  rw [gam_eq, gamA_eq_gauss]

theorem hasDerivAt_gam_shift (σ τ : ℝ) (ξ a b : Pos) (s : ℝ) :
    HasDerivAt (fun t : ℝ => gam σ τ (a + t • ξ, b))
      (inner ℝ (gamX σ τ (a + s • ξ, b)) ξ) s := by
  have hx : HasDerivAt (fun t : ℝ => a + t • ξ - (τ / 2) • b) ξ s := by
    simpa using (((hasDerivAt_id' s).smul_const ξ).const_add a).sub_const ((τ / 2) • b)
  have hn := hx.norm_sq
  have hE := ((hn.const_mul (-(3 / (σ * τ ^ 3)))).exp).const_mul
    ((2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2)) |>.mul_const (gamB σ τ b)
  have hf : (fun t : ℝ => gam σ τ (a + t • ξ, b)) = fun t : ℝ =>
      (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(3 / (σ * τ ^ 3)) * ‖a + t • ξ - (τ / 2) • b‖ ^ 2) * gamB σ τ b := by
    funext t
    rw [gam_eq_gauss]
  rw [hf]
  convert hE using 1
  rw [gamX, real_inner_smul_left, real_inner_smul_left]
  rw [show (a + s • ξ, b).1 - (τ / 2) • (a + s • ξ, b).2 = a + s • ξ - (τ / 2) • b from rfl]
  rw [gam_eq_gauss]
  ring

/-! ### Generic shift identities -/

theorem shearPt_shift (τ : ℝ) (ξ : Pos) (q : Pos × Pos) (z : Phase) :
    shearPt τ (q.1 - ξ, q.2) z = shearPt τ q (z.1 + ξ, z.2) := by
  unfold shearPt
  ext
  · simp only
    abel_nf
  · simp

theorem integral_shear_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ) (ξ : Pos) (f : Pos × Pos → Phase → E) (z : Phase) :
    ∫ q, f q (shearPt τ q (z.1 + ξ, z.2)) = ∫ q, f (q.1 + ξ, q.2) (shearPt τ q z) := by
  have hc : Measurable (fun q : Pos × Pos => q) := measurable_id
  set F : Pos × Pos → E := fun p => f p (shearPt τ (p.1 - ξ, p.2) z) with hF
  have h1 : ∫ q, f (q.1 + ξ, q.2) (shearPt τ q z) = ∫ q, F (q + (ξ, 0)) := by
    congr 1
    funext q
    have hq : q + (ξ, (0 : Pos)) = (q.1 + ξ, q.2) := Prod.ext rfl (by simp)
    simp only [hF, hq, add_sub_cancel_right]
  rw [h1, integral_add_right_eq_self F (ξ, (0 : Pos))]
  congr 1
  funext q
  simp only [hF]
  rw [shearPt_shift]

/-! ### Gaussian weights -/

theorem sq_rpow_three_half {Y : ℝ} (hY : 0 < Y) : (Y ^ 2) ^ (3 / 2 : ℝ) = Y ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le, ← Real.rpow_natCast]
  norm_num

theorem sq_rpow_half {Y : ℝ} (hY : 0 < Y) : (Y ^ 2) ^ (1 / 2 : ℝ) = Y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le]
  norm_num

theorem gamX_norm_jb (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (q : Pos × Pos) :
    ‖gamX σ τ q‖ * jb q.2 ^ 4 = (6 / σ) * τ ^ (-(3 / 2 : ℝ)) * momI σ τ 1 0 q := by
  obtain ⟨Y, hY, rfl⟩ : ∃ Y : ℝ, 0 < Y ∧ τ = Y ^ 2 :=
    ⟨τ ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hτ _, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num⟩
  have hX := sq_rpow_three_half hY
  have hneg : ((Y ^ 2) : ℝ) ^ (-(3 / 2 : ℝ)) = (Y ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), hX]
  have hg := gam_nonneg σ (Y ^ 2) hσ hτ q
  unfold momI
  rw [hneg, hX]
  simp only [gamX, norm_smul, norm_neg, Real.norm_of_nonneg hg, pow_one, pow_zero, mul_one]
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 6 / (σ * (Y ^ 2) ^ 3))]
  field_simp

/-! ### Translation of the Gaussian in `a` -/

theorem gam_diff_eq (σ τ : ℝ) (ξ a b : Pos) :
    gam σ τ (a + ξ, b) - gam σ τ (a, b)
      = ∫ s in (0:ℝ)..1, inner ℝ (gamX σ τ (a + s • ξ, b)) ξ := by
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => gam σ τ (a + t • ξ, b))
      (inner ℝ (gamX σ τ (a + s • ξ, b)) ξ) s := fun s _ => hasDerivAt_gam_shift σ τ ξ a b s
  have h1 : Continuous (fun s : ℝ => (a + s • ξ, b)) := by fun_prop
  have hc : Continuous (fun s : ℝ => inner ℝ (gamX σ τ (a + s • ξ, b)) ξ) :=
    ((gamX_continuous σ τ).comp h1).inner continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  simp

theorem gam_diff_bound (σ τ : ℝ) (ξ a b : Pos) :
    |gam σ τ (a + ξ, b) - gam σ τ (a, b)|
      ≤ ‖ξ‖ * ∫ s in (0:ℝ)..1, ‖gamX σ τ (a + s • ξ, b)‖ := by
  rw [gam_diff_eq, ← Real.norm_eq_abs]
  have h1 : Continuous (fun s : ℝ => (a + s • ξ, b)) := by fun_prop
  have hc : Continuous (fun s : ℝ => ‖gamX σ τ (a + s • ξ, b)‖) :=
    ((gamX_continuous σ τ).comp h1).norm
  calc ‖∫ s in (0:ℝ)..1, inner ℝ (gamX σ τ (a + s • ξ, b)) ξ‖
      ≤ ∫ s in (0:ℝ)..1, ‖ξ‖ * ‖gamX σ τ (a + s • ξ, b)‖ :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun s _ => by rw [mul_comm]; exact norm_inner_le_norm _ _)
          ((continuous_const.mul hc).intervalIntegrable 0 1)
    _ = ‖ξ‖ * ∫ s in (0:ℝ)..1, ‖gamX σ τ (a + s • ξ, b)‖ :=
        intervalIntegral.integral_const_mul _ _

/-! ### Fubini for the translation average -/

theorem trans_fubini (H : Pos × Pos → ℝ) (hH : Integrable H) (hHm : Measurable H) (ξ : Pos) :
    Integrable (fun q : Pos × Pos => ∫ s in (0:ℝ)..1, H (q.1 + s • ξ, q.2)) ∧
      ∫ q : Pos × Pos, ∫ s in (0:ℝ)..1, H (q.1 + s • ξ, q.2) = ∫ q, H q := by
  have hq : ∀ (s : ℝ) (q : Pos × Pos), q + (s • ξ, (0 : Pos)) = (q.1 + s • ξ, q.2) :=
    fun s q => Prod.ext rfl (by simp)
  have hslice : ∀ s : ℝ, ∫ q : Pos × Pos, H (q.1 + s • ξ, q.2) = ∫ q, H q := fun s => by
    have h := integral_add_right_eq_self (μ := (volume : Measure (Pos × Pos))) H (s • ξ, (0 : Pos))
    simp only [hq] at h
    exact h
  have hsliceN : ∀ s : ℝ, ∫ q : Pos × Pos, ‖H (q.1 + s • ξ, q.2)‖ = ∫ q, ‖H q‖ := fun s => by
    have h := integral_add_right_eq_self (μ := (volume : Measure (Pos × Pos)))
      (fun q => ‖H q‖) (s • ξ, (0 : Pos))
    simp only [hq] at h
    exact h
  have hm : Measurable (fun p : ℝ × (Pos × Pos) => H (p.2.1 + p.1 • ξ, p.2.2)) :=
    hHm.comp (by fun_prop)
  have hint : Integrable (fun p : ℝ × (Pos × Pos) => H (p.2.1 + p.1 • ξ, p.2.2))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
    · have h := hH.comp_add_right (s • ξ, (0 : Pos))
      refine h.congr (Eventually.of_forall fun q => ?_)
      simp only [hq]
    · have h : (fun s : ℝ => ∫ q : Pos × Pos, ‖H (q.1 + s • ξ, q.2)‖) = fun _ => ∫ q, ‖H q‖ := by
        funext s
        exact hsliceN s
      rw [h]
      exact integrable_const _
  refine ⟨?_, ?_⟩
  · refine (hint.integral_prod_right).congr (Eventually.of_forall fun q => ?_)
    simp only [intervalIntegral.integral_of_le zero_le_one]
  · simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_integral_swap (f := fun (s : ℝ) (q : Pos × Pos) => H (q.1 + s • ξ, q.2)) hint]
    simp only [hslice, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]

theorem add_zero_pos_prod (ξ : Pos) (q : Pos × Pos) : q + (ξ, (0 : Pos)) = (q.1 + ξ, q.2) :=
  Prod.ext rfl (by simp)

theorem integrable_H (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) :
    Integrable (fun q : Pos × Pos => ‖gamX σ τ q‖ * jb q.2 ^ 4) := by
  obtain ⟨C, _, hM⟩ := gam_moments σ hσ 1 0
  have e : (fun q : Pos × Pos => ‖gamX σ τ q‖ * jb q.2 ^ 4)
      = fun q => (6 / σ) * τ ^ (-(3 / 2 : ℝ)) * momI σ τ 1 0 q :=
    funext fun q => gamX_norm_jb σ τ hσ hτ.1 q
  rw [e]
  exact (show Integrable (momI σ τ 1 0) (volume : Measure (Pos × Pos)) from (hM τ hτ).1).const_mul _

theorem integrable_gam_jb (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) :
    Integrable (fun q : Pos × Pos => jb q.2 ^ 4 * gam σ τ q) := by
  obtain ⟨C, _, hM⟩ := gam_moments σ hσ 0 0
  refine (show Integrable (momI σ τ 0 0) (volume : Measure (Pos × Pos)) from (hM τ hτ).1).congr (Eventually.of_forall fun q => ?_)
  simp [momI]

theorem integrable_gam_jb_shift (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (ξ : Pos) :
    Integrable (fun q : Pos × Pos => jb q.2 ^ 4 * gam σ τ (q.1 + ξ, q.2)) := by
  have h := (integrable_gam_jb σ hσ hτ).comp_add_right (ξ, (0 : Pos))
  refine h.congr (Eventually.of_forall fun q => ?_)
  simp only [add_zero_pos_prod]

theorem lintegral_ofReal_lt_top_of_jb {k : Pos × Pos → ℝ} (hk0 : ∀ q, 0 ≤ k q)
    (hk : Integrable (fun q => jb q.2 ^ 4 * k q)) :
    ∫⁻ q, ENNReal.ofReal (k q) < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_) hk.lintegral_lt_top
  exact le_mul_of_one_le_left (hk0 q) (one_le_pow₀ (jb_one_le q.2))

/-! ### The a.e. identity on the domain and the scalar estimate (E3) -/

theorem ae_integrable_shear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : Geometry) (τ : ℝ) {k : Pos × Pos → ℝ} (hk : Measurable k)
    (hki : ∫⁻ q, ENNReal.ofReal (k q) < ⊤)
    {Ψ : Pos × Pos → Phase → ℝ} (hΨm : Measurable (fun x : Phase × (Pos × Pos) => Ψ x.2 x.1))
    {g : Phase → F} (hH : Measurable (fun z : Phase => ‖g z‖ₑ))
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z)
    (hgfin : ∫⁻ z in G.domain, ‖g z‖ₑ < ⊤)
    (hΨb : ∀ q z, ‖Ψ q z‖ₑ ≤ ENNReal.ofReal (k q) * ‖g (shearPt τ q z)‖ₑ) :
    ∀ᵐ z ∂(volume.restrict G.domain), Integrable (fun q => Ψ q z) := by
  have hK : Measurable (fun q => ENNReal.ofReal (k q)) := ENNReal.measurable_ofReal.comp hk
  have hper' : ∀ y ∈ G.periods, ∀ z : Phase, ‖g (z.1 + y, z.2)‖ₑ = ‖g z‖ₑ := fun y hy z => by
    rw [hper y hy z]
  have hcore := shear_lintegral_core G τ (p := 1) le_rfl hK hH hper'
  simp only [ENNReal.rpow_one] at hcore
  have hgfin' := hgfin
  have hΦ : ∫⁻ z in G.domain, ∫⁻ q, ENNReal.ofReal (k q) * ‖g (shearPt τ q z)‖ₑ < ⊤ :=
    lt_of_le_of_lt hcore (ENNReal.mul_lt_top hki hgfin')
  have hF : Measurable (fun x : Phase × (Pos × Pos) =>
      ENNReal.ofReal (k x.2) * ‖g (shearPt τ x.2 x.1)‖ₑ) :=
    (hK.comp measurable_snd).mul (hH.comp (measurable_shearPt_pair τ))
  have hae : ∀ᵐ z ∂(volume.restrict G.domain),
      ∫⁻ q, ENNReal.ofReal (k q) * ‖g (shearPt τ q z)‖ₑ < ⊤ :=
    ae_lt_top hF.lintegral_prod_right' hΦ.ne
  filter_upwards [hae] with z hz
  refine ⟨(hΨm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  exact (lintegral_mono fun q => hΨb q z).trans_lt hz

theorem lintegral_lt_top_of_normB (G : Geometry) {h : Phase → ℝ} (hh : Measurable h)
    (hfin : normB G h < ⊤) : ∫⁻ z in G.domain, ‖h z‖ₑ < ⊤ := by
  unfold normB at hfin
  have h1 : eLpNorm h 1 (volume.restrict G.domain) < ⊤ := lt_of_le_of_lt le_self_add hfin
  rwa [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable] at h1

theorem Sfree_eq (σ τ : ℝ) (hτ : 0 < τ) (h : Phase → ℝ) (z : Phase) :
    Sfree σ τ h z = ∫ q, gam σ τ q * h (shearPt τ q z) := by
  unfold Sfree
  simp only [hτ, ↓reduceIte]
  rfl

theorem Sfree_shift (σ τ : ℝ) (hτ : 0 < τ) (ξ : Pos) (h : Phase → ℝ) (z : Phase) :
    Sfree σ τ h (z.1 + ξ, z.2) = ∫ q, gam σ τ (q.1 + ξ, q.2) * h (shearPt τ q z) := by
  rw [Sfree_eq σ τ hτ]
  exact integral_shear_shift τ ξ (fun q z' => gam σ τ q * h z') z

/-- The scalar translation kernel bound: `∫ |κ| ⟨b⟩⁴ ≤ ‖ξ‖ ∫ ‖∇_a Γ‖ ⟨b⟩⁴` for `κ = Γ(·+ξ) - Γ`. -/
theorem trans_L1 (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (ξ : Pos) :
    Integrable (fun q : Pos × Pos => |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4) ∧
    ∫ q : Pos × Pos, |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4
      ≤ ‖ξ‖ * ∫ q : Pos × Pos, ‖gamX σ τ q‖ * jb q.2 ^ 4 := by
  have hτp : 0 < τ := hτ.1
  have hH := integrable_H σ hσ hτ
  have hHm : Measurable (fun q : Pos × Pos => ‖gamX σ τ q‖ * jb q.2 ^ 4) :=
    ((gamX_continuous σ τ).measurable.norm).mul ((measurable_jb.comp measurable_snd).pow_const 4)
  have hF : Integrable (fun q : Pos × Pos =>
      ∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖ * jb q.2 ^ 4) :=
    (trans_fubini (fun q : Pos × Pos => ‖gamX σ τ q‖ * jb q.2 ^ 4) hH hHm ξ).1
  have hfub : ∫ q : Pos × Pos, (∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖ * jb q.2 ^ 4)
      = ∫ q : Pos × Pos, ‖gamX σ τ q‖ * jb q.2 ^ 4 :=
    (trans_fubini (fun q : Pos × Pos => ‖gamX σ τ q‖ * jb q.2 ^ 4) hH hHm ξ).2
  have hbound_int : Integrable (fun q : Pos × Pos =>
      ‖ξ‖ * ∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖ * jb q.2 ^ 4) := hF.const_mul _
  have hpt : ∀ q : Pos × Pos, |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4
      ≤ ‖ξ‖ * ∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖ * jb q.2 ^ 4 := by
    intro q
    have h1 := gam_diff_bound σ τ ξ q.1 q.2
    have h2 : (0:ℝ) ≤ jb q.2 ^ 4 := by positivity
    calc |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4
        ≤ (‖ξ‖ * ∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖) * jb q.2 ^ 4 :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ‖ξ‖ * ∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖ * jb q.2 ^ 4 := by
          rw [intervalIntegral.integral_mul_const]
          ring
  have hκm : Measurable (fun q : Pos × Pos => gam σ τ (q.1 + ξ, q.2) - gam σ τ q) :=
    ((gam_measurable σ τ).comp (by fun_prop)).sub (gam_measurable σ τ)
  have hmeas : Measurable (fun q : Pos × Pos =>
      |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4) :=
    (continuous_abs.measurable.comp hκm).mul ((measurable_jb.comp measurable_snd).pow_const 4)
  refine ⟨Integrable.mono' hbound_int hmeas.aestronglyMeasurable
    (Eventually.of_forall fun q => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hpt q
  · have hnn : ∀ q : Pos × Pos, 0 ≤ |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4 :=
      fun q => mul_nonneg (abs_nonneg _) (pow_nonneg (jb_pos q.2).le 4)
    have hmono : ∫ q : Pos × Pos, |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4
        ≤ ∫ q : Pos × Pos, ‖ξ‖ * ∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖ * jb q.2 ^ 4 :=
      integral_mono_of_nonneg (Eventually.of_forall hnn) hbound_int (Eventually.of_forall hpt)
    calc ∫ q : Pos × Pos, |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4
        ≤ ∫ q : Pos × Pos, ‖ξ‖ * ∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖ * jb q.2 ^ 4 := hmono
      _ = ‖ξ‖ * ∫ q : Pos × Pos, ∫ s in (0:ℝ)..1, ‖gamX σ τ (q.1 + s • ξ, q.2)‖ * jb q.2 ^ 4 := by
          rw [integral_const_mul]
      _ = ‖ξ‖ * ∫ q : Pos × Pos, ‖gamX σ τ q‖ * jb q.2 ^ 4 := by rw [hfub]

/-- **(E3), scalar form.** Translation difference of `S_τ h` in `B`. -/
theorem Sfree_translate_bound (G : Geometry) (σ : ℝ) (hσ : 0 < σ) {C1 : ℝ} (hC1pos : 0 < C1)
    (hC1 : ∀ τ ∈ Ioc (0:ℝ) 1, ∫ q, momI σ τ 1 0 q ≤ C1) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1)
    (ξ : Pos) {h : Phase → ℝ} (hh : Measurable h)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) :
    normB G (fun z => Sfree σ τ h (z.1 + ξ, z.2) - Sfree σ τ h z)
      ≤ ENNReal.ofReal (24 * C1 / σ * ‖ξ‖ * τ ^ (-(3 / 2 : ℝ))) * normB G h := by
  have hτp : 0 < τ := hτ.1
  have hX : 0 < 24 * C1 / σ * τ ^ (-(3 / 2 : ℝ)) := by
    have := Real.rpow_pos_of_pos hτp (-(3 / 2 : ℝ))
    positivity
  by_cases hfin : normB G h < ⊤
  swap
  · have htop : normB G h = ⊤ := top_unique (not_lt.mp hfin)
    rcases eq_or_ne ξ 0 with hξ | hξ
    · subst hξ
      have h0 : (fun z : Phase => Sfree σ τ h (z.1 + 0, z.2) - Sfree σ τ h z) = fun _ => 0 := by
        funext z
        simp
      rw [h0]
      simp [normB]
    · have hXpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hne : ENNReal.ofReal (24 * C1 / σ * ‖ξ‖ * τ ^ (-(3 / 2 : ℝ))) ≠ 0 := by
        rw [ENNReal.ofReal_ne_zero_iff]  -- ofReal x ≠ 0 ↔ 0 < x
        have := hX
        positivity
      rw [htop, ENNReal.mul_top hne]
      exact le_top
  have hfin' : ∫⁻ z in G.domain, ‖h z‖ₑ < ⊤ := lintegral_lt_top_of_normB G hh hfin
  have hL := trans_L1 σ hσ hτ ξ
  have hκm : Measurable (fun q : Pos × Pos => gam σ τ (q.1 + ξ, q.2) - gam σ τ q) :=
    ((gam_measurable σ τ).comp (by fun_prop)).sub (gam_measurable σ τ)
  have hk1m : Measurable (fun q : Pos × Pos => gam σ τ (q.1 + ξ, q.2)) :=
    (gam_measurable σ τ).comp (by fun_prop)
  have hk1 : ∫⁻ q : Pos × Pos, ENNReal.ofReal (gam σ τ (q.1 + ξ, q.2)) < ⊤ :=
    lintegral_ofReal_lt_top_of_jb (fun q => gam_nonneg σ τ hσ hτp _)
      (integrable_gam_jb_shift σ hσ hτ ξ)
  have hk0 : ∫⁻ q : Pos × Pos, ENNReal.ofReal (gam σ τ q) < ⊤ :=
    lintegral_ofReal_lt_top_of_jb (fun q => gam_nonneg σ τ hσ hτp _) (integrable_gam_jb σ hσ hτ)
  have hΨ1m : Measurable (fun x : Phase × (Pos × Pos) =>
      gam σ τ (x.2.1 + ξ, x.2.2) * h (shearPt τ x.2 x.1)) :=
    (hk1m.comp measurable_snd).mul (hh.comp (measurable_shearPt_pair τ))
  have hΨ0m : Measurable (fun x : Phase × (Pos × Pos) => gam σ τ x.2 * h (shearPt τ x.2 x.1)) :=
    ((gam_measurable σ τ).comp measurable_snd).mul (hh.comp (measurable_shearPt_pair τ))
  have hA1 : ∀ᵐ z ∂(volume.restrict G.domain),
      Integrable (fun q : Pos × Pos => gam σ τ (q.1 + ξ, q.2) * h (shearPt τ q z)) :=
    ae_integrable_shear G τ hk1m hk1 hΨ1m hh.eNorm hper hfin'
      (fun q z => by
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (gam_nonneg σ τ hσ hτp _)])
  have hA0 : ∀ᵐ z ∂(volume.restrict G.domain),
      Integrable (fun q : Pos × Pos => gam σ τ q * h (shearPt τ q z)) :=
    ae_integrable_shear G τ (gam_measurable σ τ) hk0 hΨ0m hh.eNorm hper hfin'
      (fun q z => by
        rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (gam_nonneg σ τ hσ hτp _)])
  have hae : ∀ᵐ z ∂(volume.restrict G.domain),
      Sfree σ τ h (z.1 + ξ, z.2) - Sfree σ τ h z
        = shearOp τ (fun q => gam σ τ (q.1 + ξ, q.2) - gam σ τ q) h z := by
    filter_upwards [hA1, hA0] with z h1 h0
    rw [Sfree_shift σ τ hτp ξ h z, Sfree_eq σ τ hτp h z, ← integral_sub h1 h0]
    unfold shearOp
    congr 1
    funext q
    simp only [sub_mul]
  have hnorm : normB G (fun z => Sfree σ τ h (z.1 + ξ, z.2) - Sfree σ τ h z)
      = normB G (shearOp τ (fun q => gam σ τ (q.1 + ξ, q.2) - gam σ τ q) h) := by
    unfold normB
    congr 1
    · exact eLpNorm_congr_ae hae
    · exact eLpNorm_congr_ae (hae.mono fun z hz => by simp only [hz])
  have hshear := shearOp_normB_le G τ (κ := fun q => gam σ τ (q.1 + ξ, q.2) - gam σ τ q)
    hκm hL.1 hh hper
  -- the constant
  have hHeq : ∫ q, ‖gamX σ τ q‖ * jb q.2 ^ 4 = (6 / σ) * τ ^ (-(3 / 2 : ℝ)) * ∫ q, momI σ τ 1 0 q := by
    rw [← integral_const_mul]
    congr 1
    funext q
    exact gamX_norm_jb σ τ hσ hτp q
  have hIb : ∫ q, |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4
      ≤ ‖ξ‖ * ((6 / σ) * τ ^ (-(3 / 2 : ℝ)) * C1) := by
    have hpos : 0 ≤ (6 / σ) * τ ^ (-(3 / 2 : ℝ)) := by
      have := Real.rpow_pos_of_pos hτp (-(3 / 2 : ℝ))
      positivity
    calc ∫ q, |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4
        ≤ ‖ξ‖ * ∫ q, ‖gamX σ τ q‖ * jb q.2 ^ 4 := hL.2
      _ = ‖ξ‖ * ((6 / σ) * τ ^ (-(3 / 2 : ℝ)) * ∫ q, momI σ τ 1 0 q) := by rw [hHeq]
      _ ≤ ‖ξ‖ * ((6 / σ) * τ ^ (-(3 / 2 : ℝ)) * C1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC1 τ hτ) hpos) (norm_nonneg ξ)
  calc normB G (fun z => Sfree σ τ h (z.1 + ξ, z.2) - Sfree σ τ h z)
      = normB G (shearOp τ (fun q => gam σ τ (q.1 + ξ, q.2) - gam σ τ q) h) := hnorm
    _ ≤ 4 * ENNReal.ofReal (∫ q, |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4) * normB G h :=
        hshear
    _ = ENNReal.ofReal (4 * ∫ q, |gam σ τ (q.1 + ξ, q.2) - gam σ τ q| * jb q.2 ^ 4) * normB G h := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (24 * C1 / σ * ‖ξ‖ * τ ^ (-(3 / 2 : ℝ))) * normB G h := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have e : 24 * C1 / σ * ‖ξ‖ * τ ^ (-(3 / 2 : ℝ))
            = 4 * (‖ξ‖ * ((6 / σ) * τ ^ (-(3 / 2 : ℝ)) * C1)) := by ring
        rw [e]
        linarith


/-! ### The vector kernel `gamD` as `-(Γ) • W` -/

/-- The vector field `W(x, b) = (3/(στ²)) (x - τb/2) + (1/(2στ)) b`, so that `gamD σ τ (x, b) = -Γ • W`. -/
noncomputable def Wv (σ τ : ℝ) (x b : Pos) : Pos :=
  (3 / (σ * τ ^ 2)) • (x - (τ / 2) • b) + (1 / (2 * σ * τ)) • b

theorem gamD_eq_Wv (σ τ : ℝ) (q : Pos × Pos) : gamD σ τ q = -(gam σ τ q) • Wv σ τ q.1 q.2 := rfl

theorem hasDerivAt_Wv_shift (σ τ : ℝ) (ξ a b : Pos) (s : ℝ) :
    HasDerivAt (fun t : ℝ => Wv σ τ (a + t • ξ) b) ((3 / (σ * τ ^ 2)) • ξ) s := by
  have hx : HasDerivAt (fun t : ℝ => a + t • ξ) ξ s := by
    simpa using ((hasDerivAt_id' s).smul_const ξ).const_add a
  have h1 := (hx.sub_const ((τ / 2) • b)).const_smul (3 / (σ * τ ^ 2))
  have h2 := h1.add_const ((1 / (2 * σ * τ)) • b)
  unfold Wv
  exact h2

theorem hasDerivAt_gamD_shift (σ τ : ℝ) (ξ a b : Pos) (s : ℝ) :
    HasDerivAt (fun t : ℝ => gamD σ τ (a + t • ξ, b))
      ((-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b
        + (-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ)) s := by
  have h := ((hasDerivAt_gam_shift σ τ ξ a b s).neg).smul (hasDerivAt_Wv_shift σ τ ξ a b s)
  exact h.congr_deriv (add_comm _ _)

/-- The majorant of `‖∂_t gamD‖` along the translation: `Gfun = ‖∇_aΓ‖(α‖u‖ + β‖b‖) + α Γ`. -/
noncomputable def Gfun (σ τ : ℝ) (q : Pos × Pos) : ℝ :=
  ‖gamX σ τ q‖ * ((3 / (σ * τ ^ 2)) * ‖q.1 - (τ / 2) • q.2‖ + (1 / (2 * σ * τ)) * ‖q.2‖)
    + (3 / (σ * τ ^ 2)) * gam σ τ q

theorem norm_deriv_le (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (ξ a b : Pos) (s : ℝ) :
    ‖(-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b
        + (-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ)‖
      ≤ ‖ξ‖ * Gfun σ τ (a + s • ξ, b) := by
  have hα : 0 ≤ 3 / (σ * τ ^ 2) := by positivity
  have hβ : 0 ≤ 1 / (2 * σ * τ) := by positivity
  have hg := gam_nonneg σ τ hσ hτ (a + s • ξ, b)
  have hW : ‖Wv σ τ (a + s • ξ) b‖ ≤ (3 / (σ * τ ^ 2)) * ‖(a + s • ξ, b).1 - (τ / 2) • (a + s • ξ, b).2‖
      + (1 / (2 * σ * τ)) * ‖(a + s • ξ, b).2‖ := by
    unfold Wv
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  have h1 : ‖(-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b‖
      ≤ ‖gamX σ τ (a + s • ξ, b)‖ * ‖ξ‖ * ‖Wv σ τ (a + s • ξ) b‖ := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs]
    have := abs_real_inner_le_norm (gamX σ τ (a + s • ξ, b)) ξ
    have hW0 := norm_nonneg (Wv σ τ (a + s • ξ) b)
    calc |inner ℝ (gamX σ τ (a + s • ξ, b)) ξ| * ‖Wv σ τ (a + s • ξ) b‖
        ≤ (‖gamX σ τ (a + s • ξ, b)‖ * ‖ξ‖) * ‖Wv σ τ (a + s • ξ) b‖ :=
          mul_le_mul_of_nonneg_right this hW0
      _ = _ := by ring
  have h2 : ‖(-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ)‖
      = (3 / (σ * τ ^ 2)) * ‖ξ‖ * gam σ τ (a + s • ξ, b) := by
    rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg hg, Real.norm_of_nonneg hα]
    ring
  calc ‖(-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b
        + (-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ)‖
      ≤ ‖(-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b‖
        + ‖(-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ)‖ := norm_add_le _ _
    _ ≤ ‖gamX σ τ (a + s • ξ, b)‖ * ‖ξ‖ * ((3 / (σ * τ ^ 2)) * ‖(a + s • ξ, b).1 - (τ / 2) • (a + s • ξ, b).2‖
      + (1 / (2 * σ * τ)) * ‖(a + s • ξ, b).2‖) + (3 / (σ * τ ^ 2)) * ‖ξ‖ * gam σ τ (a + s • ξ, b) := by
        rw [h2]
        have hX := norm_nonneg (gamX σ τ (a + s • ξ, b))
        have := mul_le_mul_of_nonneg_left hW (mul_nonneg hX (norm_nonneg ξ))
        linarith
    _ = ‖ξ‖ * Gfun σ τ (a + s • ξ, b) := by
        unfold Gfun
        ring

theorem gamX_norm_eq (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (q : Pos × Pos) :
    ‖gamX σ τ q‖ = gam σ τ q * (6 / (σ * τ ^ 3)) * ‖q.1 - (τ / 2) • q.2‖ := by
  unfold gamX
  rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (gam_nonneg σ τ hσ hτ q),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 6 / (σ * τ ^ 3))]
  ring

theorem gamD_norm_le (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (q : Pos × Pos) :
    ‖gamD σ τ q‖ ≤ gam σ τ q * ((3 / (σ * τ ^ 2)) * ‖q.1 - (τ / 2) • q.2‖
      + (1 / (2 * σ * τ)) * ‖q.2‖) := by
  rw [gamD_eq_Wv, norm_smul, norm_neg, Real.norm_of_nonneg (gam_nonneg σ τ hσ hτ q)]
  refine mul_le_mul_of_nonneg_left ?_ (gam_nonneg σ τ hσ hτ q)
  unfold Wv
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 3 / (σ * τ ^ 2)),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * σ * τ))]

/-- Gfun·⟨b⟩⁴ is a combination of the moment integrands, with the `τ`-powers made explicit. -/
theorem Gfun_jb (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) (q : Pos × Pos) :
    Gfun σ τ q * jb q.2 ^ 4 = (τ ^ 2)⁻¹ * (18 / σ ^ 2 * momI σ τ 2 0 q
      + 3 / σ ^ 2 * momI σ τ 1 1 q + 3 / σ * momI σ τ 0 0 q) := by
  obtain ⟨Y, hY, rfl⟩ : ∃ Y : ℝ, 0 < Y ∧ τ = Y ^ 2 :=
    ⟨τ ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hτ _, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num⟩
  have hX := sq_rpow_three_half hY
  have hYh := sq_rpow_half hY
  unfold Gfun momI
  rw [gamX_norm_eq σ (Y ^ 2) hσ hτ, hX, hYh]
  have hYne : Y ≠ 0 := hY.ne'
  have hσne : σ ≠ 0 := hσ.ne'
  field_simp
  ring

theorem Gfun_continuous (σ τ : ℝ) : Continuous (Gfun σ τ) := by
  unfold Gfun
  have h1 := gamX_continuous σ τ
  have h2 := gam_continuous σ τ
  have h3 : Continuous (fun q : Pos × Pos => q.1 - (τ / 2) • q.2) := by fun_prop
  exact (h1.norm.mul ((continuous_const.mul (h3.norm)).add (continuous_const.mul continuous_snd.norm))).add
    (continuous_const.mul h2)

/-- The translation difference of `gamD` along `ξ` in the `a`-variable, pointwise in `(a, b)`. -/
theorem gamD_diff_bound (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (ξ a b : Pos) :
    ‖gamD σ τ (a + ξ, b) - gamD σ τ (a, b)‖
      ≤ ‖ξ‖ * ∫ s in (0:ℝ)..1, Gfun σ τ (a + s • ξ, b) := by
  have h1 : Continuous (fun s : ℝ => (a + s • ξ, b)) := by fun_prop
  have hc1 : Continuous (fun s : ℝ => gam σ τ (a + s • ξ, b)) := (gam_continuous σ τ).comp h1
  have hc2 : Continuous (fun s : ℝ => gamX σ τ (a + s • ξ, b)) := (gamX_continuous σ τ).comp h1
  have hc3 : Continuous (fun s : ℝ => Wv σ τ (a + s • ξ) b) := by
    unfold Wv; fun_prop
  have hin : Continuous (fun s : ℝ => inner ℝ (gamX σ τ (a + s • ξ, b)) ξ) :=
    hc2.inner continuous_const
  have hD : Continuous (fun s : ℝ => (-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b
        + (-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ)) :=
    Continuous.add (hin.neg.smul hc3) ((hc1.neg).smul continuous_const)
  have hFTC : gamD σ τ (a + ξ, b) - gamD σ τ (a, b)
      = ∫ s in (0:ℝ)..1, (-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b
        + (-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ) := by
    have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => gamD σ τ (a + t • ξ, b))
        ((-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b
          + (-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ)) s :=
      fun s _ => hasDerivAt_gamD_shift σ τ ξ a b s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hD.intervalIntegrable 0 1)]
    simp
  have hGc : Continuous (fun s : ℝ => ‖ξ‖ * Gfun σ τ (a + s • ξ, b)) :=
    continuous_const.mul ((Gfun_continuous σ τ).comp h1)
  rw [hFTC]
  calc ‖∫ s in (0:ℝ)..1, (-(inner ℝ (gamX σ τ (a + s • ξ, b)) ξ)) • Wv σ τ (a + s • ξ) b
        + (-(gam σ τ (a + s • ξ, b))) • ((3 / (σ * τ ^ 2)) • ξ)‖
      ≤ ∫ s in (0:ℝ)..1, ‖ξ‖ * Gfun σ τ (a + s • ξ, b) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun s _ => norm_deriv_le σ τ hσ hτ ξ a b s)
          (hGc.intervalIntegrable 0 1)
    _ = ‖ξ‖ * ∫ s in (0:ℝ)..1, Gfun σ τ (a + s • ξ, b) := intervalIntegral.integral_const_mul _ _

theorem integrable_Gfun_jb (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) :
    Integrable (fun q : Pos × Pos => Gfun σ τ q * jb q.2 ^ 4) := by
  obtain ⟨_, _, h20⟩ := gam_moments σ hσ 2 0
  obtain ⟨_, _, h11⟩ := gam_moments σ hσ 1 1
  obtain ⟨_, _, h00⟩ := gam_moments σ hσ 0 0
  have i20 : Integrable (momI σ τ 2 0) (volume : Measure (Pos × Pos)) := (h20 τ hτ).1
  have i11 : Integrable (momI σ τ 1 1) (volume : Measure (Pos × Pos)) := (h11 τ hτ).1
  have i00 : Integrable (momI σ τ 0 0) (volume : Measure (Pos × Pos)) := (h00 τ hτ).1
  have e : (fun q : Pos × Pos => Gfun σ τ q * jb q.2 ^ 4)
      = fun q => (τ ^ 2)⁻¹ * (18 / σ ^ 2 * momI σ τ 2 0 q
          + 3 / σ ^ 2 * momI σ τ 1 1 q + 3 / σ * momI σ τ 0 0 q) :=
    funext fun q => Gfun_jb σ hσ hτ.1 q
  rw [e]
  exact (((i20.const_mul _).add (i11.const_mul _)).add (i00.const_mul _)).const_mul _

theorem int_Gfun_le (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) {C20 C11 C00 : ℝ}
    (h20 : ∫ q, momI σ τ 2 0 q ≤ C20) (h11 : ∫ q, momI σ τ 1 1 q ≤ C11)
    (h00 : ∫ q, momI σ τ 0 0 q ≤ C00) :
    ∫ q : Pos × Pos, Gfun σ τ q * jb q.2 ^ 4
      ≤ (τ ^ 2)⁻¹ * (18 / σ ^ 2 * C20 + 3 / σ ^ 2 * C11 + 3 / σ * C00) := by
  have hτp : 0 < τ := hτ.1
  have i20 : Integrable (momI σ τ 2 0) (volume : Measure (Pos × Pos)) :=
    ((gam_moments σ hσ 2 0).choose_spec.2 τ hτ).1
  have i11 : Integrable (momI σ τ 1 1) (volume : Measure (Pos × Pos)) :=
    ((gam_moments σ hσ 1 1).choose_spec.2 τ hτ).1
  have i00 : Integrable (momI σ τ 0 0) (volume : Measure (Pos × Pos)) :=
    ((gam_moments σ hσ 0 0).choose_spec.2 τ hτ).1
  have e1 : ∫ q : Pos × Pos, Gfun σ τ q * jb q.2 ^ 4
      = (τ ^ 2)⁻¹ * ∫ q : Pos × Pos, (18 / σ ^ 2 * momI σ τ 2 0 q
          + 3 / σ ^ 2 * momI σ τ 1 1 q + 3 / σ * momI σ τ 0 0 q) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q => Gfun_jb σ hσ hτp q)
  have j1 : Integrable (fun q : Pos × Pos => 18 / σ ^ 2 * momI σ τ 2 0 q
      + 3 / σ ^ 2 * momI σ τ 1 1 q) (volume : Measure (Pos × Pos)) :=
    (i20.const_mul _).add (i11.const_mul _)
  have j2 : Integrable (fun q : Pos × Pos => 18 / σ ^ 2 * momI σ τ 2 0 q)
      (volume : Measure (Pos × Pos)) := i20.const_mul _
  have j3 : Integrable (fun q : Pos × Pos => 3 / σ ^ 2 * momI σ τ 1 1 q)
      (volume : Measure (Pos × Pos)) := i11.const_mul _
  have j4 : Integrable (fun q : Pos × Pos => 3 / σ * momI σ τ 0 0 q)
      (volume : Measure (Pos × Pos)) := i00.const_mul _
  have e2 : ∫ q : Pos × Pos, (18 / σ ^ 2 * momI σ τ 2 0 q
          + 3 / σ ^ 2 * momI σ τ 1 1 q + 3 / σ * momI σ τ 0 0 q)
      = 18 / σ ^ 2 * (∫ q, momI σ τ 2 0 q) + 3 / σ ^ 2 * (∫ q, momI σ τ 1 1 q)
          + 3 / σ * (∫ q, momI σ τ 0 0 q) := by
    rw [integral_add j1 j4, integral_add j2 j3, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [e1, e2]
  have a1 := mul_le_mul_of_nonneg_left h20 (by positivity : (0:ℝ) ≤ 18 / σ ^ 2)
  have a2 := mul_le_mul_of_nonneg_left h11 (by positivity : (0:ℝ) ≤ 3 / σ ^ 2)
  have a3 := mul_le_mul_of_nonneg_left h00 (by positivity : (0:ℝ) ≤ 3 / σ)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem lintegral_lt_top_of_normB_vec (G : Geometry) {g : Phase → Pos} (hg : Measurable g)
    (hfin : normB G g < ⊤) : ∫⁻ z in G.domain, ‖g z‖ₑ < ⊤ := by
  unfold normB at hfin
  have h1 : eLpNorm g 1 (volume.restrict G.domain) < ⊤ := lt_of_le_of_lt le_self_add hfin
  rwa [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable] at h1

theorem rpow_neg_two {τ : ℝ} (hτ : 0 < τ) : τ ^ (-(2 : ℝ)) = (τ ^ 2)⁻¹ := by
  rw [Real.rpow_neg hτ.le, Real.rpow_two]

theorem integrable_gamD_jb (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) :
    Integrable (fun q : Pos × Pos => jb q.2 ^ 4 * ‖gamD σ τ q‖) := by
  have hτp : 0 < τ := hτ.1
  obtain ⟨_, _, h10⟩ := gam_moments σ hσ 1 0
  obtain ⟨_, _, h01⟩ := gam_moments σ hσ 0 1
  have i10 : Integrable (momI σ τ 1 0) (volume : Measure (Pos × Pos)) := (h10 τ hτ).1
  have i01 : Integrable (momI σ τ 0 1) (volume : Measure (Pos × Pos)) := (h01 τ hτ).1
  have hX : 0 < τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hτp _
  have hY : 0 < τ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτp _
  have hg : Integrable (fun q : Pos × Pos =>
      (3 / (σ * τ ^ 2)) * τ ^ (3 / 2 : ℝ) * momI σ τ 1 0 q
        + (1 / (2 * σ * τ)) * τ ^ (1 / 2 : ℝ) * momI σ τ 0 1 q)
      (volume : Measure (Pos × Pos)) :=
    (i10.const_mul _).add (i01.const_mul _)
  have hmeas : AEStronglyMeasurable (fun q : Pos × Pos => jb q.2 ^ 4 * ‖gamD σ τ q‖)
      (volume : Measure (Pos × Pos)) :=
    (((measurable_jb.comp measurable_snd).pow_const 4).mul
      (gamD_measurable σ τ).norm).aestronglyMeasurable
  refine Integrable.mono' hg hmeas (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (jb_pos q.2).le 4) (norm_nonneg _))]
  have h1 : jb q.2 ^ 4 * ‖gamD σ τ q‖ ≤ jb q.2 ^ 4 * (gam σ τ q * ((3 / (σ * τ ^ 2)) * ‖q.1 - (τ / 2) • q.2‖
      + (1 / (2 * σ * τ)) * ‖q.2‖)) :=
    mul_le_mul_of_nonneg_left (gamD_norm_le σ τ hσ hτp q) (pow_nonneg (jb_pos q.2).le 4)
  refine h1.trans (le_of_eq ?_)
  unfold momI
  field_simp

theorem integrable_gamD_jb_shift (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (ξ : Pos) :
    Integrable (fun q : Pos × Pos => jb q.2 ^ 4 * ‖gamD σ τ (q.1 + ξ, q.2)‖) := by
  have h := (integrable_gamD_jb σ hσ hτ).comp_add_right (ξ, (0 : Pos))
  refine h.congr (Eventually.of_forall fun q => ?_)
  simp only [add_zero_pos_prod]

/-- The vector translation kernel bound: `∫ ‖κ‖ ⟨b⟩⁴ ≤ ‖ξ‖ ∫ Gfun ⟨b⟩⁴` for `κ = gamD(·+ξ) - gamD`. -/
theorem trans_L1_vec (σ : ℝ) (hσ : 0 < σ) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (ξ : Pos) :
    Integrable (fun q : Pos × Pos => ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4) ∧
    ∫ q : Pos × Pos, ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4
      ≤ ‖ξ‖ * ∫ q : Pos × Pos, Gfun σ τ q * jb q.2 ^ 4 := by
  have hτp : 0 < τ := hτ.1
  have hH := integrable_Gfun_jb σ hσ hτ
  have hHm : Measurable (fun q : Pos × Pos => Gfun σ τ q * jb q.2 ^ 4) :=
    ((Gfun_continuous σ τ).measurable).mul ((measurable_jb.comp measurable_snd).pow_const 4)
  have hF : Integrable (fun q : Pos × Pos =>
      ∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2) * jb q.2 ^ 4) :=
    (trans_fubini (fun q : Pos × Pos => Gfun σ τ q * jb q.2 ^ 4) hH hHm ξ).1
  have hfub : ∫ q : Pos × Pos, (∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2) * jb q.2 ^ 4)
      = ∫ q : Pos × Pos, Gfun σ τ q * jb q.2 ^ 4 :=
    (trans_fubini (fun q : Pos × Pos => Gfun σ τ q * jb q.2 ^ 4) hH hHm ξ).2
  have hbound_int : Integrable (fun q : Pos × Pos =>
      ‖ξ‖ * ∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2) * jb q.2 ^ 4) := hF.const_mul _
  have hpt : ∀ q : Pos × Pos, ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4
      ≤ ‖ξ‖ * ∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2) * jb q.2 ^ 4 := by
    intro q
    have h1 := gamD_diff_bound σ τ hσ hτp ξ q.1 q.2
    have h2 : (0:ℝ) ≤ jb q.2 ^ 4 := by positivity
    calc ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4
        ≤ (‖ξ‖ * ∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2)) * jb q.2 ^ 4 :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ‖ξ‖ * ∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2) * jb q.2 ^ 4 := by
          rw [intervalIntegral.integral_mul_const]
          ring
  have hκm : Measurable (fun q : Pos × Pos => gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q) :=
    ((gamD_measurable σ τ).comp (by fun_prop)).sub (gamD_measurable σ τ)
  have hmeas : Measurable (fun q : Pos × Pos =>
      ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4) :=
    (hκm.norm).mul ((measurable_jb.comp measurable_snd).pow_const 4)
  refine ⟨Integrable.mono' hbound_int hmeas.aestronglyMeasurable
    (Eventually.of_forall fun q => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hpt q
  · have hnn : ∀ q : Pos × Pos, 0 ≤ ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4 :=
      fun q => mul_nonneg (norm_nonneg _) (pow_nonneg (jb_pos q.2).le 4)
    have hmono : ∫ q : Pos × Pos, ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4
        ≤ ∫ q : Pos × Pos, ‖ξ‖ * ∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2) * jb q.2 ^ 4 :=
      integral_mono_of_nonneg (Eventually.of_forall hnn) hbound_int (Eventually.of_forall hpt)
    calc ∫ q : Pos × Pos, ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4
        ≤ ∫ q : Pos × Pos, ‖ξ‖ * ∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2) * jb q.2 ^ 4 := hmono
      _ = ‖ξ‖ * ∫ q : Pos × Pos, ∫ s in (0:ℝ)..1, Gfun σ τ (q.1 + s • ξ, q.2) * jb q.2 ^ 4 := by
          rw [integral_const_mul]
      _ = ‖ξ‖ * ∫ q : Pos × Pos, Gfun σ τ q * jb q.2 ^ 4 := by rw [hfub]

theorem SdivV_shift (σ τ : ℝ) (ξ : Pos) (g : Phase → Pos) (z : Phase) :
    SdivV σ τ g (z.1 + ξ, z.2) = ∫ q : Pos × Pos, inner ℝ (gamD σ τ (q.1 + ξ, q.2)) (g (shearPt τ q z)) := by
  unfold SdivV shearOpD
  exact integral_shear_shift τ ξ (fun q z' => inner ℝ (gamD σ τ q) (g z')) z

theorem SdivV_eq (σ τ : ℝ) (g : Phase → Pos) (z : Phase) :
    SdivV σ τ g z = ∫ q : Pos × Pos, inner ℝ (gamD σ τ q) (g (shearPt τ q z)) := rfl

theorem enorm_inner_le (a b : Pos) : ‖inner ℝ a b‖ₑ ≤ ENNReal.ofReal ‖a‖ * ‖b‖ₑ := by
  calc ‖inner ℝ a b‖ₑ = ENNReal.ofReal |inner ℝ a b| := Real.eNorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal (‖a‖ * ‖b‖) := ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
    _ = ENNReal.ofReal ‖a‖ * ‖b‖ₑ := by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm b]

/-- **(E4)** Translation difference of `S_τ ∇_v·g` in `B`, scalar constant `C4` for `∫ Gfun ⟨b⟩⁴ ≤ C4 τ^{-2}`. -/
theorem SdivV_translate_bound (G : Geometry) (σ : ℝ) (hσ : 0 < σ) {C4 : ℝ} (hC4pos : 0 < C4)
    (hC4 : ∀ τ ∈ Ioc (0:ℝ) 1, ∫ q : Pos × Pos, Gfun σ τ q * jb q.2 ^ 4 ≤ C4 * (τ ^ 2)⁻¹)
    {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (ξ : Pos) {g : Phase → Pos} (hg : Measurable g)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    normB G (fun z => SdivV σ τ g (z.1 + ξ, z.2) - SdivV σ τ g z)
      ≤ ENNReal.ofReal (4 * (C4 * ‖ξ‖ * τ ^ (-(2 : ℝ)))) * normB G g := by
  have hτp : 0 < τ := hτ.1
  rw [rpow_neg_two hτp]
  by_cases hfin : normB G g < ⊤
  swap
  · have htop : normB G g = ⊤ := top_unique (not_lt.mp hfin)
    rcases eq_or_ne ξ 0 with hξ | hξ
    · subst hξ
      have h0 : (fun z : Phase => SdivV σ τ g (z.1 + 0, z.2) - SdivV σ τ g z) = fun _ => 0 := by
        funext z
        simp
      rw [h0]
      simp [normB]
    · have hXpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hpos : 0 < 4 * (C4 * ‖ξ‖ * (τ ^ 2)⁻¹) := by positivity
      have hne : ENNReal.ofReal (4 * (C4 * ‖ξ‖ * (τ ^ 2)⁻¹)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hpos).ne'
      rw [htop, ENNReal.mul_top hne]
      exact le_top
  have hfin' : ∫⁻ z in G.domain, ‖g z‖ₑ < ⊤ := lintegral_lt_top_of_normB_vec G hg hfin
  have hL := trans_L1_vec σ hσ hτ ξ
  have hk1 : Measurable (fun q : Pos × Pos => gamD σ τ (q.1 + ξ, q.2)) :=
    (gamD_measurable σ τ).comp (by fun_prop)
  have hκm : Measurable (fun q : Pos × Pos => gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q) :=
    hk1.sub (gamD_measurable σ τ)
  have hk1n : Measurable (fun q : Pos × Pos => ‖gamD σ τ (q.1 + ξ, q.2)‖) := hk1.norm
  have hkI1 : ∫⁻ q : Pos × Pos, ENNReal.ofReal ‖gamD σ τ (q.1 + ξ, q.2)‖ < ⊤ :=
    lintegral_ofReal_lt_top_of_jb (fun q => norm_nonneg _) (integrable_gamD_jb_shift σ hσ hτ ξ)
  have hkI0 : ∫⁻ q : Pos × Pos, ENNReal.ofReal ‖gamD σ τ q‖ < ⊤ :=
    lintegral_ofReal_lt_top_of_jb (fun q => norm_nonneg _) (integrable_gamD_jb σ hσ hτ)
  have hΨ1m : Measurable (fun x : Phase × (Pos × Pos) =>
      inner ℝ (gamD σ τ (x.2.1 + ξ, x.2.2)) (g (shearPt τ x.2 x.1))) :=
    Continuous.measurable2 continuous_inner (hk1.comp measurable_snd)
      (hg.comp (measurable_shearPt_pair τ))
  have hΨ0m : Measurable (fun x : Phase × (Pos × Pos) =>
      inner ℝ (gamD σ τ x.2) (g (shearPt τ x.2 x.1))) :=
    Continuous.measurable2 continuous_inner ((gamD_measurable σ τ).comp measurable_snd)
      (hg.comp (measurable_shearPt_pair τ))
  have A1 := ae_integrable_shear G τ hk1n hkI1 hΨ1m hg.eNorm hper hfin'
    (fun q z => enorm_inner_le _ _)
  have A0 := ae_integrable_shear G τ (gamD_measurable σ τ).norm hkI0 hΨ0m hg.eNorm hper hfin'
    (fun q z => enorm_inner_le _ _)
  have hae : ∀ᵐ z ∂(volume.restrict G.domain),
      SdivV σ τ g (z.1 + ξ, z.2) - SdivV σ τ g z
        = shearOpD τ (fun q => gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q) g z := by
    filter_upwards [A1, A0] with z h1 h0
    rw [SdivV_shift σ τ ξ g z, SdivV_eq σ τ g z, ← integral_sub h1 h0]
    unfold shearOpD
    congr 1
    funext q
    simp only [inner_sub_left]
  have hnorm : normB G (fun z => SdivV σ τ g (z.1 + ξ, z.2) - SdivV σ τ g z)
      = normB G (shearOpD τ (fun q => gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q) g) := by
    unfold normB
    congr 1
    · exact eLpNorm_congr_ae hae
    · exact eLpNorm_congr_ae (hae.mono fun z hz => by simp only [hz])
  have hshear := shearOpD_normB_le G τ (κ := fun q => gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q)
    hκm hL.1 hg hper
  have hint_bd : 4 * ∫ q : Pos × Pos, ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4
      ≤ 4 * (C4 * ‖ξ‖ * (τ ^ 2)⁻¹) := by
    calc 4 * ∫ q : Pos × Pos, ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4
        ≤ 4 * (‖ξ‖ * ∫ q : Pos × Pos, Gfun σ τ q * jb q.2 ^ 4) :=
          mul_le_mul_of_nonneg_left hL.2 (by norm_num)
      _ ≤ 4 * (‖ξ‖ * (C4 * (τ ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC4 τ hτ) (norm_nonneg ξ))
            (by norm_num)
      _ = 4 * (C4 * ‖ξ‖ * (τ ^ 2)⁻¹) := by ring
  calc normB G (fun z => SdivV σ τ g (z.1 + ξ, z.2) - SdivV σ τ g z)
      = normB G (shearOpD τ (fun q => gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q) g) := hnorm
    _ ≤ 4 * ENNReal.ofReal (∫ q : Pos × Pos, ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4)
          * normB G g := hshear
    _ = ENNReal.ofReal (4 * ∫ q : Pos × Pos, ‖gamD σ τ (q.1 + ξ, q.2) - gamD σ τ q‖ * jb q.2 ^ 4)
          * normB G g := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (4 * (C4 * ‖ξ‖ * (τ ^ 2)⁻¹)) * normB G g :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hint_bd) le_rfl

/-- **(E3), (E4) and the estimates `S_estimates`** (blueprint G5): one constant for the four bounds. -/
theorem S_estimates (G : Geometry) (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
    (∀ h : Phase → ℝ, Measurable h → (∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) →
      normB G (Sfree σ τ h) ≤ ENNReal.ofReal C * normB G h) ∧
    (∀ g : Phase → Pos, Measurable g → (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (SdivV σ τ g) ≤ ENNReal.ofReal (C * τ ^ (-(1 / 2 : ℝ))) * normB G g) ∧
    (∀ (h : Phase → ℝ) (ξ : Pos), Measurable h → (∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) →
      normB G (fun z => Sfree σ τ h (z.1 + ξ, z.2) - Sfree σ τ h z)
        ≤ ENNReal.ofReal (C * ‖ξ‖ * τ ^ (-(3 / 2 : ℝ))) * normB G h) ∧
    (∀ (g : Phase → Pos) (ξ : Pos), Measurable g → (∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) →
      normB G (fun z => SdivV σ τ g (z.1 + ξ, z.2) - SdivV σ τ g z)
        ≤ ENNReal.ofReal (C * ‖ξ‖ * τ ^ (-(2 : ℝ))) * normB G g) := by
  obtain ⟨C1, hC1, hE1⟩ := Sfree_normB_le G σ hσ
  obtain ⟨C2, hC2, hE2⟩ := SdivV_normB_le G σ hσ
  obtain ⟨M1, hM1, hM1b⟩ := gam_moments σ hσ 1 0
  obtain ⟨M20, hM20, h20⟩ := gam_moments σ hσ 2 0
  obtain ⟨M11, hM11, h11⟩ := gam_moments σ hσ 1 1
  obtain ⟨M00, hM00, h00⟩ := gam_moments σ hσ 0 0
  set A := M20 + 1 with hA
  set B := M11 + 1 with hB
  set D := M00 + 1 with hD
  set K3 := 24 * (M1 + 1) / σ with hK3
  set C4 := 18 / σ ^ 2 * A + 3 / σ ^ 2 * B + 3 / σ * D with hC4def
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  have hC4pos : 0 < C4 := by
    have : 0 < 18 / σ ^ 2 := by positivity
    have : 0 < 3 / σ ^ 2 := by positivity
    have : 0 < 3 / σ := by positivity
    rw [hC4def]
    positivity
  have hK3pos : 0 ≤ K3 := by
    rw [hK3]
    have : 0 < M1 + 1 := by linarith
    positivity
  have hC4bd : ∀ τ ∈ Ioc (0:ℝ) 1, ∫ q : Pos × Pos, Gfun σ τ q * jb q.2 ^ 4 ≤ C4 * (τ ^ 2)⁻¹ := by
    intro τ hτ
    have := int_Gfun_le σ hσ hτ (C20 := A) (C11 := B) (C00 := D)
      (((h20 τ hτ).2).trans (by linarith))
      (((h11 τ hτ).2).trans (by linarith))
      (((h00 τ hτ).2).trans (by linarith))
    rw [hC4def, mul_comm]
    exact this
  set C := C1 + C2 + K3 + 4 * C4 with hCdef
  have hCnn : 0 ≤ C := by
    have : 0 ≤ 4 * C4 := by linarith
    rw [hCdef]
    linarith
  refine ⟨C, hCnn, fun τ hτ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h hh hper
    refine (hE1 τ hτ h hh hper).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    rw [hCdef]; linarith
  · intro g hg hper
    refine (hE2 τ hτ g hg hper).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith)
      (Real.rpow_nonneg hτ.1.le _)
  · intro h ξ hh hper
    refine (Sfree_translate_bound G σ hσ (C1 := M1 + 1) (by linarith)
      (fun τ hτ => ((hM1b τ hτ).2).trans (by linarith)) hτ ξ hh hper).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hX : 0 ≤ ‖ξ‖ * τ ^ (-(3 / 2 : ℝ)) := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hτ.1.le _)
    have hK : K3 ≤ C := by rw [hCdef]; linarith
    have e1 : 24 * (M1 + 1) / σ * ‖ξ‖ * τ ^ (-(3 / 2 : ℝ)) = K3 * (‖ξ‖ * τ ^ (-(3 / 2 : ℝ))) := by
      rw [hK3]; ring
    have e2 : C * ‖ξ‖ * τ ^ (-(3 / 2 : ℝ)) = C * (‖ξ‖ * τ ^ (-(3 / 2 : ℝ))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hK hX
  · intro g ξ hg hper
    refine (SdivV_translate_bound G σ hσ hC4pos hC4bd hτ ξ hg hper).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hX : 0 ≤ ‖ξ‖ * τ ^ (-(2 : ℝ)) := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hτ.1.le _)
    have hK : 4 * C4 ≤ C := by rw [hCdef]; linarith
    have e1 : 4 * (C4 * ‖ξ‖ * τ ^ (-(2 : ℝ))) = (4 * C4) * (‖ξ‖ * τ ^ (-(2 : ℝ))) := by ring
    have e2 : C * ‖ξ‖ * τ ^ (-(2 : ℝ)) = C * (‖ξ‖ * τ ^ (-(2 : ℝ))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hK hX

end VPFPChaos
