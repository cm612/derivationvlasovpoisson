module

public import ChaosF.Final.Proofs.SgaRM
public import ChaosF.Section3.Proofs.LnE1b

/-! # Job A-R: pathwise bounds for the remainder `R_t` (prefix `sga_`)

* `sga_w`, `sga_W`, `sga_I`: the Gaussian-exponential weight and its integrals (depend on `c` only).
* `sga_v2_int`, `sga_w_int`: integrability of the weight.
* `sga_mom`: `|int g f_t| <= C W` for `|g| <= (1+|v|)^2`.
* `sga_L_bd`: `|L_f phi_u| <= a + K |v|` on `[0,T]`.
* `sga_force`: `|F_i| <= 3 N^2` (force cap); `sga_vel`: `|V_i(u)| <= |V_i(0)| + 3 N^2 u`.
* `sga_fl_bd`, `sga_pathwise`: `|R_t(Z)| <= A0 + B0 * S(Z)`, `S(Z) = N^{-1} sum |V_i(0)|`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The weight `e^{-c|x|} (1+|v|)^2 e^{-c|v|}` on `Phase`. -/
noncomputable def sga_w (c : ℝ) (z : Phase) : ℝ :=
  Real.exp (-(c * ‖z.1‖)) * ((1 + ‖z.2‖) ^ 2 * Real.exp (-(c * ‖z.2‖)))

/-- `W_c = int sga_w`. -/
noncomputable def sga_W (c : ℝ) : ℝ := ∫ z : Phase, sga_w c z

/-- `I_c = int e^{-c|v|} dv`. -/
noncomputable def sga_I (c : ℝ) : ℝ := ∫ v : Pos, Real.exp (-(c * ‖v‖))

/-- The constant of `sga_L_bd`. -/
noncomputable def sga_aL (K C c : ℝ) : ℝ := K + C * K + (K * C * sga_I c) * (4 * Real.pi + sga_I c)

theorem sga_v2_bd {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 2 * Real.exp (-(c * x)) ≤ (2 + 16 / c ^ 2) * Real.exp (-((c / 2) * x)) := by
  set y := (c / 2) * x with hy_def
  have hy : 0 ≤ y := by positivity
  set E := Real.exp y with hE_def
  have hq : 1 + y + y ^ 2 / 2 ≤ E := Real.quadratic_le_exp_of_nonneg hy
  have h1E : 1 ≤ E := Real.one_le_exp hy
  have hsq : y ^ 2 / 2 ≤ E := by linarith
  have hx2 : x ^ 2 * c ^ 2 ≤ 8 * E := by
    have e : y ^ 2 / 2 = x ^ 2 * c ^ 2 / 8 := by rw [hy_def]; ring
    linarith
  have hmain : (1 + x) ^ 2 * c ^ 2 ≤ (2 * c ^ 2 + 16) * E := by
    nlinarith [sq_nonneg (x - 1), sq_nonneg c, sq_nonneg x]
  have hA : (1 + x) ^ 2 ≤ (2 + 16 / c ^ 2) * E := by
    have hc2 : (0 : ℝ) < c ^ 2 := by positivity
    have e : (2 + 16 / c ^ 2) * E = (2 * c ^ 2 + 16) * E / c ^ 2 := by field_simp
    rw [e, le_div_iff₀ hc2]
    exact hmain
  have hEE : E * Real.exp (-y) = 1 := by
    rw [← Real.exp_add]; simp
  have hsplit : Real.exp (-(c * x)) = Real.exp (-y) * Real.exp (-y) := by
    rw [← Real.exp_add, hy_def]; ring_nf
  rw [hsplit]
  have hnn : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have hA' : (1 + x) ^ 2 * Real.exp (-y) * Real.exp (-y) ≤ (2 + 16 / c ^ 2) * E * Real.exp (-y) * Real.exp (-y) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hnn) hnn
  calc (1 + x) ^ 2 * (Real.exp (-y) * Real.exp (-y)) = (1 + x) ^ 2 * Real.exp (-y) * Real.exp (-y) := by ring
    _ ≤ (2 + 16 / c ^ 2) * E * Real.exp (-y) * Real.exp (-y) := hA'
    _ = (2 + 16 / c ^ 2) * (E * Real.exp (-y)) * Real.exp (-y) := by ring
    _ = (2 + 16 / c ^ 2) * Real.exp (-y) := by rw [hEE, mul_one]
    _ = (2 + 16 / c ^ 2) * Real.exp (-((c / 2) * x)) := by rw [hy_def]

theorem sga_v2_int {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Pos => (1 + ‖v‖) ^ 2 * Real.exp (-(c * ‖v‖))) := by
  have hI : Integrable (fun v : Pos => Real.exp (-((c / 2) * ‖v‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm (by positivity)
  refine Integrable.mono' (hI.const_mul (2 + 16 / c ^ 2)) ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact (by fun_prop : Continuous fun v : Pos => (1 + ‖v‖) ^ 2 * Real.exp (-(c * ‖v‖))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact sga_v2_bd hc (norm_nonneg v)

theorem sga_w_int {c : ℝ} (hc : 0 < c) : Integrable (sga_w c) := by
  have hE : Integrable (fun x : Pos => Real.exp (-(c * ‖x‖))) := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  show Integrable (fun z : Phase => Real.exp (-(c * ‖z.1‖)) * ((1 + ‖z.2‖) ^ 2 * Real.exp (-(c * ‖z.2‖)))) volume
  rw [Measure.volume_eq_prod]
  exact hE.mul_prod (sga_v2_int hc)

theorem sga_I_nonneg (c : ℝ) : 0 ≤ sga_I c :=
  integral_nonneg fun v => (Real.exp_pos _).le

/-- The moment bound: `|int g f_t| <= C W_c` for a measurable `g` with `|g| <= (1+|v|)^2`. -/
theorem sga_mom {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (g : Phase → ℝ) (hg : Measurable g) (hgb : ∀ z : Phase, |g z| ≤ (1 + ‖z.2‖) ^ 2) :
    Integrable (fun z => g z * f t z) ∧ ‖∫ z, g z * f t z‖ ≤ C * sga_W c := by
  have hc : 0 < c := hf.c_pos
  have hbi : Integrable (fun z => C * sga_w c z) := (sga_w_int hc).const_mul C
  have hpt : ∀ z : Phase, ‖g z * f t z‖ ≤ C * sga_w c z := by
    intro z
    have h1 := wcb_rho_pt hf ht z
    rw [norm_mul, Real.norm_eq_abs]
    have h2 : |g z| ≤ (1 + ‖z.2‖) ^ 2 := hgb z
    calc |g z| * ‖f t z‖ ≤ (1 + ‖z.2‖) ^ 2 * (C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖)))) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = C * sga_w c z := by unfold sga_w; ring
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hbi ((hg.mul ((wc2b_cd hf ht).continuous.measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    exact hpt z
  · have := norm_integral_le_of_norm_le (μ := (volume : Measure Phase)) (f := fun z => g z * f t z) hbi
      (Filter.Eventually.of_forall hpt)
    rw [MeasureTheory.integral_const_mul] at this
    exact this.trans_eq (by rw [sga_W])

/-- `L_f phi_u` on `[0,T]` is bounded by `a + K |v|`. -/
theorem sga_L_bd {ζ : ℝ → ℝ} {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) {u : ℝ} (hu : u ∈ Icc 0 T) (z : Phase) :
    |linearisedGenerator f φ u z| ≤ sga_aL K C c + K * ‖z.2‖ := by
  have hw : u ∈ paddedWindow T pad := sga_win_mem hT hpad u hu
  have h1 : |timeTransport φ u z| ≤ K + K * ‖z.2‖ := by
    have := hφ.D0_bound u hw z
    linarith [this, show K * (1 + ‖z.2‖) = K + K * ‖z.2‖ by ring]
  have h2 : |inner ℝ (E f u z.1) (velocityGrad φ u z)| ≤ C * K := by
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul (wrm_E_bound hf hw z.1) (wcb_vel_bound hφ hw z) (norm_nonneg _) hf.C_pos.le
  have h3 : |kernelConvolution (testCurrent f φ (win_cl T u)) z.1| ≤
      (K * C * sga_I c) * (4 * Real.pi + sga_I c) := by
    have := win_KJ_bound hf hφ hT hpad u z.1
    exact this
  unfold linearisedGenerator
  have e1 := abs_sub (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z))
    (kernelConvolution (testCurrent f φ u) z.1)
  have e2 := abs_add_le (timeTransport φ u z) (inner ℝ (E f u z.1) (velocityGrad φ u z))
  have h3' : |kernelConvolution (testCurrent f φ u) z.1| ≤ (K * C * sga_I c) * (4 * Real.pi + sga_I c) := by
    rw [← win_cl_eq hu]; exact h3
  unfold sga_aL
  linarith

/-- The force cap: `|F_i| <= 3 N^2` (for `N >= 2`). -/
theorem sga_force {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 2 ≤ N) (Z : Config N)
    (i : Fin N) : ‖newtonForce ζ β Z i‖ ≤ 3 * (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  set ε := coreRadius β N with hε_def
  have hε : 0 < ε := Real.rpow_pos_of_pos hN0 _
  have hcore : ∀ x : Pos, ‖coreForce ζ ε x‖ ≤ 3 * ε ^ (-2 : ℝ) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [coreForce, if_true, norm_zero]
      positivity
    · have hxne : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      unfold coreForce
      rw [if_neg hx, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxne, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le _)]
      have hr : 0 < ‖x‖ / ε := div_pos (norm_pos_iff.2 hx) hε
      have hg := ChaosF.Proofs.e_profile_le hζ hr
      have hpos : 0 ≤ ε ^ (-2 : ℝ) := Real.rpow_nonneg hε.le _
      calc ε ^ (-2 : ℝ) * |coreProfile ζ (‖x‖ / ε)| ≤ ε ^ (-2 : ℝ) * 3 :=
            mul_le_mul_of_nonneg_left hg hpos
        _ = 3 * ε ^ (-2 : ℝ) := by ring
  have hsum : ‖∑ j ∈ Finset.univ.erase i, coreForce ζ ε ((Z i).1 - (Z j).1)‖ ≤ (N : ℝ) * (3 * ε ^ (-2 : ℝ)) := by
    calc _ ≤ ∑ j ∈ Finset.univ.erase i, ‖coreForce ζ ε ((Z i).1 - (Z j).1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, 3 * ε ^ (-2 : ℝ) := Finset.sum_le_sum fun j _ => hcore _
      _ = ((Finset.univ.erase i).card : ℝ) * (3 * ε ^ (-2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (3 * ε ^ (-2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by have := Real.rpow_nonneg hε.le (-2 : ℝ); positivity)
          have h1 : (Finset.univ.erase i).card ≤ (Finset.univ : Finset (Fin N)).card :=
            Finset.card_erase_le
          rw [Finset.card_univ, Fintype.card_fin] at h1
          exact_mod_cast h1
  have hpow : ε ^ (-2 : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [hε_def, coreRadius, ← Real.rpow_mul hN0.le]
    have hexp : (-β) * (-2) ≤ (2 : ℝ) := by linarith [hβ.2]
    calc (N : ℝ) ^ ((-β) * (-2)) ≤ (N : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = (N : ℝ) ^ 2 := by rw [Real.rpow_two]
  unfold newtonForce CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  have hcancel : (N : ℝ)⁻¹ * ((N : ℝ) * (3 * ε ^ (-2 : ℝ))) = 3 * ε ^ (-2 : ℝ) := by
    field_simp
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, coreForce ζ (coreRadius β N) ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (3 * ε ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 3 * ε ^ (-2 : ℝ) := hcancel
    _ ≤ 3 * (N : ℝ) ^ 2 := by linarith [hpow]

/-- The velocity along the flow: `|V_i(u)| <= |V_i(0)| + 3 N^2 u` for `u >= 0`. -/
theorem sga_vel {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 2 ≤ N) (Z : Config N)
    {u : ℝ} (hu : 0 ≤ u) (i : Fin N) :
    ‖(particleFlow ζ β u Z i).2‖ ≤ ‖(Z i).2‖ + 3 * (N : ℝ) ^ 2 * u := by
  by_cases hZ : Z ∈ goodInitial ζ β
  · obtain ⟨hγ0, hdist, hder⟩ := Classical.choose_spec hZ
    have hflow : particleFlow ζ β u Z = Classical.choose hZ u := by
      unfold particleFlow; rw [dif_pos hZ]
    have hd : ∀ s, HasDerivAt (fun s => (Classical.choose hZ s i).2) (newtonForce ζ β (Classical.choose hZ s) i) s := by
      intro s
      have h1 : HasDerivAt (fun s => Classical.choose hZ s i) (newtonField ζ β (Classical.choose hZ s) i) s :=
        (ContinuousLinearMap.proj i : Config N →L[ℝ] Phase).hasFDerivAt.comp_hasDerivAt s (hder s)
      exact (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s h1
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => (Classical.choose hZ s i).2)
      (f' := fun s => newtonForce ζ β (Classical.choose hZ s) i) (a := 0) (b := u) (C := 3 * (N : ℝ) ^ 2)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => sga_force hζ hβ hN _ i) u ⟨hu, le_rfl⟩
    have hb' : ‖(Classical.choose hZ u i).2 - (Classical.choose hZ 0 i).2‖ ≤ 3 * (N : ℝ) ^ 2 * (u - 0) := hb
    have hγ0i : (Classical.choose hZ 0 i).2 = (Z i).2 := by rw [hγ0]
    rw [hflow]
    have := norm_sub_norm_le ((Classical.choose hZ u i).2) ((Classical.choose hZ 0 i).2)
    rw [hγ0i] at this hb'
    linarith
  · have hflow : particleFlow ζ β u Z = Z := by unfold particleFlow; rw [dif_neg hZ]
    rw [hflow]
    have : 0 ≤ 3 * (N : ℝ) ^ 2 * u := by positivity
    linarith

/-- The fluctuation pairing along the flow on `[0,T]`: `|<nu_u, L phi_u>(Z(u))| <= 2a + K C W + K S(Z) + 3K N^2 T`. -/
theorem sga_fl_bd {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {T pad C₀ c₀ K : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad)
    {N : ℕ} (hN : 2 ≤ N) (Z : Config N) {u : ℝ} (hu : u ∈ Icc 0 T) :
    |fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)| ≤
      2 * sga_aL K C₀ c₀ + K * (C₀ * sga_W c₀) + K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) + 3 * K * (N : ℝ) ^ 2 * T := by
  have hw : u ∈ paddedWindow T pad := sga_win_mem hT hpad u hu
  have hK : 0 ≤ K := hφ.K_pos.le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set a := sga_aL K C₀ c₀ with ha_def
  have hLb := sga_L_bd (ζ := ζ) hf hφ hT hpad hu
  have hsum_bd : |(N : ℝ)⁻¹ * ∑ i, linearisedGenerator f φ u (particleFlow ζ β u Z i)| ≤
      a + K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) + 3 * K * (N : ℝ) ^ 2 * T := by
    have hpt : ∀ i, |linearisedGenerator f φ u (particleFlow ζ β u Z i)| ≤
        a + K * (‖(Z i).2‖ + 3 * (N : ℝ) ^ 2 * T) := by
      intro i
      have h1 := hLb (particleFlow ζ β u Z i)
      have h2 := sga_vel hζ hβ hN Z hu.1 i
      have h3 : ‖(particleFlow ζ β u Z i).2‖ ≤ ‖(Z i).2‖ + 3 * (N : ℝ) ^ 2 * T := by
        have : 3 * (N : ℝ) ^ 2 * u ≤ 3 * (N : ℝ) ^ 2 * T :=
          mul_le_mul_of_nonneg_left hu.2 (by positivity)
        linarith
      have h4 : K * ‖(particleFlow ζ β u Z i).2‖ ≤ K * (‖(Z i).2‖ + 3 * (N : ℝ) ^ 2 * T) :=
        mul_le_mul_of_nonneg_left h3 hK
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    calc (N : ℝ)⁻¹ * |∑ i, linearisedGenerator f φ u (particleFlow ζ β u Z i)|
        ≤ (N : ℝ)⁻¹ * ∑ i, |linearisedGenerator f φ u (particleFlow ζ β u Z i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ i, (a + K * (‖(Z i).2‖ + 3 * (N : ℝ) ^ 2 * T)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (by positivity)
      _ = a + K * ((N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖) + 3 * K * (N : ℝ) ^ 2 * T := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          field_simp
          ring
  have hint_bd : ‖∫ z, linearisedGenerator f φ u z * f u z‖ ≤ a + K * (C₀ * sga_W c₀) := by
    have hmom := sga_mom hf hw (fun z : Phase => ‖z.2‖) (by fun_prop)
      (fun z => by
        rw [abs_of_nonneg (norm_nonneg _)]
        nlinarith [norm_nonneg z.2])
    have hP : ∫ z : Phase, f u z = 1 := (hf.probability u hw).2
    have hI1 : Integrable (fun z : Phase => a * f u z) :=
      (hf.probability u hw).1.const_mul a
    have hI2 : Integrable (fun z : Phase => K * (‖z.2‖ * f u z)) := hmom.1.const_mul K
    have hG_int : Integrable (fun z : Phase => a * f u z + K * (‖z.2‖ * f u z)) := hI1.add hI2
    have hpt : ∀ z : Phase, ‖linearisedGenerator f φ u z * f u z‖ ≤ a * f u z + K * (‖z.2‖ * f u z) := by
      intro z
      have hfz : 0 ≤ f u z := (hf.positive u hw z).le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfz]
      have h5 : |linearisedGenerator f φ u z| * f u z ≤ (a + K * ‖z.2‖) * f u z :=
        mul_le_mul_of_nonneg_right (hLb z) hfz
      linarith [h5, show (a + K * ‖z.2‖) * f u z = a * f u z + K * (‖z.2‖ * f u z) by ring]
    have hle := norm_integral_le_of_norm_le hG_int (Filter.Eventually.of_forall hpt)
    have hsA := MeasureTheory.integral_add (μ := (volume : Measure Phase)) hI1 hI2
    have hsB := MeasureTheory.integral_const_mul (μ := (volume : Measure Phase)) a (fun z : Phase => f u z)
    have hsC := MeasureTheory.integral_const_mul (μ := (volume : Measure Phase)) K (fun z : Phase => ‖z.2‖ * f u z)
    have hm3 : ∫ z : Phase, ‖z.2‖ * f u z ≤ C₀ * sga_W c₀ := le_trans (Real.le_norm_self _) hmom.2
    have hK' : K * ∫ z : Phase, ‖z.2‖ * f u z ≤ K * (C₀ * sga_W c₀) := mul_le_mul_of_nonneg_left hm3 hK
    have ha1 : a * ∫ z, f u z = a := by rw [hP, mul_one]
    linarith [hle, hsA, hsB, hsC, hK', ha1]
  have e := abs_sub ((N : ℝ)⁻¹ * ∑ i, linearisedGenerator f φ u (particleFlow ζ β u Z i))
    (∫ z, linearisedGenerator f φ u z * f u z)
  have hc1 : |∫ z, linearisedGenerator f φ u z * f u z| ≤ a + K * (C₀ * sga_W c₀) := by
    rw [← Real.norm_eq_abs]; exact hint_bd
  unfold fluctuationPairing
  linarith [e, hsum_bd, hc1]

end ChaosF
