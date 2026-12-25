module

public import ChaosF.Final.Proofs.FluxF7L1

/-! # Part F, flux correction (F7), second half: the sup bound and the proof of `flx_F7`.

`B_t <= sup_y int rho_N(x) |K(y-x)| dx * int |rho_N - rho_t|`, with the sup bound from the excess
truncation (F6) and the kernel splitting bound, and the L^1 bound from Pinsker (`flx_L1`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal
lemma flx_norm_comm (x y : Pos) :
    ‖CoulombCutoff.coulombKernel 1 (x - y)‖ = ‖CoulombCutoff.coulombKernel 1 (y - x)‖ := by
  rw [flx_kernel_norm, flx_kernel_norm, norm_sub_rev]

/-- Sup bound of the kernel against the first-marginal density: `sup_y int rho_N(x) |K(y-x)| dx <= C (1+p)`. -/
lemma flx_sup_pt (ζ : ℝ → ℝ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f)
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) {C6 Cr : ℝ} (hC6 : 0 ≤ C6) (hCr : 0 ≤ Cr)
    [IsFiniteMeasure (firstMarginal (N := N) ζ β f t (by omega))]
    (hex : ∫⁻ x in {x : Pos | 2 * flx_rhot f t x < flx_rhoN ζ β f N hN t x}, flx_rhoN ζ β f N hN t x ≤
      ENNReal.ofReal (C6 * likelihoodScale N / N))
    (hb6 : ∀ᵐ x ∂(volume : Measure Pos), flx_rhoN ζ β f N hN t x ≤
      ENNReal.ofReal (C6 * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N)))
    (hrt1 : ∫ x, ∫ v, f t (x, v) = 1) (hrt_le : ∀ x, ∫ v, f t (x, v) ≤ Cr) (y : Pos) :
    ∫⁻ x, flx_rhoN ζ β f N hN t x * ENNReal.ofReal ‖CoulombCutoff.coulombKernel 1 (y - x)‖ ≤
      ENNReal.ofReal ((2 * (3 * volume.real (ball (0 : Pos) 1) * Cr + 1) +
        (3 * volume.real (ball (0 : Pos) 1) + 1) * C6) * (1 + likelihoodScale N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hp : 0 ≤ likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hV : 0 ≤ volume.real (ball (0 : Pos) 1) := ENNReal.toReal_nonneg
  have hs1 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hNr
  have hspos : 0 < Real.sqrt N := by linarith
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hρtop : ∀ᵐ x ∂(volume : Measure Pos), flx_rhoN ζ β f N hN t x < ⊤ :=
    Measure.rnDeriv_lt_top _ _
  have hρr_int : Integrable (fun x => (flx_rhoN ζ β f N hN t x).toReal) :=
    Measure.integrable_toReal_rnDeriv
  set p := likelihoodScale N with hp_def
  set Ma := C6 * (1 + Real.sqrt N * p) with hMa_def
  have hMa0 : 0 ≤ Ma := mul_nonneg hC6 (by positivity)
  have hρb : ∀ᵐ x ∂(volume : Measure Pos), (flx_rhoN ζ β f N hN t x).toReal ≤ Ma := by
    filter_upwards [hb6] with x hx
    rw [hMa_def, ← (show (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt N from (Real.sqrt_eq_rpow _).symm)]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC6 (by positivity)) hx
  have hS := flx_S_meas ζ β hf hN ht
  set S := {x : Pos | 2 * flx_rhot f t x < flx_rhoN ζ β f N hN t x} with hSdef
  set a0 : Pos → ℝ := fun x => (S.indicator (flx_rhoN ζ β f N hN t) x).toReal with ha0_def
  set a' : Pos → ℝ := fun x => min (a0 x) Ma with ha'_def
  have ha0m : Measurable a0 :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_rnDeriv _ _).indicator hS)
  have ha'm : Measurable a' := ha0m.min measurable_const
  have ha0nn : ∀ x, 0 ≤ a0 x := fun x => ENNReal.toReal_nonneg
  have ha'nn : ∀ x, 0 ≤ a' x := fun x => le_min (ha0nn x) hMa0
  have ha'le : ∀ x, a' x ≤ Ma := fun x => min_le_right _ _
  have ha0_le : ∀ᵐ x ∂(volume : Measure Pos), a0 x ≤ (flx_rhoN ζ β f N hN t x).toReal := by
    filter_upwards [hρtop] with x hx
    exact ENNReal.toReal_mono hx.ne (Set.indicator_le_self S _ x)
  have ha0_int : Integrable a0 := by
    refine Integrable.mono' hρr_int ha0m.aestronglyMeasurable ?_
    filter_upwards [ha0_le] with x hx
    rw [Real.norm_of_nonneg (ha0nn x)]; exact hx
  have ha'_int : Integrable a' := by
    refine Integrable.mono' hρr_int ha'm.aestronglyMeasurable ?_
    filter_upwards [ha0_le] with x hx
    rw [Real.norm_of_nonneg (ha'nn x)]; exact (min_le_left _ _).trans hx
  have hrt_int := flx_rt_int hf ht
  have hrt_nn : ∀ x, 0 ≤ ∫ v, f t (x, v) := fun x => (flx_rt_pos hf ht x).le
  -- the excess mass
  have hia0 : ∫ x, a0 x ≤ C6 * p / N := by
    have h1 : ENNReal.ofReal (∫ x, a0 x) = ∫⁻ x, ENNReal.ofReal (a0 x) :=
      ofReal_integral_eq_lintegral_ofReal ha0_int (ae_of_all _ ha0nn)
    have h2 : ∫⁻ x, ENNReal.ofReal (a0 x) = ∫⁻ x in S, flx_rhoN ζ β f N hN t x := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr_ae
      filter_upwards [hρtop] with x hx
      simp only [a0]
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hx.ne (Set.indicator_le_self S _ x))
    have h3 : ENNReal.ofReal (∫ x, a0 x) ≤ ENNReal.ofReal (C6 * p / N) := by
      rw [h1, h2]; exact hex
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg hC6 hp) hN0.le)).1 h3
  have hia' : ∫ x, a' x ≤ C6 * p / N :=
    le_trans (integral_mono ha'_int ha0_int (fun x => min_le_left _ _)) hia0
  -- pointwise decomposition `rho_N <= 2 rho_t + a'` almost everywhere
  have hdecomp : ∀ᵐ x ∂(volume : Measure Pos),
      (flx_rhoN ζ β f N hN t x).toReal ≤ 2 * (∫ v, f t (x, v)) + a' x := by
    filter_upwards [hρtop, ha0_le, hρb] with x hx h1 h2
    have hmin : a' x = a0 x := min_eq_left (h1.trans h2)
    rw [hmin]
    by_cases hxS : x ∈ S
    · have hval : a0 x = (flx_rhoN ζ β f N hN t x).toReal := by
        simp only [a0]; rw [Set.indicator_of_mem hxS]
      rw [hval]; linarith [hrt_nn x]
    · have hle : flx_rhoN ζ β f N hN t x ≤ 2 * flx_rhot f t x := by
        simp only [hSdef, Set.mem_setOf_eq, not_lt] at hxS; exact hxS
      have hfin : 2 * flx_rhot f t x ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
      have hrt2 := ENNReal.toReal_mono hfin hle
      have hrtv : (flx_rhot f t x).toReal = ∫ v, f t (x, v) := by
        unfold flx_rhot; exact ENNReal.toReal_ofReal (hrt_nn x)
      rw [ENNReal.toReal_mul, hrtv] at hrt2
      norm_num at hrt2
      linarith [ha0nn x]
  -- the kernel integrals
  have hK1 : ∫ x, ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (∫ v, f t (x, v)) ≤
      Cr * (3 * volume.real (ball (0 : Pos) 1) * 1) + (1 : ℝ)⁻¹ ^ 2 * ∫ x, ∫ v, f t (x, v) :=
    flx_kernel_split 1 Cr one_pos (fun x => ∫ v, f t (x, v)) hrt_nn hrt_le hrt_int y
  rw [hrt1] at hK1
  have hK2 : ∫ x, ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * a' x ≤
      Ma * (3 * volume.real (ball (0 : Pos) 1) * (Real.sqrt N)⁻¹) + ((Real.sqrt N)⁻¹)⁻¹ ^ 2 * ∫ x, a' x :=
    flx_kernel_split (Real.sqrt N)⁻¹ Ma (inv_pos.2 hspos) a' ha'nn ha'le ha'_int y
  rw [inv_inv, show Real.sqrt N ^ 2 = N from Real.sq_sqrt hN0.le] at hK2
  -- the main real estimate
  have hI1 := flx_kint y (fun x => ∫ v, f t (x, v)) hrt_nn hrt_int Cr (ae_of_all _ hrt_le)
  have hI2 := flx_kint y a' ha'nn ha'_int Ma (ae_of_all _ ha'le)
  have hIR := flx_kint y (fun x => (flx_rhoN ζ β f N hN t x).toReal)
    (fun x => ENNReal.toReal_nonneg) hρr_int Ma hρb
  have hJ : Integrable (fun x => 2 * (‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (∫ v, f t (x, v))) +
      ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * a' x) :=
    (hI1.const_mul 2).add hI2
  have hpt : ∀ᵐ x ∂(volume : Measure Pos),
      ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (flx_rhoN ζ β f N hN t x).toReal ≤
        2 * (‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (∫ v, f t (x, v))) +
        ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * a' x := by
    filter_upwards [hdecomp] with x hx
    calc ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (flx_rhoN ζ β f N hN t x).toReal
        ≤ ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (2 * (∫ v, f t (x, v)) + a' x) :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = 2 * (‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (∫ v, f t (x, v))) +
          ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * a' x := by ring
  have hsplit := integral_add (hI1.const_mul 2) hI2
  have hsc : ∫ x, 2 * (‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (∫ v, f t (x, v))) =
      2 * ∫ x, ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (∫ v, f t (x, v)) :=
    integral_const_mul _ _
  have hR1 := integral_mono_ae hIR hJ hpt
  rw [hsplit, hsc] at hR1
  have h1' : (1 : ℝ)⁻¹ ^ 2 * 1 = 1 := by norm_num
  rw [h1'] at hK1
  have hR : ∫ x, ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (flx_rhoN ζ β f N hN t x).toReal ≤
      2 * (Cr * (3 * volume.real (ball (0 : Pos) 1) * 1) + 1) +
        (Ma * (3 * volume.real (ball (0 : Pos) 1) * (Real.sqrt N)⁻¹) + N * ∫ x, a' x) := by
    linarith [hR1, hK1, hK2]
  -- the constants
  have hsinv : Real.sqrt N * (Real.sqrt N)⁻¹ = 1 := mul_inv_cancel₀ hspos.ne'
  have hA1 : Ma * (3 * volume.real (ball (0 : Pos) 1) * (Real.sqrt N)⁻¹) ≤
      3 * volume.real (ball (0 : Pos) 1) * C6 * (1 + p) := by
    have e : Ma * (3 * volume.real (ball (0 : Pos) 1) * (Real.sqrt N)⁻¹) =
        3 * volume.real (ball (0 : Pos) 1) * C6 * ((Real.sqrt N)⁻¹ + p) := by
      rw [hMa_def]; linear_combination (3 * volume.real (ball (0 : Pos) 1) * C6 * p) * hsinv
    have hinv1 : (Real.sqrt N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA2 : (N : ℝ) * ∫ x, a' x ≤ C6 * p := by
    have e2 : (N : ℝ) * (C6 * p / N) = C6 * p := by field_simp
    calc (N : ℝ) * ∫ x, a' x ≤ (N : ℝ) * (C6 * p / N) := mul_le_mul_of_nonneg_left hia' hN0.le
      _ = C6 * p := e2
  have hfinal : 2 * (Cr * (3 * volume.real (ball (0 : Pos) 1) * 1) + 1) +
      (Ma * (3 * volume.real (ball (0 : Pos) 1) * (Real.sqrt N)⁻¹) + N * ∫ x, a' x) ≤
      (2 * (3 * volume.real (ball (0 : Pos) 1) * Cr + 1) +
        (3 * volume.real (ball (0 : Pos) 1) + 1) * C6) * (1 + p) := by
    nlinarith [mul_nonneg (mul_nonneg hV hC6) hp, mul_nonneg hC6 hp, mul_nonneg hV hCr,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (3 * volume.real (ball (0 : Pos) 1) * Cr + 1)) hp,
      mul_nonneg hV hC6]
  -- back to the lintegral
  have e1 : ∀ᵐ x ∂(volume : Measure Pos),
      flx_rhoN ζ β f N hN t x * ENNReal.ofReal ‖CoulombCutoff.coulombKernel 1 (y - x)‖ =
        ENNReal.ofReal (‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (flx_rhoN ζ β f N hN t x).toReal) := by
    filter_upwards [hρtop] with x hx
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_toReal hx.ne, mul_comm]
  have hIRnn : ∀ x, 0 ≤ ‖CoulombCutoff.coulombKernel 1 (y - x)‖ * (flx_rhoN ζ β f N hN t x).toReal :=
    fun x => mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  calc ∫⁻ x, flx_rhoN ζ β f N hN t x * ENNReal.ofReal ‖CoulombCutoff.coulombKernel 1 (y - x)‖
      = ∫⁻ x, ENNReal.ofReal (‖CoulombCutoff.coulombKernel 1 (y - x)‖ *
          (flx_rhoN ζ β f N hN t x).toReal) := lintegral_congr_ae e1
    _ = ENNReal.ofReal (∫ x, ‖CoulombCutoff.coulombKernel 1 (y - x)‖ *
          (flx_rhoN ζ β f N hN t x).toReal) :=
        (ofReal_integral_eq_lintegral_ofReal hIR (ae_of_all _ hIRnn)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hR.trans hfinal)

lemma flx_toReal_le_of {g : Pos → ENNReal} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᵐ x ∂(volume : Measure Pos), g x ≤ ENNReal.ofReal K) :
    ∀ᵐ x ∂(volume : Measure Pos), (g x).toReal ≤ K :=
  h.mono fun x hx => ENNReal.toReal_le_of_le_ofReal hK hx

/-- Bound of `flx_B` by the sup bound and the L1 distance of the densities. -/
lemma flx_B_le_sup (ζ : ℝ → ℝ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    [IsFiniteMeasure (firstMarginal (N := N) ζ β f t (by omega))]
    (hPac : (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst ≪ volume)
    {Mρ Cr Sb : ℝ} (hSb : 0 ≤ Sb)
    (hρb : ∀ᵐ y ∂(volume : Measure Pos), (flx_rhoN ζ β f N hN t y).toReal ≤ Mρ)
    (hrt : ∀ y, (∫ v, f t (y, v)) ≤ Cr) (hrt0 : ∀ y, 0 ≤ ∫ v, f t (y, v))
    (hsup : ∀ y : Pos, ∫⁻ x, flx_rhoN ζ β f N hN t x *
      ENNReal.ofReal ‖CoulombCutoff.coulombKernel 1 (y - x)‖ ≤ ENNReal.ofReal Sb) :
    flx_B ζ β f N hN t ≤
      ENNReal.ofReal (Sb * ∫ y, |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) := by
  have hρi : Integrable (fun y => (flx_rhoN ζ β f N hN t y).toReal) :=
    Measure.integrable_toReal_rnDeriv
  have hrti := flx_rt_int hf ht
  have hδi : Integrable (fun y => (flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)) :=
    hρi.sub hrti
  have hδa : Integrable (fun y => |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) :=
    hδi.abs
  have hrtm : Measurable (fun y : Pos => ∫ v, f t (y, v)) := by
    have e : (fun y : Pos => ∫ v, f t (y, v)) = fun y => (flx_rhot f t y).toReal := by
      funext y; unfold flx_rhot; rw [ENNReal.toReal_ofReal (hrt0 y)]
    rw [e]; exact ENNReal.measurable_toReal.comp (flx_meas_rhot hf ht)
  have hρmeas : Measurable (flx_rhoN ζ β f N hN t) := Measure.measurable_rnDeriv _ _
  have hρm : Measurable (fun y : Pos => (flx_rhoN ζ β f N hN t y).toReal) :=
    ENNReal.measurable_toReal.comp hρmeas
  have hδm : Measurable (fun y : Pos => |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) :=
    continuous_abs.measurable.comp (hρm.sub hrtm)
  have hKm : Measurable (fun z : Pos => ‖CoulombCutoff.coulombKernel 1 z‖) := by
    simp_rw [flx_kernel_norm]; exact ((measurable_id.norm).pow_const 2).inv
  have hFm : Measurable (fun p : Pos × Pos => ENNReal.ofReal
      (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ *
        |(flx_rhoN ζ β f N hN t p.2).toReal - ∫ v, f t (p.2, v)|)) :=
    ENNReal.measurable_ofReal.comp
      ((hKm.comp (measurable_fst.sub measurable_snd)).mul (hδm.comp measurable_snd))
  have hbd : ∀ᵐ y ∂(volume : Measure Pos),
      |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)| ≤ |Mρ| + |Cr| := by
    filter_upwards [hρb] with y hy
    have h1 := hrt y
    have h2 := hrt0 y
    have h3 : 0 ≤ (flx_rhoN ζ β f N hN t y).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith [le_abs_self Mρ, le_abs_self Cr, neg_abs_le Cr, abs_nonneg Mρ, abs_nonneg Cr]
  have hkint : ∀ x : Pos, Integrable (fun y =>
      ‖CoulombCutoff.coulombKernel 1 (x - y)‖ *
        |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) :=
    fun x => flx_kint x _ (fun y => abs_nonneg _) hδa _ hbd
  obtain ⟨H, hHdef⟩ : ∃ H : Pos → ENNReal, H = fun x => ∫⁻ y, ENNReal.ofReal
      (‖CoulombCutoff.coulombKernel 1 (x - y)‖ *
        |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) := ⟨_, rfl⟩
  have hHm : Measurable H := by rw [hHdef]; exact hFm.lintegral_prod_right'
  have hpt : ∀ x : Pos, ((‖fluxField (N := N) ζ β f t (by omega) x - E f t x‖₊ : NNReal) : ENNReal)
      ≤ H x := by
    intro x
    rw [hHdef]; dsimp only
    have hd := flx_diff_le (T := T) (pad := pad) (C₀ := C₀) (c₀ := c₀) ζ β hN t x hPac hρb hρi hrt hrt0 hrti
    have hc : ((‖fluxField (N := N) ζ β f t (by omega) x - E f t x‖₊ : NNReal) : ENNReal)
        = ENNReal.ofReal ‖fluxField (N := N) ζ β f t (by omega) x - E f t x‖ :=
      by rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; congr 1
    rw [hc]
    refine le_trans (ENNReal.ofReal_le_ofReal hd) ?_
    exact le_of_eq (ofReal_integral_eq_lintegral_ofReal (hkint x)
      (ae_of_all _ fun y => mul_nonneg (norm_nonneg _) (abs_nonneg _)))
  obtain ⟨G, hGdef⟩ : ∃ G : Pos → Pos → ENNReal, G = fun x y => flx_rhoN ζ β f N hN t x *
      ENNReal.ofReal (‖CoulombCutoff.coulombKernel 1 (x - y)‖ *
        |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) := ⟨_, rfl⟩
  have hGm : Measurable (fun p : Pos × Pos => G p.1 p.2) := by
    rw [hGdef]
    exact (hρmeas.comp measurable_fst).mul hFm
  have hB1 : flx_B ζ β f N hN t ≤ ∫⁻ z, H z.1 ∂(firstMarginal (N := N) ζ β f t (by omega)) := by
    unfold flx_B
    exact lintegral_mono fun z => hpt z.1
  have hC : ∫⁻ z, H z.1 ∂(firstMarginal (N := N) ζ β f t (by omega)) =
      ∫⁻ x, H x ∂((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst) :=
    (lintegral_map hHm measurable_fst).symm
  have hD : ∫⁻ x, H x ∂((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst) =
      ∫⁻ x, flx_rhoN ζ β f N hN t x * H x :=
    (lintegral_rnDeriv_mul hPac hHm.aemeasurable).symm
  have hE : ∫⁻ x, flx_rhoN ζ β f N hN t x * H x = ∫⁻ x, ∫⁻ y, G x y := by
    refine lintegral_congr fun x => ?_
    rw [hHdef, hGdef]; dsimp only
    exact (lintegral_const_mul'' _ (hFm.comp measurable_prodMk_left).aemeasurable).symm
  have hG_le : ∀ y : Pos, ∫⁻ x, G x y ≤
      ENNReal.ofReal Sb * ENNReal.ofReal |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)| := by
    intro y
    have e : ∀ x : Pos, G x y = (flx_rhoN ζ β f N hN t x * ENNReal.ofReal ‖CoulombCutoff.coulombKernel 1 (y - x)‖) *
        ENNReal.ofReal |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)| := by
      intro x
      rw [hGdef]; dsimp only
      rw [ENNReal.ofReal_mul (norm_nonneg _), flx_norm_comm x y, mul_assoc]
    rw [lintegral_congr e, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hsup y
  have hint_δ : ∫⁻ y, ENNReal.ofReal |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)| =
      ENNReal.ofReal (∫ y, |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) :=
    (ofReal_integral_eq_lintegral_ofReal hδa (ae_of_all _ fun y => abs_nonneg _)).symm
  calc flx_B ζ β f N hN t ≤ ∫⁻ z, H z.1 ∂(firstMarginal (N := N) ζ β f t (by omega)) := hB1
    _ = ∫⁻ x, H x ∂((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst) := hC
    _ = ∫⁻ x, flx_rhoN ζ β f N hN t x * H x := hD
    _ = ∫⁻ x, ∫⁻ y, G x y := hE
    _ = ∫⁻ y, ∫⁻ x, G x y := lintegral_lintegral_swap (f := G) hGm.aemeasurable
    _ ≤ ∫⁻ y, ENNReal.ofReal Sb * ENNReal.ofReal
          |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)| := lintegral_mono hG_le
    _ = ENNReal.ofReal Sb * ∫⁻ y, ENNReal.ofReal
          |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)| :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal Sb * ENNReal.ofReal
          (∫ y, |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) := by rw [hint_δ]
    _ = ENNReal.ofReal (Sb * ∫ y, |(flx_rhoN ζ β f N hN t y).toReal - ∫ v, f t (y, v)|) :=
        (ENNReal.ofReal_mul hSb).symm

/-- Exponent bookkeeping: `(1+p) sqrt(p/N) <= C N^(-1/3)` for `p = N^a`, `a <= 1/9`. -/
lemma flx_exp_bound_gen {a CS CM : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 9) (hCS : 0 ≤ CS)
    (hCM : 0 ≤ CM) {N : ℕ} (hN : 2 ≤ N) :
    CS * (1 + (N : ℝ) ^ a) * Real.sqrt (2 * (CM * (N : ℝ) ^ a / N)) ≤
      (2 * CS * Real.sqrt (2 * CM) + 1) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hp1 : 1 ≤ (N : ℝ) ^ a := Real.one_le_rpow hN1 ha0
  have hkey : Real.sqrt (2 * (CM * (N : ℝ) ^ a / N)) =
      Real.sqrt (2 * CM) * (N : ℝ) ^ ((a - 1) / 2) := by
    have e1 : 2 * (CM * (N : ℝ) ^ a / N) = (2 * CM) * (N : ℝ) ^ (a - 1) := by
      rw [Real.rpow_sub_one hN0.ne']; ring
    rw [e1, Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 2 * CM), Real.sqrt_eq_rpow ((N : ℝ) ^ (a - 1)),
      ← Real.rpow_mul hN0.le, show (a - 1) * (1 / 2) = (a - 1) / 2 by ring]
  have h2 : CS * (1 + (N : ℝ) ^ a) ≤ 2 * CS * (N : ℝ) ^ a := by
    nlinarith
  have hS := Real.sqrt_nonneg (2 * CM)
  have hW : 0 ≤ (N : ℝ) ^ ((a - 1) / 2) := Real.rpow_nonneg hN0.le _
  have hpow : (N : ℝ) ^ a * (N : ℝ) ^ ((a - 1) / 2) = (N : ℝ) ^ (a + (a - 1) / 2) :=
    (Real.rpow_add hN0 _ _).symm
  have hexp : (N : ℝ) ^ (a + (a - 1) / 2) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hWn : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hN0.le _
  have hC0 : 0 ≤ 2 * CS * Real.sqrt (2 * CM) :=
    mul_nonneg (mul_nonneg (by norm_num) hCS) hS
  rw [hkey]
  calc CS * (1 + (N : ℝ) ^ a) * (Real.sqrt (2 * CM) * (N : ℝ) ^ ((a - 1) / 2))
      ≤ (2 * CS * (N : ℝ) ^ a) * (Real.sqrt (2 * CM) * (N : ℝ) ^ ((a - 1) / 2)) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg hS hW)
    _ = 2 * CS * Real.sqrt (2 * CM) * ((N : ℝ) ^ a * (N : ℝ) ^ ((a - 1) / 2)) := by ring
    _ = 2 * CS * Real.sqrt (2 * CM) * (N : ℝ) ^ (a + (a - 1) / 2) := by rw [hpow]
    _ ≤ 2 * CS * Real.sqrt (2 * CM) * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp hC0
    _ ≤ (2 * CS * Real.sqrt (2 * CM) + 1) * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hWn

/-- Statement F7: `int rho_N |E_N - E_t| <= C N^(-1/3)`, with the constants of F5, F6 and `hM`. -/
theorem flx_F7_proofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hM : flx_MainG ζ β T Cls) (hF5 : flx_F5StmtG ζ β T Cls)
    (hF6 : flx_F6StmtG ζ β T Cls) : flx_F7StmtG ζ β T Cls := by
  obtain ⟨C6, hC6, hF6f⟩ := hF6
  obtain ⟨CM, cM, hCM, -, hMf⟩ := hM
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-c₀ * ‖v‖) := integral_nonneg fun v => (Real.exp_pos _).le
  set I : ℝ := ∫ v : Pos, Real.exp (-c₀ * ‖v‖) with hIdef
  set Cr : ℝ := max C₀ 0 * I with hCrdef
  have hCr0 : 0 ≤ Cr := mul_nonneg (le_max_right _ _) hI0
  have hV : 0 ≤ volume.real (ball (0 : Pos) 1) := measureReal_nonneg
  obtain ⟨CS, hCSdef⟩ : ∃ CS : ℝ, CS = 2 * (3 * volume.real (ball (0 : Pos) 1) * Cr + 1) +
      (3 * volume.real (ball (0 : Pos) 1) + 1) * C6 := ⟨_, rfl⟩
  have hCS0 : 0 ≤ CS := by
    rw [hCSdef]
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hV) hCr0
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * volume.real (ball (0 : Pos) 1) + 1) hC6.le
    linarith
  have hCB0 : 0 < 2 * CS * Real.sqrt (2 * CM) + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCS0) (Real.sqrt_nonneg (2 * CM))
    linarith
  refine ⟨2 * CS * Real.sqrt (2 * CM) + 1, hCB0, ?_⟩
  intro f hfC N hN t ht
  have hf := hCls f hfC
  haveI : IsFiniteMeasure (firstMarginal (N := N) ζ β f t (by omega)) := by
    haveI := flx_prob_base ζ hζ β hf (by omega : 1 ≤ N) ht
    unfold firstMarginal; infer_instance
  have hMN := hMf f hfC N hN
  have hK := flx_marg_kl_base ζ hζ β hf hN ht hMN
  have hfin : klDiv (firstMarginal (N := N) ζ β f t (by omega))
      (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have hPac := flx_P_ac ζ β hf hN ht hfin
  have hKL := flx_KL_fst hf ht _ hK
  have hp0 : 0 ≤ likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hD0 : 0 ≤ CM * likelihoodScale N / N :=
    div_nonneg (mul_nonneg hCM.le hp0) (Nat.cast_nonneg N)
  have hrt1 : ∫ x, ∫ v, f t (x, v) = 1 := by
    have htp := flx_htp hf ht
    have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
      rw [← Measure.volume_eq_prod]; exact (hf.probability t htp).1
    have h1 := (hf.probability t htp).2
    rw [Measure.volume_eq_prod, integral_prod _ hint] at h1
    exact h1
  have hL1 := flx_L1 ζ hζ β hf hN ht hD0 hrt1 hKL hPac
  obtain ⟨hex, hb6⟩ := hF6f f hfC N hN t ht
  have hCrt : ∀ y : Pos, ∫ v, f t (y, v) ≤ Cr := fun y => by
    have h := flx_rhot_le hf ht y
    unfold flx_rhot at h
    have h2 : ENNReal.ofReal (∫ v, f t (y, v)) ≤ ENNReal.ofReal (max C₀ 0 * I) :=
      h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hI0))
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hI0)).1 h2
  have hrt0 : ∀ y : Pos, 0 ≤ ∫ v, f t (y, v) := fun y => (flx_rt_pos hf ht y).le
  have hsup := fun y => flx_sup_pt ζ β hf hN ht hC6.le hCr0 hex hb6 hrt1 hCrt y
  have hsup' : ∀ y : Pos, ∫⁻ x, flx_rhoN ζ β f N hN t x *
      ENNReal.ofReal ‖CoulombCutoff.coulombKernel 1 (y - x)‖ ≤
        ENNReal.ofReal (CS * (1 + likelihoodScale N)) := fun y => by
    rw [hCSdef]; exact hsup y
  have hK0 : 0 ≤ C6 * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N) :=
    mul_nonneg hC6.le (add_nonneg zero_le_one
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hp0))
  have hρb := flx_toReal_le_of hK0 hb6
  have hSb : 0 ≤ CS * (1 + likelihoodScale N) :=
    mul_nonneg hCS0 (by linarith)
  have hBle := flx_B_le_sup ζ β hf hN ht hPac hSb hρb hCrt hrt0 hsup'
  have hfin2 := hBle.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hL1 hSb))
  have hexp : CS * (1 + likelihoodScale N) * Real.sqrt (2 * (CM * likelihoodScale N / N)) ≤
      (2 * CS * Real.sqrt (2 * CM) + 1) * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    flx_exp_bound_gen (a := 100315 * eta) (CS := CS) (CM := CM)
      (by unfold eta; norm_num) (by unfold eta; norm_num) hCS0 hCM.le hN
  exact hfin2.trans (ENNReal.ofReal_le_ofReal hexp)

/-- Statement F7 for `ChaosData` (corollary of `flx_F7_proofG`). -/
theorem flx_F7_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hM : flx_Main ζ β T pad C₀ c₀) (hF5 : flx_F5Stmt ζ β T pad C₀ c₀)
    (hF6 : flx_F6Stmt ζ β T pad C₀ c₀) : flx_F7Stmt ζ β T pad C₀ c₀ :=
  (flx_F7Stmt_iff ζ β T pad C₀ c₀).2
    (flx_F7_proofG ζ hζ β hβ T pad C₀ c₀ (ChaosData T pad C₀ c₀) (fun _ h => h.toBaseData)
      ((flx_Main_iff ζ β T pad C₀ c₀).1 hM) ((flx_F5Stmt_iff ζ β T pad C₀ c₀).1 hF5)
      ((flx_F6Stmt_iff ζ β T pad C₀ c₀).1 hF6))

end ChaosF.Proofs
