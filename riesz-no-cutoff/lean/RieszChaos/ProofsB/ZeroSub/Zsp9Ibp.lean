module

public import RieszChaos.Proofs.BeApplyCent
public import RieszChaos.Setting.Linearised

/-! # Velocity integration by parts for positive densities (zsp_9, part 1)

Generic versions of the score identity and of the velocity integration by parts, for a density
`f t` which is `C¹` and strictly positive (no boundedness of the score is assumed). -/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Integrals against `f_t dz` as Lebesgue integrals, for a continuous nonnegative density. -/
theorem zsp9_vlasov_integral {f : ℝ → Phase → ℝ} {t : ℝ} (hc : Continuous (f t))
    (hnn : ∀ z, 0 ≤ f t z) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (hc.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hnn z)]

/-- The score identity `f_t(z) ψ_t(z) = ∇_v f_t(z)` for a positive `C¹` density. -/
theorem zsp9_score_inner {f : ℝ → Phase → ℝ} {t : ℝ} (hd : Differentiable ℝ (f t))
    (hpos : ∀ z, 0 < f t z) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hz : f t z ≠ 0 := (hpos z).ne'
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hz)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [ite_eq_right_iff.2 fun h => absurd h hz] 
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp

/-- **Velocity integration by parts** for a positive `C¹` density, with integrability assumed
on phase space (the score is not bounded). -/
theorem zsp9_ibp_core {f : ℝ → Phase → ℝ} {t : ℝ} (hd : ContDiff ℝ 1 (f t))
    (hpos : ∀ z, 0 < f t z) {q : Phase → ℝ} (hq : ContDiff ℝ 1 q) {a : Pos → Pos}
    (h₁ : Integrable (fun w : Phase => f t w * fderiv ℝ q w (0, a w.1)))
    (h₂ : Integrable (fun w : Phase => q w * fderiv ℝ (f t) w (0, a w.1)))
    (h₃ : Integrable (fun w : Phase => f t w * q w)) :
    ∫ w, fderiv ℝ q w (0, a w.1) ∂vlasovMeasure f t
      = -(∫ w, q w * ⟪velocityScore f t w, a w.1⟫_ℝ ∂vlasovMeasure f t) := by
  have hnn : ∀ z, 0 ≤ f t z := fun z => (hpos z).le
  rw [zsp9_vlasov_integral hd.continuous hnn, zsp9_vlasov_integral hd.continuous hnn]
  simp only [smul_eq_mul]
  have hψ (w : Phase) :
      f t w * (q w * ⟪velocityScore f t w, a w.1⟫_ℝ) =
        q w * fderiv ℝ (f t) w (0, a w.1) := by
    rw [← zsp9_score_inner (hd.differentiable (by simp)) hpos]
    ring
  simp_rw [hψ]
  rw [Measure.volume_eq_prod] at h₁ h₂ h₃ ⊢
  rw [integral_prod _ h₁, integral_prod _ h₂, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h₁.prod_right_ae, h₂.prod_right_ae, h₃.prod_right_ae] with x h₁x h₂x h₃x
  have hf' := hd.differentiable (by simp)
  have hq' := hq.differentiable (by simp)
  have hfd (v : Pos) : DifferentiableAt ℝ (fun u : Pos => f t (x, u)) v :=
    (hf' (x, v)).comp v ((differentiableAt_const x).prodMk differentiableAt_id)
  have hqd (v : Pos) : DifferentiableAt ℝ (fun u : Pos => q (x, u)) v :=
    (hq' (x, v)).comp v ((differentiableAt_const x).prodMk differentiableAt_id)
  have hF (v : Pos) := be_fderiv_slice hf' x v (a x)
  have hQ (v : Pos) := be_fderiv_slice hq' x v (a x)
  simp_rw [← hF] at h₂x ⊢
  simp_rw [← hQ] at h₁x ⊢
  simpa only [mul_comm] using be_slice_ibp (a x) hfd hqd
    (h₂x.congr (ae_of_all _ fun _ => mul_comm _ _)) h₁x h₃x

/-- Uniform row bound of the Riesz kernel against the spatial weight `A(y) = (1+|y|)^{-4}`. -/
theorem zsp9_K_row {α : ℝ} (hα : IsRieszExponent α) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x : Pos,
      ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
        ∂(volume : Measure Pos) ≤ M := by
  refine ⟨ENNReal.ofReal 1 * ((∫⁻ y, ENNReal.ofReal (pr_q α y)) +
    ∫⁻ y, ENNReal.ofReal (bkA y)), ?_, fun x => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨(pr_q_integrable hα).lintegral_lt_top.ne, bkA_integral_lt_top.ne⟩)
  · refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (pr_row_yintegral hα zero_le_one x)
    simp [bkA]

/-- Integrability on phase space of `f^{1-p}(w) ρ(d - w.1)` from the density weight bound. -/
theorem zsp9_integrable_rpow {f : ℝ → Phase → ℝ} {t : ℝ} (hm : Measurable (f t))
    (hpos : ∀ z, 0 < f t z) {p : ℝ} (hp0 : 0 ≤ p) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hW : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-p)) * g (x - w.1) ∂vlasovMeasure f t ≤
        c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    {ρ : Pos → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ u, 0 ≤ ρ u) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hρM : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal (ρ (x - y)) * ENNReal.ofReal (bkA y)
      ∂(volume : Measure Pos) ≤ M) (d : Pos) :
    Integrable (fun w : Phase => f t w ^ (1 - p) * ρ (d - w.1)) (volume : Measure Phase) := by
  have hg : Measurable (fun u : Pos => ENNReal.ofReal (ρ u)) := hρm.ennreal_ofReal
  have hmain := hW (fun u => ENNReal.ofReal (ρ u)) hg d
  have hmeasρ : Measurable (fun w : Phase => ρ (d - w.1)) :=
    hρm.comp (measurable_const.sub measurable_fst)
  have hid : ∫⁻ w, ENNReal.ofReal (f t w ^ (-p)) * ENNReal.ofReal (ρ (d - w.1))
      ∂vlasovMeasure f t
      = ∫⁻ w, ENNReal.ofReal (f t w ^ (1 - p) * ρ (d - w.1)) ∂(volume : Measure Phase) := by
    unfold vlasovMeasure
    have hgm : Measurable (fun w : Phase =>
        ENNReal.ofReal (f t w ^ (-p)) * ENNReal.ofReal (ρ (d - w.1))) :=
      ((hm.pow_const (-p)).ennreal_ofReal).mul hmeasρ.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul volume (f := fun z => ENNReal.ofReal (f t z))
      hm.ennreal_ofReal (g := fun w : Phase =>
        ENNReal.ofReal (f t w ^ (-p)) * ENNReal.ofReal (ρ (d - w.1))) hgm]
    refine lintegral_congr fun w => ?_
    have hf0 : 0 ≤ f t w := (hpos w).le
    have hr : f t w ^ (1 - p) = f t w * f t w ^ (-p) := by
      rw [show (1 - p) = 1 + (-p) by ring, Real.rpow_add (hpos w), Real.rpow_one]
    simp only [Pi.mul_apply]
    rw [hr, ENNReal.ofReal_mul (mul_nonneg hf0 (Real.rpow_nonneg hf0 _)),
      ENNReal.ofReal_mul hf0]
    ring
  have hfin : ∫⁻ w, ENNReal.ofReal (f t w ^ (1 - p) * ρ (d - w.1))
      ∂(volume : Measure Phase) < ⊤ := by
    rw [← hid]
    calc _ ≤ c * ∫⁻ y, ENNReal.ofReal (ρ (d - y)) * ENNReal.ofReal (bkA y) := hmain
      _ ≤ c * M := by gcongr; exact hρM d
      _ < ⊤ := (ENNReal.mul_ne_top hc hM).lt_top
  refine ⟨((hm.pow_const (1 - p)).mul hmeasρ).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun w => ?_)).2 hfin
  exact mul_nonneg (Real.rpow_nonneg (hpos w).le _) (hρ0 _)

/-- **Velocity integration by parts against the Riesz kernel** for a positive `C¹` density with
weighted integrability (the score is only bounded by `C f^{-λ}`). -/
theorem zsp9_pair_ibp {α : ℝ} (hα : IsRieszExponent α) {f : ℝ → Phase → ℝ} {t : ℝ}
    (hd : ContDiff ℝ 1 (f t)) (hpos : ∀ z, 0 < f t z)
    (hfi : Integrable (f t) (volume : Measure Phase))
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {c0 cl : ℝ≥0∞} (hc0 : c0 ≠ ⊤) (hcl : cl ≠ ⊤)
    (hW0 : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-(0:ℝ))) * g (x - w.1) ∂vlasovMeasure f t ≤
        c0 * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    (hWl : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-lam)) * g (x - w.1) ∂vlasovMeasure f t ≤
        cl * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hS : ∀ z, ‖velocityScore f t z‖ ≤ Cs * f t z ^ (-lam))
    (hEm : Measurable (rieszField α f t)) {Ce : ℝ} (hCe0 : 0 ≤ Ce)
    (hCe : ∀ x, ‖rieszField α f t x‖ ≤ Ce)
    {q : Phase → ℝ} (hq : ContDiff ℝ 1 q) {W : ℝ} (hW0' : 0 ≤ W)
    (hqb : ∀ z, |q z| ≤ W) (hqg : ∀ z : Phase, ‖gradient (fun v : Pos => q (z.1, v)) z.2‖ ≤ W)
    (d : Pos) :
    ∫ w, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2)
        (rieszKernel α (w.1 - d) - rieszField α f t w.1) ∂vlasovMeasure f t
      = -∫ w, q w * ⟪velocityScore f t w, rieszKernel α (w.1 - d) - rieszField α f t w.1⟫_ℝ
        ∂vlasovMeasure f t := by
  obtain ⟨MK, hMK, hK⟩ := zsp9_K_row hα
  have hm : Measurable (f t) := hd.continuous.measurable
  have hKm : Measurable (fun u : Pos => ‖rieszKernel α u‖) :=
    (pr_rieszKernel_measurable α).norm
  have hfd : Differentiable ℝ (f t) := hd.differentiable (by simp)
  have hqd : Differentiable ℝ q := hq.differentiable (by simp)
  have hpos' : ∀ w : Phase, 0 ≤ f t w := fun w => (hpos w).le
  -- the weighted integrabilities
  have hI0 : Integrable (fun w : Phase => f t w * ‖rieszKernel α (d - w.1)‖) (volume : Measure Phase) :=
    (zsp9_integrable_rpow hm hpos le_rfl hc0 hW0 hKm (fun u => norm_nonneg _) hMK hK d).congr
      (Filter.Eventually.of_forall fun w => by simp)
  have hIl : Integrable (fun w : Phase => f t w ^ (1 - lam) * ‖rieszKernel α (d - w.1)‖)
      (volume : Measure Phase) :=
    zsp9_integrable_rpow hm hpos hl0.le hcl hWl hKm (fun u => norm_nonneg _) hMK hK d
  have hIone : Integrable (fun w : Phase => f t w ^ (1 - lam)) (volume : Measure Phase) :=
    (zsp9_integrable_rpow hm hpos hl0.le hcl hWl (measurable_const (a := (1 : ℝ)))
      (fun _ => zero_le_one) bkA_integral_lt_top.ne (fun x => le_of_eq (by simp)) d).congr
      (Filter.Eventually.of_forall fun w => by simp)
  -- measurability and norm bounds for the field kernel
  have ham : Measurable (fun x : Pos => rieszKernel α (x - d) - rieszField α f t x) :=
    ((pr_rieszKernel_measurable α).comp (measurable_id.sub measurable_const)).sub hEm
  have hKn : ∀ w : Phase, ‖rieszKernel α (w.1 - d)‖ = ‖rieszKernel α (d - w.1)‖ := fun w => by
    rw [← pr_norm_riesz_neg α (d - w.1), neg_sub]
  have hanorm : ∀ w : Phase, ‖rieszKernel α (w.1 - d) - rieszField α f t w.1‖
      ≤ ‖rieszKernel α (d - w.1)‖ + Ce := fun w => by
    refine (norm_sub_le _ _).trans ?_
    rw [hKn w]
    linarith [hCe w.1]
  have hfdq : ∀ (w : Phase) (v : Pos), fderiv ℝ q w (0, v)
      = inner ℝ (gradient (fun u : Pos => q (w.1, u)) w.2) v := fun w v => by
    rw [be_inner_gradient, be_fderiv_slice hqd w.1 w.2 v]
  have hqn : ∀ (w : Phase) (v : Pos), ‖fderiv ℝ q w (0, v)‖ ≤ W * ‖v‖ := fun w v => by
    rw [hfdq]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hqg w) (norm_nonneg _))
  -- the three integrability hypotheses of the core identity
  have h1 : Integrable (fun w : Phase => f t w *
      fderiv ℝ q w (0, (fun x : Pos => rieszKernel α (x - d) - rieszField α f t x) w.1))
      (volume : Measure Phase) := by
    refine (((hI0.add (hfi.const_mul Ce)).const_mul W)).mono' ?_ ?_
    · exact (hm.mul (be_measurable_fderiv_apply (G := q) ham)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w => ?_
      have hf0 := hpos' w
      have h := hqn w (rieszKernel α (w.1 - d) - rieszField α f t w.1)
      rw [norm_mul, Real.norm_of_nonneg hf0]
      calc f t w * ‖fderiv ℝ q w (0, (fun x : Pos => rieszKernel α (x - d) - rieszField α f t x) w.1)‖
          ≤ f t w * (W * (‖rieszKernel α (d - w.1)‖ + Ce)) :=
            mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hanorm w) hW0')) hf0
        _ = W * (f t w * ‖rieszKernel α (d - w.1)‖ + Ce * f t w) := by ring
  have h2 : Integrable (fun w : Phase => q w *
      fderiv ℝ (f t) w (0, (fun x : Pos => rieszKernel α (x - d) - rieszField α f t x) w.1))
      (volume : Measure Phase) := by
    refine ((hIl.add (hIone.const_mul Ce)).const_mul (W * Cs)).mono' ?_ ?_
    · exact (hq.continuous.measurable.mul
        (be_measurable_fderiv_apply (G := f t) ham)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w => ?_
      have hf0 := hpos' w
      show ‖q w * fderiv ℝ (f t) w (0, rieszKernel α (w.1 - d) - rieszField α f t w.1)‖ ≤
        (W * Cs) * (f t w ^ (1 - lam) * ‖rieszKernel α (d - w.1)‖ + Ce * f t w ^ (1 - lam))
      rw [← zsp9_score_inner hfd hpos w]
      have hr : f t w ^ (1 - lam) = f t w * f t w ^ (-lam) := by
        rw [show (1 - lam) = 1 + (-lam) by ring, Real.rpow_add (hpos w), Real.rpow_one]
      calc ‖q w * (f t w * ⟪velocityScore f t w,
            rieszKernel α (w.1 - d) - rieszField α f t w.1⟫_ℝ)‖
          = |q w| * (f t w * |⟪velocityScore f t w,
            rieszKernel α (w.1 - d) - rieszField α f t w.1⟫_ℝ|) := by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg hf0, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ W * (f t w * (‖velocityScore f t w‖ *
            ‖rieszKernel α (w.1 - d) - rieszField α f t w.1‖)) :=
            mul_le_mul (hqb w) (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hf0)
              (mul_nonneg hf0 (abs_nonneg _)) hW0'
        _ ≤ W * (f t w * ((Cs * f t w ^ (-lam)) * (‖rieszKernel α (d - w.1)‖ + Ce))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul (hS w) (hanorm w) (norm_nonneg _)
                (mul_nonneg hCs (Real.rpow_nonneg hf0 _))) hf0) hW0'
        _ = (W * Cs) * (f t w ^ (1 - lam) * ‖rieszKernel α (d - w.1)‖ + Ce * f t w ^ (1 - lam)) := by
            rw [hr]; ring
  have h3 : Integrable (fun w : Phase => f t w * q w) (volume : Measure Phase) := by
    refine ((hfi.const_mul W)).mono' ?_ ?_
    · exact (hm.mul hq.continuous.measurable).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w => ?_
      rw [norm_mul, Real.norm_of_nonneg (hpos' w), Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hqb w) (hpos' w)).trans_eq (mul_comm _ _)
  have hcore := zsp9_ibp_core (a := fun x : Pos => rieszKernel α (x - d) - rieszField α f t x)
    hd hpos hq h1 h2 h3
  have hL : ∀ w : Phase, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2)
      (rieszKernel α (w.1 - d) - rieszField α f t w.1)
      = fderiv ℝ q w (0, rieszKernel α (w.1 - d) - rieszField α f t w.1) :=
    fun w => (hfdq w _).symm
  simp_rw [hL]
  exact hcore

end RieszChaos.ProofsB
