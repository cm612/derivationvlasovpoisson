module
public import RieszChaos.ProofsB.SoftUniform.T5bFieldDiff
public import Mathlib.Analysis.ODE.Gronwall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
lemma sun_flow_disp_bound {T0 : ℝ} {K : Pos → Pos} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn K T0 g Φ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t ∈ softTimeInterval T0, ∀ x : Pos, ‖kernelRieszField K g t x‖ ≤ M) {a b : ℝ} (ha : a ∈ softTimeInterval T0) (hb : b ∈ softTimeInterval T0) (z : Phase) : ‖velocity (Φ b a z) - velocity z‖ ≤ M * |b - a| ∧ ‖position (Φ b a z) - position z‖ ≤ (‖velocity z‖ + M * T0) * |b - a| := by
  have hconv : Convex ℝ (softTimeInterval T0) := by { rw [softTimeInterval_eq_Icc]; exact convex_Icc 0 T0 }
  have hvel_der : ∀ r ∈ softTimeInterval T0, HasDerivWithinAt (fun r : ℝ => velocity (Φ r a z)) (kernelRieszField K g r (position (Φ r a z))) (softTimeInterval T0) r := by
    intro r hr; have h1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r (hΦ.deriv r hr a ha z)
    simpa [Function.comp_def, kernelVlasovField, velocity] using h1
  have hvel_all : ∀ b ∈ softTimeInterval T0, ‖velocity (Φ b a z) - velocity z‖ ≤ M * |b - a| := by
    intro b' hb'; have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r : ℝ => velocity (Φ r a z)) (f' := fun r : ℝ => kernelRieszField K g r (position (Φ r a z))) hvel_der (fun r hr => hM r hr _) ha hb'
    simpa [hΦ.identity a ha z, Real.norm_eq_abs] using h
  have hvel : ‖velocity (Φ b a z) - velocity z‖ ≤ M * |b - a| := hvel_all b hb; refine ⟨hvel, ?_⟩
  have hpos_der : ∀ r ∈ softTimeInterval T0, HasDerivWithinAt (fun r : ℝ => position (Φ r a z)) (velocity (Φ r a z)) (softTimeInterval T0) r := by
    intro r hr; have h1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r (hΦ.deriv r hr a ha z)
    simpa [Function.comp_def, kernelVlasovField, position] using h1
  have hvel_sup : ∀ r ∈ softTimeInterval T0, ‖velocity (Φ r a z)‖ ≤ ‖velocity z‖ + M * T0 := by
    intro r hr; have h1 := hvel_all r hr
    have hle : |r - a| ≤ T0 := by { rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ha.1, ha.2] }
    have h2 : M * |r - a| ≤ M * T0 := mul_le_mul_of_nonneg_left hle hM0
    calc ‖velocity (Φ r a z)‖ = ‖velocity z + (velocity (Φ r a z) - velocity z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖velocity z‖ + ‖velocity (Φ r a z) - velocity z‖ := norm_add_le _ _
      _ ≤ ‖velocity z‖ + M * T0 := add_le_add le_rfl (h1.trans h2)
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r : ℝ => position (Φ r a z)) (f' := fun r : ℝ => velocity (Φ r a z)) hpos_der hvel_sup (x := a) (y := b) ha hb; simpa [hΦ.identity a ha z, Real.norm_eq_abs] using h
lemma sun_flow_bracket_le {T0 : ℝ} (hT0 : 0 < T0) {K : Pos → Pos} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn K T0 g Φ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t ∈ softTimeInterval T0, ∀ x : Pos, ‖kernelRieszField K g t x‖ ≤ M) : ∀ a ∈ softTimeInterval T0, ∀ b ∈ softTimeInterval T0, ∀ z : Phase, japaneseBracket (Φ b a z) ≤ (2 * ((1 + T0 + M * T0 ^ 2) + (1 + M * T0))) * japaneseBracket z := by
  let C1 : ℝ := 1 + T0 + M * T0 ^ 2; let C2 : ℝ := 1 + M * T0
  let Cbr : ℝ := 2 * (C1 + C2); have hC10 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC20 : 0 ≤ C2 := by dsimp [C2]; positivity
  have hCbr0 : 0 ≤ Cbr := by dsimp [Cbr]; positivity
  intro a ha b hb z; have hdisp := sun_flow_disp_bound hΦ hM0 hM ha hb z
  obtain ⟨hv, hp⟩ := hdisp; let P : ℝ := japaneseBracket z
  have hP1 : 1 ≤ P := one_le_japaneseBracket z; have hP0 : 0 ≤ P := le_trans zero_le_one hP1
  have hpos_le : ‖position z‖ ≤ P := by
    have h1 : ‖position z‖ ^ 2 ≤ phaseNormSq z := by
      change ‖z.1‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2; nlinarith [sq_nonneg ‖z.2‖]
    calc ‖position z‖ = Real.sqrt (‖position z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (phaseNormSq z) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (1 + phaseNormSq z) := Real.sqrt_le_sqrt (by linarith [phaseNormSq_nonneg z])
      _ = P := rfl
  have hvel_le : ‖velocity z‖ ≤ P := by
    have h1 : ‖velocity z‖ ^ 2 ≤ phaseNormSq z := by
      change ‖z.2‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2; nlinarith [sq_nonneg ‖z.1‖]
    calc ‖velocity z‖ = Real.sqrt (‖velocity z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (phaseNormSq z) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (1 + phaseNormSq z) := Real.sqrt_le_sqrt (by linarith [phaseNormSq_nonneg z])
      _ = P := rfl
  have hdist : |b - a| ≤ T0 := by { rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2] }
  have hv_b : ‖velocity (Φ b a z)‖ ≤ C2 * P := by
    have h1 : ‖velocity (Φ b a z) - velocity z‖ ≤ M * T0 := hv.trans (mul_le_mul_of_nonneg_left hdist hM0); have h2 : ‖velocity (Φ b a z)‖ ≤ ‖velocity z‖ + M * T0 := by
      calc ‖velocity (Φ b a z)‖ = ‖velocity z + (velocity (Φ b a z) - velocity z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖velocity z‖ + ‖velocity (Φ b a z) - velocity z‖ := norm_add_le _ _
        _ ≤ ‖velocity z‖ + M * T0 := add_le_add le_rfl h1
    calc ‖velocity (Φ b a z)‖ ≤ ‖velocity z‖ + M * T0 := h2
      _ ≤ P + M * T0 := by linarith [hvel_le]
      _ ≤ (1 + M * T0) * P := by nlinarith [hM0, hT0.le, hP1, mul_nonneg hM0 hT0.le]
      _ = C2 * P := rfl
  have hp_b : ‖position (Φ b a z)‖ ≤ C1 * P := by
    have h1 : ‖position (Φ b a z) - position z‖ ≤ (‖velocity z‖ + M * T0) * T0 := hp.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have h2 : ‖position (Φ b a z)‖ ≤ ‖position z‖ + (‖velocity z‖ + M * T0) * T0 := by
      calc ‖position (Φ b a z)‖ = ‖position z + (position (Φ b a z) - position z)‖ := by rw [add_sub_cancel]
        _ ≤ ‖position z‖ + ‖position (Φ b a z) - position z‖ := norm_add_le _ _
        _ ≤ ‖position z‖ + (‖velocity z‖ + M * T0) * T0 := add_le_add le_rfl h1
    have h3 : (‖velocity z‖ + M * T0) * T0 ≤ (P + M * T0) * T0 := mul_le_mul_of_nonneg_right (by linarith [hvel_le]) hT0.le
    nlinarith [hpos_le, h2, h3, hC10, hP1, mul_nonneg hM0 (sq_nonneg T0)]
  have hsq : (japaneseBracket (Φ b a z)) ^ 2 ≤ (Cbr * P) ^ 2 := by
    rw [japaneseBracket_sq, mul_pow]; have hnew : phaseNormSq (Φ b a z) ≤ C1 ^ 2 * P ^ 2 + C2 ^ 2 * P ^ 2 := by
      change ‖position (Φ b a z)‖ ^ 2 + ‖velocity (Φ b a z)‖ ^ 2 ≤ _; have h1 := pow_le_pow_left₀ (norm_nonneg (position (Φ b a z))) hp_b 2
      have h2 := pow_le_pow_left₀ (norm_nonneg (velocity (Φ b a z))) hv_b 2; rw [mul_pow] at h1 h2
      nlinarith [h1, h2]
    have hC12 : C1 ^ 2 + C2 ^ 2 ≤ Cbr ^ 2 := by
      dsimp [Cbr]; nlinarith [hC10, hC20]
    have hP2 : 1 ≤ P ^ 2 := by nlinarith [hP1, hP0]
    have hCbr2 : 1 ≤ Cbr ^ 2 := by nlinarith [hCbr0, hC10, hC20]
    have h1 : (C1 ^ 2 + C2 ^ 2) * P ^ 2 ≤ Cbr ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right hC12 (sq_nonneg P); have h2 : 1 ≤ Cbr ^ 2 * P ^ 2 := by nlinarith [hP2, hCbr2, sq_nonneg Cbr]
    nlinarith [hnew, h1, h2]
  have hs := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq (japaneseBracket_pos _).le, Real.sqrt_sq (mul_nonneg hCbr0 hP0)] at hs
  exact hs
lemma sun_transport_difference {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (N : ℕ) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) {t : ℝ} (ht : t ∈ softTimeInterval T0) (z : Phase) : fd N t z - f t z = - ∫ s in (0 : ℝ)..t, fderiv ℝ (f s) (Φ s t z) (0, kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) s (position (Φ s t z)) - kernelRieszField (rieszKernel 2) f s (position (Φ s t z))) := by
  let Kd : Pos → Pos := regularisedKernel 2 χ (softCutoffScale σ N); let I : Set ℝ := softTimeInterval T0
  let γ : ℝ → Phase := fun r => Φ r t z; let D : ℝ → Phase → Pos := fun r w => kernelRieszField Kd (fd N) r (position w) - kernelRieszField (rieszKernel 2) f r (position w)
  let F : ℝ → ℝ := fun r => fderiv ℝ (f r) (γ r) (0, D r (γ r)); have hT0 : 0 < T0 := h.hT0
  have hreg_f : SoftRegularity T0 f := h.limiting.regularity; have hreg_fd : SoftRegularity T0 (fd N) := sun_softRegularity_fd h N
  have hf : IsClassicalVlasovWithKernelOnInterval (rieszKernel 2) T0 f := h.limiting.classical; have hgd : IsClassicalVlasovWithKernelOnInterval Kd T0 (fd N) := h.regularised.classical N
  have hγcont : ContinuousOn γ I := fun r hr => (hΦ.deriv r hr t ht z).continuousWithinAt; have hγder : ∀ r ∈ I, HasDerivWithinAt γ (kernelVlasovField Kd (fd N) r (γ r)) I r := fun r hr => hΦ.deriv r hr t ht z
  have hgd_zero : ∀ r ∈ I, HasDerivWithinAt (fun r' => fd N r' (γ r')) 0 I r := by
    intro r hr; exact pullback_hasDerivWithinAt_zero hgd.contDiffOn hgd.equation (fun r' hr' => hγder r' hr') hr
  have hf_der : ∀ r ∈ I, HasDerivWithinAt (fun r' => f r' (γ r')) (F r) I r := by
    intro r hr; have hpath : HasDerivWithinAt (fun r' : ℝ => (r', γ r')) ((1 : ℝ), kernelVlasovField Kd (fd N) r (γ r)) I r := (hasDerivWithinAt_id r I).prodMk (hγder r hr)
    have hmap : MapsTo (fun r' : ℝ => (r', γ r')) I (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := fun r' hr' => ⟨hr', Set.mem_univ _⟩; let J := fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (r, γ r)
    have hFD : HasFDerivWithinAt (fun p : ℝ × Phase => f p.1 p.2) J (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (r, γ r) := (hf.contDiffOn.differentiableOn one_ne_zero (r, γ r) ⟨hr, Set.mem_univ _⟩).hasFDerivWithinAt; have hcomp := hFD.comp_hasDerivWithinAt r hpath hmap
    have hsplit : ((1 : ℝ), kernelVlasovField Kd (fd N) r (γ r)) = ((1 : ℝ), (velocity (γ r), kernelRieszField (rieszKernel 2) f r (position (γ r)))) + ((0 : ℝ), ((0 : Pos), D r (γ r))) := by { ext <;> simp [kernelVlasovField, D] }
    have heq : J ((1 : ℝ), (velocity (γ r), kernelRieszField (rieszKernel 2) f r (position (γ r)))) = 0 := by { simpa [J, kernelRieszField, rieszField] using hf.equation r hr (γ r) }
    have hrate : J ((1 : ℝ), kernelVlasovField Kd (fd N) r (γ r)) = F r := by
      rw [hsplit, map_add, heq, zero_add]; have hslice := soft_fderiv_slice_eq_fderivWithin hf hr (γ r)
      change J ((0 : ℝ), ((0 : Pos), D r (γ r))) = fderiv ℝ (f r) (γ r) (0, D r (γ r)); rw [hslice]
      rfl
    have hcomp' : HasDerivWithinAt (fun r' => f r' (γ r')) (F r) I r := by
      have hfun : (fun r' => f r' (γ r')) = (fun p : ℝ × Phase => f p.1 p.2) ∘ (fun r' => (r', γ r')) := rfl; rw [hfun]
      convert hcomp using 1; exact hrate.symm
    exact hcomp'
  have hdiff : ∀ r ∈ I, HasDerivWithinAt (fun r' => fd N r' (γ r') - f r' (γ r')) (-F r) I r := by
    intro r hr; have h := (hgd_zero r hr).sub (hf_der r hr)
    have hfun : ((fun r' => fd N r' (γ r')) - fun r' => f r' (γ r')) = fun r' => fd N r' (γ r') - f r' (γ r') := by { funext r'; rfl }
    rw [hfun] at h; simpa using h
  have hsub : Set.Icc (0 : ℝ) t ⊆ I := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩; have hpath_cont : ContinuousOn (fun r : ℝ => (r, γ r)) (Set.Icc 0 t) := continuousOn_id.prodMk (hγcont.mono hsub)
  have hcont_gd : ContinuousOn (fun r => fd N r (γ r)) (Set.Icc 0 t) := by
    have hh := hgd.contDiffOn.continuousOn.comp hpath_cont (fun r hr => ⟨hsub hr, Set.mem_univ _⟩); simpa [Function.comp_def, γ] using hh
  have hcont_f : ContinuousOn (fun r => f r (γ r)) (Set.Icc 0 t) := by
    have hh := hf.contDiffOn.continuousOn.comp hpath_cont (fun r hr => ⟨hsub hr, Set.mem_univ _⟩); simpa [Function.comp_def, γ] using hh
  have hcont : ContinuousOn (fun r => fd N r (γ r) - f r (γ r)) (Set.Icc 0 t) := hcont_gd.sub hcont_f; have hright : ∀ r ∈ Set.Ioo (0 : ℝ) t, HasDerivWithinAt (fun r' => fd N r' (γ r') - f r' (γ r')) (-F r) (Set.Ioi r) r := by
    intro r hr; have hrI : r ∈ I := ⟨hr.1.le, hr.2.le.trans ht.2⟩
    have hrT : r < T0 := lt_of_lt_of_le hr.2 ht.2; have hci := sun_hasDerivWithinAt_Ici_of_soft (T0 := T0) hr.1.le hrT (hdiff r hrI)
    exact hci.mono (fun x hx => le_of_lt hx)
  have hγpos_cont : ContinuousOn (fun r : ℝ => position (γ r)) (Set.Icc 0 t) := Continuous.comp_continuousOn continuous_fst (hγcont.mono hsub); have hAcont : ContinuousOn (fun r : ℝ => fderiv ℝ (f r) (γ r)) (Set.Icc 0 t) := (soft_continuousOn_fderiv_slice hf hT0).comp hpath_cont (fun r hr => ⟨hsub hr, Set.mem_univ _⟩)
  have hEd_cont : ContinuousOn (fun r : ℝ => regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) r (position (γ r))) (Set.Icc 0 t) := by
    have hp : ContinuousOn (fun r : ℝ => (r, position (γ r))) (Set.Icc 0 t) := continuousOn_id.prodMk hγpos_cont; have hh := (continuousOn_regularisedRieszField h.cutoff hreg_fd (softCutoffScale_nonneg σ N)).comp hp (fun r hr => ⟨hsub hr, Set.mem_univ _⟩)
    simpa [Function.comp_def] using hh
  have hE_cont : ContinuousOn (fun r : ℝ => kernelRieszField (rieszKernel 2) f r (position (γ r))) (Set.Icc 0 t) := by
    have hp : ContinuousOn (fun r : ℝ => (r, position (γ r))) (Set.Icc 0 t) := continuousOn_id.prodMk hγpos_cont; have hh := (continuousOn_kernelRieszField_rieszKernel_two hreg_f).comp hp (fun r hr => ⟨hsub hr, Set.mem_univ _⟩)
    simpa [Function.comp_def] using hh
  have hDcont : ContinuousOn (fun r : ℝ => D r (γ r)) (Set.Icc 0 t) := by
    have hh := hEd_cont.sub hE_cont; have hfun : ((fun r => regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) r (position (γ r))) - fun r => kernelRieszField (rieszKernel 2) f r (position (γ r))) = fun r => D r (γ r) := by
      funext r; simp [D, Kd, kernelRieszField, regularisedRieszField]
    rw [hfun] at hh; exact hh
  have hBcont : ContinuousOn (fun r : ℝ => ((0 : Pos), D r (γ r))) (Set.Icc 0 t) := continuousOn_const.prodMk hDcont; have hF_cont : ContinuousOn F (Set.Icc 0 t) := hAcont.clm_apply hBcont
  have hint : IntervalIntegrable F volume (0 : ℝ) t := by
    have hFu : ContinuousOn F (Set.uIcc (0 : ℝ) t) := by { rwa [Set.uIcc_of_le ht.1] }
    exact hFu.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hright hint.neg; have hγt : γ t = z := hΦ.identity t ht z
  rw [intervalIntegral.integral_neg, hγt] at hFTC; have hzero0 : fd N 0 (γ 0) - f 0 (γ 0) = 0 := by
    have := congrFun (h.same_initial N) (γ 0); simp [this]
  rw [hzero0, sub_zero] at hFTC; exact hFTC.symm
noncomputable def sun_fieldDiff (σ : ℝ) (χ : ℝ → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : Pos := kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) s x - kernelRieszField (rieszKernel 2) f s x
noncomputable def sun_forcingVal (f : ℝ → Phase → ℝ) (s : ℝ) (w : Pos → Pos) (z : Phase) : ℝ := fderiv ℝ (f s) z (0, w (position z))
lemma sun_forcing_bounds {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (N : ℕ) (hN : 1 ≤ N) {Cfield : ℝ} (hCfield : 0 ≤ Cfield) (hfield : ∀ {t : ℝ}, t ∈ softTimeInterval T0 → ∀ {M0 M1 : ℝ}, 0 ≤ M0 → 0 ≤ M1 → (∀ z : Phase, japaneseBracket z ^ 12 * |fd N t z - f t z| ≤ M0) → (∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖ ≤ M1) → (∀ x : Pos, ‖sun_fieldDiff σ χ fd N f t x‖ ≤ Cfield * (softCutoffScale σ N + M0)) ∧ (∀ x : Pos, ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x - rieszFieldDeriv 2 f t x‖ ≤ Cfield * (softCutoffScale σ N + M1))) {s : ℝ} (hs : s ∈ softTimeInterval T0) {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (h0 : ∀ z : Phase, japaneseBracket z ^ 12 * |fd N s z - f s z| ≤ M0) (h1 : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N s) z - fderiv ℝ (f s) z‖ ≤ M1) : (∀ z : Phase, japaneseBracket z ^ 12 * |sun_forcingVal f s (sun_fieldDiff σ χ fd N f s) z| ≤ Cfield * B.decay 1 12 * (softCutoffScale σ N + M0)) ∧ (∀ z : Phase, DifferentiableAt ℝ (sun_forcingVal f s (sun_fieldDiff σ χ fd N f s)) z) ∧ (∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (sun_forcingVal f s (sun_fieldDiff σ χ fd N f s)) z‖ ≤ Cfield * (B.decay 1 12 + B.decay 2 12) * (softCutoffScale σ N + M0 + M1)) := by
  let d : ℝ := softCutoffScale σ N; let w : Pos → Pos := sun_fieldDiff σ χ fd N f s
  let Dw : Pos → (Pos →L[ℝ] Pos) := fun x => rkFieldDeriv 2 χ d (fd N) s x - rieszFieldDeriv 2 f s x; have hT0 : 0 < T0 := h.hT0
  obtain ⟨hval_f, hder_f⟩ := hfield (t := s) hs hM0 hM1 h0 h1; have hf_der12 : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (f s) z‖ ≤ B.decay 1 12 := by
    intro z; have hb := h.limiting.decay_bound 1 (by norm_num) 12 s hs z
    simpa [norm_iteratedFDeriv_one] using hb
  have hf_der2_12 : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (fderiv ℝ (f s)) z‖ ≤ B.decay 2 12 := by
    intro z; have hb := h.limiting.decay_bound 2 (by norm_num) 12 s hs z
    have hnorm : ‖fderiv ℝ (fderiv ℝ (f s)) z‖ = ‖iteratedFDeriv ℝ 2 (f s) z‖ := by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ (f s))]; exact norm_iteratedFDeriv_fderiv
    rw [hnorm]; exact hb
  have hslice2 : ContDiff ℝ (⊤ : ℕ∞) (f s) := h.limiting.regularity.slice_contDiff s hs; have hF_has : ∀ y : Phase, HasFDerivAt (fun z : Phase => fderiv ℝ (f s) z) (fderiv ℝ (fderiv ℝ (f s)) y) y := by
    intro y; have hfd_smooth : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ (f s)) := hslice2.fderiv_right (m := (1 : ℕ∞)) (by simp)
    have hdiff : Differentiable ℝ (fderiv ℝ (f s)) := hfd_smooth.differentiable one_ne_zero; exact (hdiff y).hasFDerivAt
  obtain ⟨_, _, hEd_has, _, _⟩ := sun_regularised_field_facts h N; have hw_has : ∀ x : Pos, HasFDerivAt w (Dw x) x := by
    intro x; have h1 : HasFDerivAt (fun y : Pos => regularisedRieszField 2 χ d (fd N) s y) (rkFieldDeriv 2 χ d (fd N) s x) x := hEd_has s hs x
    have h2 : HasFDerivAt (fun y : Pos => kernelRieszField (rieszKernel 2) f s y) (rieszFieldDeriv 2 f s x) x := by { simpa [kernelRieszField, rieszField] using soft_rieszField_hasFDerivAt h.limiting.toSoftProfileCoulomb hT0 hs x }
    have h := h1.sub h2; have hfun : ((fun y : Pos => regularisedRieszField 2 χ d (fd N) s y) - fun y : Pos => kernelRieszField (rieszKernel 2) f s y) = w := by { funext y; simp [w, sun_fieldDiff, d, kernelRieszField, regularisedRieszField] }
    rw [hfun] at h; simpa [Dw, d] using h
  have hforc_good : ∀ y : Phase, DifferentiableAt ℝ (sun_forcingVal f s w) y ∧ japaneseBracket y ^ 12 * ‖fderiv ℝ (sun_forcingVal f s w) y‖ ≤ Cfield * (B.decay 1 12 + B.decay 2 12) * (d + M0 + M1) := by
    intro y; let F : Phase → (Phase →L[ℝ] ℝ) := fun z => fderiv ℝ (f s) z
    let u : Phase → Phase := fun z => ((0 : Pos), w (position z)); let u' : Phase →L[ℝ] Phase := (0 : Phase →L[ℝ] Pos).prod ((Dw (position y)).comp (ContinuousLinearMap.fst ℝ Pos Pos))
    have hu_has : HasFDerivAt u u' y := by
      have hcomp : HasFDerivAt (fun z : Phase => w (position z)) ((Dw (position y)).comp (ContinuousLinearMap.fst ℝ Pos Pos)) y := (hw_has (position y)).comp y (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt; have h := (hasFDerivAt_const (0 : Pos) y).prodMk hcomp
      simpa [u, u', Function.comp_def] using h
    have hF := hF_has y; have h_app := hF.clm_apply hu_has
    have hval_fun : (fun z : Phase => F z (u z)) = sun_forcingVal f s w := rfl; rw [hval_fun] at h_app
    have hnorm : japaneseBracket y ^ 12 * ‖fderiv ℝ (sun_forcingVal f s w) y‖ ≤ japaneseBracket y ^ 12 * (‖F y‖ * ‖u'‖ + ‖fderiv ℝ F y‖ * ‖u y‖) := by
      have hder := h_app.fderiv; have hbound : ‖fderiv ℝ (sun_forcingVal f s w) y‖ ≤ ‖F y‖ * ‖u'‖ + ‖fderiv ℝ F y‖ * ‖u y‖ := by
        rw [hder]; refine (norm_add_le _ _).trans ?_
        have h1 : ‖F y ∘SL u'‖ ≤ ‖F y‖ * ‖u'‖ := ContinuousLinearMap.opNorm_comp_le _ _; have h2 : ‖(fderiv ℝ F y).flip (u y)‖ ≤ ‖fderiv ℝ F y‖ * ‖u y‖ := by
          refine ContinuousLinearMap.opNorm_le_bound ((fderiv ℝ F y).flip (u y)) (mul_nonneg (norm_nonneg (fderiv ℝ F y)) (norm_nonneg (u y))) ?_; intro ξ
          calc ‖(fderiv ℝ F y) ξ (u y)‖ ≤ ‖(fderiv ℝ F y) ξ‖ * ‖u y‖ := ContinuousLinearMap.le_opNorm _ (u y)
            _ ≤ (‖fderiv ℝ F y‖ * ‖ξ‖) * ‖u y‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ ξ) (norm_nonneg _)
            _ = ‖fderiv ℝ F y‖ * ‖u y‖ * ‖ξ‖ := by ring
        exact add_le_add h1 h2
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    have hu'_le : ‖u'‖ ≤ ‖Dw (position y)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_; have hz : ‖u' z‖ ≤ ‖Dw (position y) (position z)‖ := by
        have hz0 : u' z = ((0 : Pos), Dw (position y) (position z)) := rfl; rw [hz0, Prod.norm_def]
        exact max_le (by simp) le_rfl
      calc ‖u' z‖ ≤ ‖Dw (position y) (position z)‖ := hz
        _ ≤ ‖Dw (position y)‖ * ‖position z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖Dw (position y)‖ * ‖z‖ := by
            gcongr; simpa [position] using norm_fst_le z
    have hu_le : ‖u y‖ = ‖w (position y)‖ := by simp [u, Prod.norm_def]
    have h1b : japaneseBracket y ^ 12 * ‖F y‖ ≤ B.decay 1 12 := hf_der12 y; have h2b : japaneseBracket y ^ 12 * ‖fderiv ℝ F y‖ ≤ B.decay 2 12 := hf_der2_12 y
    have hW0 : 0 ≤ japaneseBracket y ^ 12 := by positivity
    have hA : japaneseBracket y ^ 12 * ‖F y‖ * ‖u'‖ ≤ B.decay 1 12 * (Cfield * (d + M1)) := by
      have hprod := mul_le_mul h1b hu'_le (norm_nonneg _) (B.decay_nonneg 1 12)
      calc _ ≤ B.decay 1 12 * ‖Dw (position y)‖ := by { simpa [mul_assoc] using hprod }
        _ ≤ B.decay 1 12 * (Cfield * (d + M1)) := mul_le_mul_of_nonneg_left (hder_f (position y)) (B.decay_nonneg 1 12)
    have hB : japaneseBracket y ^ 12 * ‖fderiv ℝ F y‖ * ‖u y‖ ≤ B.decay 2 12 * (Cfield * (d + M0)) := by
      rw [hu_le]; have := mul_le_mul_of_nonneg_right h2b (by
        have := hval_f (position y)
        have := norm_nonneg (w (position y)); exact le_rfl)
      calc japaneseBracket y ^ 12 * ‖fderiv ℝ F y‖ * ‖w (position y)‖ ≤ B.decay 2 12 * ‖w (position y)‖ := mul_le_mul_of_nonneg_right h2b (norm_nonneg _)
        _ ≤ B.decay 2 12 * (Cfield * (d + M0)) := mul_le_mul_of_nonneg_left (hval_f (position y)) (B.decay_nonneg 2 12)
    have hsum : japaneseBracket y ^ 12 * (‖F y‖ * ‖u'‖ + ‖fderiv ℝ F y‖ * ‖u y‖) ≤ Cfield * (B.decay 1 12 + B.decay 2 12) * (d + M0 + M1) := by
      have hdist : japaneseBracket y ^ 12 * (‖F y‖ * ‖u'‖ + ‖fderiv ℝ F y‖ * ‖u y‖) = japaneseBracket y ^ 12 * ‖F y‖ * ‖u'‖ + japaneseBracket y ^ 12 * ‖fderiv ℝ F y‖ * ‖u y‖ := by ring
      rw [hdist]; have hcomb : B.decay 1 12 * (Cfield * (d + M1)) + B.decay 2 12 * (Cfield * (d + M0)) ≤ Cfield * (B.decay 1 12 + B.decay 2 12) * (d + M0 + M1) := by
        have hd0 : 0 ≤ d := softCutoffScale_nonneg σ N; have hb1 := B.decay_nonneg 1 12
        have hb2 := B.decay_nonneg 2 12; nlinarith [mul_nonneg hCfield hd0, mul_nonneg hCfield hM0, mul_nonneg hCfield hM1, mul_nonneg hb1 hM0, mul_nonneg hb2 hM1, mul_nonneg hb1 hd0, mul_nonneg hb2 hd0]
      exact (add_le_add hA hB).trans hcomb
    exact ⟨h_app.differentiableAt, hnorm.trans hsum⟩
  have hval_bound : ∀ z : Phase, japaneseBracket z ^ 12 * |sun_forcingVal f s w z| ≤ Cfield * B.decay 1 12 * (d + M0) := by
    intro z; have hT : |sun_forcingVal f s w z| ≤ ‖fderiv ℝ (f s) z‖ * ‖w (position z)‖ := by
      have := ContinuousLinearMap.le_opNorm (fderiv ℝ (f s) z) ((0 : Pos), w (position z)); simpa [sun_forcingVal, Real.norm_eq_abs, Prod.norm_def] using this
    have hW0 : 0 ≤ japaneseBracket z ^ 12 := by positivity
    calc japaneseBracket z ^ 12 * |sun_forcingVal f s w z| ≤ japaneseBracket z ^ 12 * (‖fderiv ℝ (f s) z‖ * ‖w (position z)‖) := mul_le_mul_of_nonneg_left hT hW0
      _ = (japaneseBracket z ^ 12 * ‖fderiv ℝ (f s) z‖) * ‖w (position z)‖ := by ring
      _ ≤ B.decay 1 12 * ‖w (position z)‖ := mul_le_mul_of_nonneg_right (hf_der12 z) (norm_nonneg _)
      _ ≤ B.decay 1 12 * (Cfield * (d + M0)) := mul_le_mul_of_nonneg_left (hval_f (position z)) (B.decay_nonneg 1 12)
      _ = Cfield * B.decay 1 12 * (d + M0) := by ring
  exact ⟨hval_bound, fun z => (hforc_good z).1, fun z => (hforc_good z).2⟩
noncomputable def sun_Knear : ℝ := ∫ z : Pos, ‖rkNear 2 z‖
noncomputable def sun_CKdiff : ℝ := ∫ u : Pos in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖
noncomputable def sun_Bfar : ℝ := Classical.choose (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))
lemma sun_Knear_nonneg : 0 ≤ sun_Knear := integral_nonneg fun z => norm_nonneg _
lemma sun_CKdiff_nonneg : 0 ≤ sun_CKdiff := integral_nonneg fun z => norm_nonneg _
lemma sun_Bfar_nonneg : 0 ≤ sun_Bfar := (Classical.choose_spec (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))).1
lemma sun_field_norm_le {K : Pos → Pos} (hKle : ∀ z : Pos, ‖K z‖ ≤ ‖rieszKernel 2 z‖) (hKm : Measurable K) {g : ℝ → Phase → ℝ} {t Mρ : ℝ} (hMρ0 : 0 ≤ Mρ) (hρ_int : Integrable (spatialDensity g t) (volume : Measure Pos)) (hρ_sup : ∀ y : Pos, ‖spatialDensity g t y‖ ≤ Mρ) (hρ_nn : ∀ y : Pos, 0 ≤ spatialDensity g t y) (hmass : ∫ y : Pos, spatialDensity g t y = 1) (x : Pos) : ‖kernelRieszField K g t x‖ ≤ sun_Knear * Mρ + sun_Bfar := by
  have hL1 : ∫ y : Pos, ‖spatialDensity g t y‖ ≤ 1 := by
    have heq : (∫ y : Pos, ‖spatialDensity g t y‖) = ∫ y : Pos, spatialDensity g t y := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); exact Real.norm_of_nonneg (hρ_nn y)
    rw [heq, hmass]
  have h := sun_conv_kernel_bound hKle hKm hρ_int hMρ0 (by norm_num) hρ_sup hL1 x
  simpa [kernelRieszField, sun_Knear, sun_Bfar, mul_one] using h
lemma sun_frame_mixed_fderiv {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (N : ℕ) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) (z : Phase) : HasFDerivAt (fun w : Phase => Φ s t w) (fderiv ℝ (fun w : Phase => Φ s t w) z) z ∧ ‖fderiv ℝ (fun w : Phase => Φ s t w) z‖ ≤ (Real.exp (max 1 (2 * B.field_lipschitz) * T0)) ^ 2 := by
  let M : ℝ := Real.exp (max 1 (2 * B.field_lipschitz) * T0); have hM0 : 0 ≤ M := Real.exp_nonneg _
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, h.hT0.le⟩; have hslice : ∀ r ∈ softTimeInterval T0, HasFDerivAt (fun w : Phase => Φ r 0 w) (fderiv ℝ (fun w : Phase => Φ r 0 w) (Φ 0 t z)) (Φ 0 t z) ∧ ‖fderiv ℝ (fun w : Phase => Φ r 0 w) (Φ 0 t z)‖ ≤ M := by
    intro r hr; have hfwd : ContDiffOn ℝ 1 (fun w : Phase => Φ r 0 w) Set.univ := by
      have hlin : ContDiffOn ℝ 1 (fun w : Phase => (r, w)) Set.univ := contDiffOn_const.prodMk contDiffOn_id; have hh := hΦ.contDiffOn.comp hlin (fun w _ => ⟨hr, Set.mem_univ _⟩)
      simpa [Function.comp_def] using hh
    have hd : Differentiable ℝ (fun w : Phase => Φ r 0 w) := (contDiffOn_univ.mp hfwd).differentiable one_ne_zero; have hnorm : ‖fderiv ℝ (fun w : Phase => Φ r 0 w) (Φ 0 t z)‖ ≤ M := sun_regularised_flow_fderiv_bound h N hΦ r hr (Φ 0 t z)
    exact ⟨(hd _).hasFDerivAt, hnorm⟩
  have hback : HasFDerivAt (fun w : Phase => Φ 0 t w) (fderiv ℝ (fun w : Phase => Φ 0 t w) z) z ∧ ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ M := by
    have hbwd : ContDiffOn ℝ 1 (fun w : Phase => Φ 0 t w) Set.univ := by
      have hlin : ContDiffOn ℝ 1 (fun w : Phase => (t, w)) Set.univ := contDiffOn_const.prodMk contDiffOn_id; have hh := hΦ.contDiffOn_backward.comp hlin (fun w _ => ⟨ht, Set.mem_univ _⟩)
      simpa [Function.comp_def] using hh
    have hd : Differentiable ℝ (fun w : Phase => Φ 0 t w) := (contDiffOn_univ.mp hbwd).differentiable one_ne_zero; have hnorm : ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ M := sun_regularised_backward_flow_fderiv_bound h N hΦ t ht z
    exact ⟨(hd _).hasFDerivAt, hnorm⟩
  have hcomp : HasFDerivAt (fun w : Phase => Φ s 0 (Φ 0 t w)) ((fderiv ℝ (fun w : Phase => Φ s 0 w) (Φ 0 t z)).comp (fderiv ℝ (fun w : Phase => Φ 0 t w) z)) z := (hslice s hs).1.comp z hback.1; have hfun : (fun w : Phase => Φ s 0 (Φ 0 t w)) = fun w : Phase => Φ s t w := by
    funext w; exact hΦ.composition s hs 0 h0 t ht w
  have hderiv : HasFDerivAt (fun w : Phase => Φ s t w) ((fderiv ℝ (fun w : Phase => Φ s 0 w) (Φ 0 t z)).comp (fderiv ℝ (fun w : Phase => Φ 0 t w) z)) z := by { rw [← hfun]; exact hcomp }
  have hnorm : ‖(fderiv ℝ (fun w : Phase => Φ s 0 w) (Φ 0 t z)).comp (fderiv ℝ (fun w : Phase => Φ 0 t w) z)‖ ≤ M ^ 2 := by
    calc _ ≤ ‖fderiv ℝ (fun w : Phase => Φ s 0 w) (Φ 0 t z)‖ * ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * M := mul_le_mul (hslice s hs).2 hback.2 (norm_nonneg _) hM0
      _ = M ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · simpa [hderiv.fderiv] using hderiv
  · rw [hderiv.fderiv]; exact hnorm
noncomputable def sun_profileWeight (fd : ℕ → ℝ → Phase → ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ := japaneseBracket z ^ 12 * (|fd N s z - f s z| + ‖fderiv ℝ (fd N s) z - fderiv ℝ (f s) z‖)
noncomputable def sun_cumWeight (fd : ℕ → ℝ → Phase → ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ := sSup {r : ℝ | ∃ s ∈ Set.Icc (0 : ℝ) t, ∃ z : Phase, r = sun_profileWeight fd N f s z}
lemma sun_forcing_uncurry_continuous {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (N : ℕ) : Continuous (Function.uncurry fun s : ℝ => fun y : Phase => sun_forcingVal f (softTimeClamp T0 s) (sun_fieldDiff σ χ fd N f (softTimeClamp T0 s)) y) := by
  let cl : ℝ → ℝ := fun s => softTimeClamp T0 s; let lin : ℝ × Phase → ℝ × Phase := fun q => (cl q.1, q.2)
  have hcl : Continuous cl := continuous_softTimeClamp T0; have hlin : Continuous lin := (hcl.comp continuous_fst).prodMk continuous_snd
  have hFD : Continuous fun q : ℝ × Phase => fderiv ℝ (f (cl q.1)) q.2 := by
    have hslice := soft_continuousOn_fderiv_slice h.limiting.classical h.hT0; have hc : ContinuousOn ((fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2) ∘ lin) (Set.univ : Set (ℝ × Phase)) := hslice.comp hlin.continuousOn (fun q _ => ⟨softTimeClamp_mem h.hT0 q.1, Set.mem_univ _⟩)
    simpa [Function.comp_def, lin] using continuousOn_univ.mp hc
  have hW : Continuous fun q : ℝ × Phase => sun_fieldDiff σ χ fd N f (cl q.1) (position q.2) := by
    let linp : ℝ × Phase → ℝ × Pos := fun q => (cl q.1, position q.2); have hlinp : Continuous linp := (hcl.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    have hreg_fd : SoftRegularity T0 (fd N) := sun_softRegularity_fd h N; have h1 : ContinuousOn (fun p : ℝ × Pos => regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) p.1 p.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) := continuousOn_regularisedRieszField h.cutoff hreg_fd (softCutoffScale_nonneg σ N)
    have h2 : ContinuousOn (fun p : ℝ × Pos => kernelRieszField (rieszKernel 2) f p.1 p.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) := continuousOn_kernelRieszField_rieszKernel_two h.limiting.regularity; have hh := h1.sub h2
    have hfun : ((fun p : ℝ × Pos => regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) p.1 p.2) - fun p : ℝ × Pos => kernelRieszField (rieszKernel 2) f p.1 p.2) = fun p : ℝ × Pos => regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) p.1 p.2 - kernelRieszField (rieszKernel 2) f p.1 p.2 := by funext p; rfl
    rw [hfun] at hh; have hc : ContinuousOn ((fun p : ℝ × Pos => regularisedRieszField 2 χ (softCutoffScale σ N) (fd N) p.1 p.2 - kernelRieszField (rieszKernel 2) f p.1 p.2) ∘ linp) Set.univ := by
      refine ContinuousOn.comp hh hlinp.continuousOn ?_; intro q _
      exact ⟨softTimeClamp_mem h.hT0 q.1, Set.mem_univ _⟩
    simpa [Function.comp_def, linp, sun_fieldDiff, cl, kernelRieszField, regularisedRieszField] using continuousOn_univ.mp hc
  have hpair : Continuous fun q : ℝ × Phase => (((0 : Pos), sun_fieldDiff σ χ fd N f (cl q.1) (position q.2)) : Phase) := continuous_const.prodMk hW; have h := hFD.clm_apply hpair
  change Continuous fun q : ℝ × Phase => (fderiv ℝ (f (cl q.1)) q.2) ((0 : Pos), sun_fieldDiff σ χ fd N f (cl q.1) (position q.2)); exact h
lemma sun_forcing_fderiv_measurable {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (N : ℕ) : Measurable fun p : ℝ × Phase => fderiv ℝ (sun_forcingVal f (softTimeClamp T0 p.1) (sun_fieldDiff σ χ fd N f (softTimeClamp T0 p.1))) p.2 := measurable_fderiv_with_param ℝ (sun_forcing_uncurry_continuous h N)
lemma sun_flow_fderiv_measurable {T0 : ℝ} {K : Pos → Pos} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hΦ : sun_KernelSoftVlasovFrameOn K T0 g Φ) (hT0 : 0 < T0) {t : ℝ} (ht : t ∈ softTimeInterval T0) : Measurable fun p : ℝ × Phase => fderiv ℝ (fun w : Phase => Φ (softTimeClamp T0 p.1) 0 (Φ 0 t w)) p.2 := by
  let cl : ℝ → ℝ := fun s => softTimeClamp T0 s; have hcl : Continuous cl := continuous_softTimeClamp T0
  have hback : Continuous (fun w : Phase => Φ 0 t w) := by
    have hlin : ContDiffOn ℝ 1 (fun w : Phase => (t, w)) Set.univ := contDiffOn_const.prodMk contDiffOn_id; have hh := hΦ.contDiffOn_backward.comp hlin (fun w _ => ⟨ht, Set.mem_univ _⟩)
    simpa [Function.comp_def] using (contDiffOn_univ.mp hh).continuous
  have hlinmap : Continuous fun q : ℝ × Phase => (cl q.1, Φ 0 t q.2) := (hcl.comp continuous_fst).prodMk (hback.comp continuous_snd); have hfwd : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := hΦ.contDiffOn.continuousOn
  have hcomp : ContinuousOn ((fun p : ℝ × Phase => Φ p.1 0 p.2) ∘ fun q : ℝ × Phase => (cl q.1, Φ 0 t q.2)) Set.univ := ContinuousOn.comp hfwd hlinmap.continuousOn (fun q _ => ⟨softTimeClamp_mem hT0 q.1, Set.mem_univ _⟩); have hcur : Continuous (Function.uncurry fun s : ℝ => fun w : Phase => Φ (cl s) 0 (Φ 0 t w)) := by
    change Continuous fun q : ℝ × Phase => Φ (cl q.1) 0 (Φ 0 t q.2); exact continuousOn_univ.mp hcomp
  exact measurable_fderiv_with_param ℝ hcur
lemma sun_monotone_gronwall {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) : ∃ G : ℝ, 0 ≤ G ∧ ∀ {A : ℝ → ℝ}, MonotoneOn A (Set.Icc 0 T) → (∀ t ∈ Set.Icc 0 T, 0 ≤ A t) → A 0 = 0 → ∀ {d : ℝ}, 0 ≤ d → (∀ t ∈ Set.Icc 0 T, A t ≤ C * d * t + C * ∫ s in (0 : ℝ)..t, A s) → A T ≤ G * d := by
  obtain ⟨N, hNgt⟩ := exists_nat_gt (4 * C * T); have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 ≤ 4 * C * T := by positivity
    linarith
  let h : ℝ := T / (N : ℝ); have hhpos : 0 < h := div_pos hT hNpos
  have hNh : (N : ℝ) * h = T := by
    dsimp [h]; field_simp [hNpos.ne']
  have hCh : C * h ≤ 1 / 4 := by
    dsimp [h]; rw [← mul_div_assoc, div_le_iff₀ hNpos]
    nlinarith
  let P : ℝ := max 1 ((4 / 3) * C * T); have hPa1 : 1 ≤ P := le_max_left _ _
  have hP0 : 0 ≤ P := le_trans zero_le_one hPa1; refine ⟨(4 / 3) * C * T * (N : ℝ) * P ^ N, by positivity, ?_⟩
  intro A hmono hnn hA0 d hd hbd; have hInt' : ∀ a ∈ Set.Icc (0 : ℝ) T, ∀ b ∈ Set.Icc (0 : ℝ) T, IntervalIntegrable A volume a b := by
    intro a ha b hb; refine (hmono.mono ?_).intervalIntegrable
    intro x hx; rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hx; exact ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
    · rw [Set.uIcc_comm a b, Set.uIcc_of_le hba] at hx; exact ⟨le_trans hb.1 hx.1, le_trans hx.2 ha.2⟩
  have hIntLe : ∀ a ∈ Set.Icc (0 : ℝ) T, ∀ b ∈ Set.Icc (0 : ℝ) T, a ≤ b → ∫ s in a..b, A s ≤ (b - a) * A b := by
    intro a ha b hb hab; have hconst : IntervalIntegrable (fun _ : ℝ => A b) volume a b := intervalIntegrable_const
    have h := intervalIntegral.integral_mono_on hab (hInt' a ha b hb) hconst (fun s hs => hmono ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩ hb hs.2); simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  let q : ℝ := (4 / 3) * C * T * d; have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hstep : ∀ k : ℕ, k < N → A ((k : ℝ) * h) ≤ q * k * P ^ k → A (((k + 1 : ℕ) : ℝ) * h) ≤ q * (k + 1) * P ^ (k + 1) := by
    intro k hkN ih; let t : ℝ := (k : ℝ) * h
    let u : ℝ := ((k + 1 : ℕ) : ℝ) * h; have ht0 : t ∈ Set.Icc (0 : ℝ) T := by
      refine ⟨by dsimp [t]; positivity, ?_⟩
      dsimp [t]; have hk : (k : ℝ) ≤ N := by exact_mod_cast le_of_lt hkN
      calc (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk hhpos.le
        _ = T := hNh
    have hu0 : u ∈ Set.Icc (0 : ℝ) T := by
      refine ⟨by dsimp [u]; positivity, ?_⟩
      dsimp [u]; have hk : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hkN)
      calc ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk hhpos.le
        _ = T := hNh
    have htu : t ≤ u := by { dsimp [t, u]; push_cast; nlinarith [hhpos] }
    have hut : u - t = h := by dsimp [t, u]; push_cast; ring
    have hle_u := hbd u hu0; have hZero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hint01 : IntervalIntegrable A volume (0 : ℝ) t := hInt' 0 hZero t ht0; have hinttu : IntervalIntegrable A volume t u := hInt' t ht0 u hu0
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint01 hinttu; rw [← hsplit] at hle_u
    have h1 := hIntLe 0 ⟨le_rfl, hT.le⟩ t ht0 (by dsimp [t]; positivity)
    have h2 := hIntLe t ht0 u hu0 htu; have h1' : ∫ s in (0 : ℝ)..t, A s ≤ t * A t := by
      have := h1; simpa [sub_zero] using this
    have h2' : ∫ s in t..u, A s ≤ h * A u := by
      have := h2; rw [hut] at this
      exact this
    have hAu_ineq : A u ≤ C * d * T + C * T * A t + C * h * A u := by
      have hcu : C * d * u ≤ C * d * T := by
        have hcd : 0 ≤ C * d := mul_nonneg hC hd; exact mul_le_mul_of_nonneg_left hu0.2 hcd
      have hct : C * (t * A t) ≤ C * T * A t := by
        have hAt0 := hnn t ht0; have : t * A t ≤ T * A t := mul_le_mul_of_nonneg_right ht0.2 hAt0
        nlinarith [mul_nonneg hC (by linarith : 0 ≤ T * A t - t * A t)]
      have htA : t * A t ≤ T * A t := by { exact mul_le_mul_of_nonneg_right ht0.2 (hnn t ht0) }
      have hsum_le : (∫ s in (0 : ℝ)..t, A s) + (∫ s in t..u, A s) ≤ T * A t + h * A u := by linarith [h1', h2', htA]
      have hci : C * ((∫ s in (0 : ℝ)..t, A s) + (∫ s in t..u, A s)) ≤ C * (T * A t + h * A u) := mul_le_mul_of_nonneg_left hsum_le hC
      calc A u ≤ C * d * u + C * ((∫ s in (0 : ℝ)..t, A s) + (∫ s in t..u, A s)) := hle_u
        _ ≤ C * d * T + C * (T * A t + h * A u) := by { nlinarith [hcu, hci] }
        _ = C * d * T + C * T * A t + C * h * A u := by ring
    have hAu_abs : A u ≤ (4 / 3) * (C * d * T + C * T * A t) := by
      have hAu0 := hnn u hu0; have hchAu : C * h * A u ≤ (1 / 4) * A u := mul_le_mul_of_nonneg_right hCh hAu0
      nlinarith [hAu_ineq, hchAu]
    have hAt0 := hnn t ht0; have hcomb : (4 / 3) * (C * d * T + C * T * A t) ≤ q * (k + 1) * P ^ (k + 1) := by
      have hpart : (4 / 3) * (C * d * T + C * T * A t) ≤ q + P * A t := by
        have : (4 / 3) * C * T * A t ≤ (4 / 3) * C * T * (q * k * P ^ k) := by { exact mul_le_mul_of_nonneg_left ih (by positivity) }
        have hPge : (4 / 3) * C * T ≤ P := le_max_right _ _; have hAt0 := hnn t ht0
        calc (4 / 3) * (C * d * T + C * T * A t) = q + (4 / 3) * C * T * A t := by dsimp [q]; ring
          _ ≤ q + P * A t := by
              have hnncoef : 0 ≤ A t := hAt0; have := mul_le_mul_of_nonneg_right hPge hnncoef
              linarith
      have hPpow : q * k * P ^ k * P ≤ q * k * P ^ (k + 1) := by
        rw [pow_succ]
        ring_nf; exact le_rfl
      have h2 : P * A t ≤ P * (q * k * P ^ k) := mul_le_mul_of_nonneg_left ih hP0; have hstep_alg : q + P * (q * k * P ^ k) ≤ q * (k + 1) * P ^ (k + 1) := by
        have h1p : 1 ≤ P ^ (k + 1) := one_le_pow₀ hPa1; have hq1 : q ≤ q * P ^ (k + 1) := by { simpa using mul_le_mul_of_nonneg_left h1p hq0 }
        calc q + P * (q * k * P ^ k) = q + q * k * P ^ (k + 1) := by { rw [pow_succ]; ring }
          _ = q * (1 + k * P ^ (k + 1)) := by ring
          _ ≤ q * (k + 1) * P ^ (k + 1) := by
              have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have hkP : k ≤ (k + 1) * P ^ (k + 1) := by
                have : (k : ℝ) ≤ k + 1 := by linarith
                have : (k : ℝ) ≤ (k + 1) * 1 := by linarith
                exact this.trans (mul_le_mul_of_nonneg_left h1p (by positivity))
              have := mul_le_mul_of_nonneg_right hkP hq0; have hk0' : 0 ≤ q * (k + 1) := mul_nonneg hq0 (by positivity)
              nlinarith
      exact hpart.trans (by nlinarith [h2, hstep_alg])
    exact hAu_abs.trans hcomb
  have hind : ∀ k : ℕ, k ≤ N → A ((k : ℝ) * h) ≤ q * k * P ^ k := by
    intro k hk; induction k with
    | zero => simp [hA0]
    | succ k ih => have hkN : k < N := Nat.lt_of_succ_le hk; simpa [Nat.cast_add, Nat.cast_one] using hstep k hkN (ih (le_of_lt hkN))
  have hfinal := hind N le_rfl; have hNH : (N : ℝ) * h = T := hNh
  have hbound := hfinal; rw [hNH] at hbound
  calc A T ≤ q * (N : ℝ) * P ^ N := hbound
    _ = (4 / 3) * C * T * (N : ℝ) * P ^ N * d := by dsimp [q]; ring
end RieszChaos.ProofsB.SoftUniform
