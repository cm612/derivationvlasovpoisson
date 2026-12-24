module
public import ChaosF.Section7.SignedDefs
public import ChaosF.Section6.Proofs.CoarseFirstRows
public import ChaosF.Section6.Proofs.CoarseSecondRows
public import ChaosF.Section6.Proofs.GuardIntegrals

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- The symmetric suffix weight depends only on the two coarse marks. -/
noncomputable def signedSuffixH (F : Pred) {N : ℕ} (L : Restart N) (z z' : Phase) : ℝ :=
  min 1 (charge N*scTau N*
    ∫ t in Icc L.I.b L.T', ((scRf N+‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖)^3)⁻¹)

theorem signed_suffixH_eq (F : Pred) {N : ℕ} (L : Restart N) (Zh : Config N) (i k : Fin N) :
    Hw F L Zh i k = signedSuffixH F L (Zh i) (Zh k) := rfl

theorem signed_suffixH_symm (F : Pred) {N : ℕ} (L : Restart N) (z z' : Phase) :
    signedSuffixH F L z z'=signedSuffixH F L z' z := by
  unfold signedSuffixH
  simp_rw [norm_sub_rev ((F.E.φ _ L.I.a z).1) ((F.E.φ _ L.I.a z').1)]

theorem signed_suffixH_nonneg (F : Pred) {N : ℕ} (L : Restart N) (z z' : Phase) :
    0 ≤  signedSuffixH F L z z' := by
  unfold signedSuffixH
  apply le_min zero_le_one
  apply mul_nonneg (by unfold scTau charge powScale; positivity)
  exact integral_nonneg fun _ => by unfold scRf powScale; positivity

/-- First fixed-mark moment of the suffix weight. The full-interval
inverse-cube estimate pays only a logarithm, and by symmetry the fixed
mark can be either vertex, without any velocity cutoff. -/
theorem signed_suffixH_first {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤  pad/2) (hwin : Icc L.I.b L.T'⊆Icc F.α F.θ)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (signedSuffixH F L z z') ∂μ  ≤ 
      ENNReal.ofReal (charge N*scTau N^2*
        (8*K*coarseMassK Cf cf*(Real.logb 2 (1/scRf N)+2)+1)) := by
  refine (lintegral_mono fun z' => ENNReal.ofReal_le_ofReal ?_).trans
    (coarseB_mean L.I.a P Bs T pad Cf cf h hpad μ K hK hμ z)
  unfold signedSuffixH coarseB
  apply (min_le_right _ _).trans
  let i : Fin N := ⟨0, by have := h.two; omega⟩
  let j : Fin N := ⟨1, by have := h.two; omega⟩
  have hji : j ≠ i := by
    intro he
    have hh := congrArg Fin.val he
    change (1 : ℕ) = 0 at hh
    omega
  let Z : Config N := fun k => if k=i then z else z'
  have hZ0 : Z i=z := if_pos rfl
  have hZ1 : Z j=z' := if_neg hji
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hi := guard_B_int L.I.a Z P Bs T pad Cf cf h i j hR
  simp only [Pred.rel,Prod.fst_sub,Pred.path,hZ0,hZ1] at hi
  apply mul_le_mul_of_nonneg_left _ (by unfold scTau charge powScale; positivity)
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun _ hu => hwin hu)

/-- The diagonal source term uses the two-time occupation estimate. In
the normalization of the manuscript its size is (q τ^2 g), not the
square of the one-time logarithmic moment. -/
theorem signed_suffixH_second {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (hτ1 : scTau N ≤ 1) (hsmall : Cf*scTau N^2 ≤ 1/4)
    (hwin : Icc L.I.b L.T' ⊆ Icc F.α F.θ)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a) (z : Phase)
    (hr : 0<scRf N) (hr₁ : scRf N ≤ 1) (hτ : 0<scTau N) :
    ∫⁻ z', ENNReal.ofReal ((signedSuffixH F L z z')^2) ∂μ  ≤ 
      ENNReal.ofReal ((3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*
        17^2*charge N*scTau N^2*gg N) := by
  let I := F.hor N
  let q := charge N
  let τ := scTau N
  let r := scRf N
  let W := fun (z' : Phase) u => ((r+‖(F.E.φ u L.I.a z).1-(F.E.φ u L.I.a z').1‖)^3)⁻¹
  let C := 3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)
  have hs : L.I.a∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,h.mem.1,h.env.data.pad_pos],
      by linarith [h.ok.stop,h.mem.2,h.env.data.pad_pos]⟩
  have hI : I⊆paddedWindow F.E.T pad := fun u hu =>
    ⟨by linarith [h.ok.start,hu.1,h.env.data.pad_pos],
      by linarith [h.ok.stop,h.ok.order,hu.2,h.env.data.pad_pos]⟩
  have hsub : Icc L.I.b L.T'⊆I := hwin.trans (Icc_subset_Icc le_rfl (by linarith [h.ok.length]))
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hqτ : 0 ≤ q*τ := mul_nonneg hq hτ.le
  have hW (z' : Phase) : IntegrableOn (W z') I := by
    have hc (z₀ : Phase) : ContinuousOn (fun t => (F.E.φ t L.I.a z₀).1) I :=
      (show ContinuousOn (fun t => F.E.φ t L.I.a z₀) I from fun u hu =>
        (h.env.flow.deriv L.I.a hs u (hI hu) z₀).continuousAt.continuousWithinAt).fst
    exact (((continuousOn_const.add (((hc z).sub (hc z')).norm)).pow 3).inv₀
      (fun u _ => pow_ne_zero _ (add_pos_of_pos_of_nonneg hr (norm_nonneg _)).ne')).integrableOn_Icc
  have hWn (z' : Phase) (u : ℝ) : 0 ≤ W z' u := by unfold W; positivity
  have hwI (z' : Phase) :
      signedSuffixH F L z z' ≤ q*τ*∫ u in I, W z' u := by
    unfold signedSuffixH
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
       (setIntegral_mono_set (hW z') (Filter.Eventually.of_forall (hWn z'))
        (Filter.Eventually.of_forall fun _ hu => hsub hu)) hqτ)
  obtain ⟨L₀,hL₀,_,hL₂⟩ := coarse_kernel_second h.env.data h.env.flow hs hτ hτ1 hI hsmall μ K hK hμ z r hr hr₁
  have heq (z' : Phase) :
      ENNReal.ofReal ((q*τ*∫ u in I, W z' u)^2) =
        ENNReal.ofReal ((q*τ)^2)*(∫⁻ u in I, ENNReal.ofReal (W z' u))^2 := by
    rw [mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow
      (integral_nonneg_of_ae (Filter.Eventually.of_forall (hWn z'))),
      ofReal_integral_eq_lintegral_ofReal (hW z') (Filter.Eventually.of_forall (hWn z'))]
  have hcap : L₀ ≤ (C+1)*τ := by
    rw [hL₀]
    change C*τ+τ^2 ≤ (C+1)*τ
    nlinarith [mul_le_of_le_one_right hτ.le hτ1]
  calc
    _ ≤ ∫⁻ z', ENNReal.ofReal ((q*τ*∫ u in I, W z' u)^2) ∂μ :=
      lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (signed_suffixH_nonneg F L z z') (hwI z') 2)
    _ = ENNReal.ofReal ((q*τ)^2) * ∫⁻ z', (∫⁻ u in I, ENNReal.ofReal (W z' u))^2 ∂μ := by
      simp_rw [heq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ((q*τ)^2) * ENNReal.ofReal (L₀*(17/r)^2) :=
      mul_le_mul_of_nonneg_left hL₂ bot_le
    _ ≤ _ := by
      rw [←ENNReal.ofReal_mul (sq_nonneg (q*τ))]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcap (sq_nonneg (17/r)))
        (sq_nonneg (q*τ))).trans_eq ?_
      change _ = (C+1)*17^2*q*τ^2*(q*τ/r^2)
      field_simp


end ChaosF.S7
