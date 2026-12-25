module
public import ChaosF.Section6.Proofs.CoarseDispKernel
public import ChaosF.Section6.Proofs.CoarseScales
public import ChaosF.Section6.Proofs.CoarseSecondRows

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarseDisp_second {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (ht : t ∈ F.hor N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (‖coarseDispPrimitive F N s t z z'‖^2) ∂μ ≤
      ENNReal.ofReal (289*(max 0 (Bs 0))^2*(3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*
        charge N^2*scTau N^3*logScale N^2) := by
  let B := max 0 (Bs 0)
  let R := scRf N
  let τ := scTau N
  let q := charge N
  let L := logScale N
  have ⟨hR,hR1,hτ,hτ1,_,_,_,_,_,_,_,hL,hlog⟩ := coarse_scale_bounds N h.two
  have hCf := h.env.data.C_pos.le
  have hmass := coarseMassK_nonneg Cf cf hCf
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (u : ℝ) (hu : u ∈ F.hor N) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,hu.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,hu.2]⟩
  have hsmall' : Cf*τ^2 ≤ 1/4 := hsmall.trans (by norm_num)
  obtain ⟨M,hM,hsecond,_⟩ := coarse_kernel_second h.env.data h.env.flow hs hτ hτ1 hwin hsmall' μ K hK hμ z R hR hR1
  let I := F.hor N
  let V := Icc F.α t
  let A := fun z' => ∫⁻ u in I, ENNReal.ofReal (((R+‖(F.E.φ u s z).1-(F.E.φ u s z').1‖)^2)⁻¹)
  change ∫⁻ z', (A z')^2 ∂μ ≤ _ at hsecond
  have hB : 0 ≤ B := le_max_left _ _
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hsub : V ⊆ I := fun u hu => ⟨hu.1,hu.2.trans ht.2⟩
  have hpoint (z' : Phase) : ENNReal.ofReal ‖coarseDispPrimitive F N s t z z'‖ ≤ ENNReal.ofReal (q*τ*B)*A z' := by
    unfold coarseDispPrimitive
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hq hτ.le),ENNReal.ofReal_mul (mul_nonneg hq hτ.le)]
    have hfirst : ENNReal.ofReal ‖∫ u in V, coarseDispForce F N s z z' u‖ ≤ ENNReal.ofReal B*A z' := by
      rw [ofReal_norm]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      simp_rw [←ofReal_norm]
      refine (lintegral_mono_set hsub).trans ?_
      calc
        _ ≤ ∫⁻ u in I, ENNReal.ofReal (B*((R+‖(F.E.φ u s z).1-(F.E.φ u s z').1‖)^2)⁻¹) :=
          lintegral_mono fun u => ENNReal.ofReal_le_ofReal ((coarseDispForce_bound s P Bs T pad Cf cf h hP z z' u).trans_eq (by unfold B R; ring))
        _ = _ := by
          simp_rw [ENNReal.ofReal_mul hB]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal (q*τ)*ENNReal.ofReal ‖∫ u in V, coarseDispForce F N s z z' u‖ ≤ _
    refine (mul_le_mul_right hfirst _).trans_eq ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul (mul_nonneg hq hτ.le)]
  have hinner : 1+4*(Real.logb 2 (1/R)+2) ≤ 17*L := by change _ ≤ 17*logScale N; linarith
  have hln : 0 ≤ Real.logb 2 (1/R) := Real.logb_nonneg (by norm_num) (by exact (one_le_div hR).mpr hR1)
  have hK0 : 0 ≤ 3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2) := by positivity
  have hM' : M ≤ (3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*τ := by
    rw [hM]
    have hτ2 : τ^2 ≤ τ := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
    linarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  calc
    _ ≤ ∫⁻ z', (ENNReal.ofReal (q*τ*B)*A z')^2 ∂μ := by
      apply lintegral_mono
      intro z'
      change ENNReal.ofReal (‖coarseDispPrimitive F N s t z z'‖^2) ≤ (ENNReal.ofReal (q*τ*B)*A z')^2
      rw [ENNReal.ofReal_pow (norm_nonneg _)]
      exact pow_le_pow_left' (hpoint z') _
    _ = (ENNReal.ofReal (q*τ*B))^2 * ∫⁻ z', (A z')^2 ∂μ := by
      simp_rw [mul_pow]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    _ ≤ (ENNReal.ofReal (q*τ*B))^2 * ENNReal.ofReal (M*(1+4*(Real.logb 2 (1/R)+2))^2) := mul_le_mul_right hsecond _
    _ ≤ _ := by
      rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul hM' (pow_le_pow_left₀ (show 0 ≤ 1+4*(Real.logb 2 (1/R)+2) by positivity) hinner 2)
        (sq_nonneg _) (by positivity)
      refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
      unfold B q τ L
      ring
end ChaosF.Proofs
