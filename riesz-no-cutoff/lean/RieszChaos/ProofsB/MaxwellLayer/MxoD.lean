module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxoA
public import RieszChaos.ProofsB.MaxwellLayer.MxoB
public import RieszChaos.ProofsB.MaxwellLayer.MxoC
public import RieszChaos.ProofsB.VarSup.OverlapError
public import RieszChaos.ProofsB.VarSup.OverlapFlow
public import RieszChaos.ProofsB.VarSup.OverlapVersion
public import RieszChaos.ProofsB.VarSup.OverlapFTC
public import RieszChaos.ProofsB.VarSup.OverlapSteps

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

variable {T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
  {P : ℝ → Config N → ℝ} {C r : ℝ}


lemma mxo_overlap_exp_bound {x C : ℝ} (h : |x| ≤ C) :
    |Real.exp x - 1| ≤ Real.exp C * |x| := by
  have hx : x ∈ Iic C := (le_abs_self x).trans h
  have h0 : (0 : ℝ) ∈ Iic C := (abs_nonneg x).trans h
  have hm := (convex_Iic C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    (fun y (hy : y ∈ Iic C) => by
      rw [Real.norm_of_nonneg (Real.exp_pos y).le]
      exact Real.exp_le_exp.mpr hy) h0 hx
  simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using hm

variable {T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
  {P : ℝ → Config N → ℝ} {C r : ℝ}

theorem mxo_overlap_error (hf : PolyProfile T f) (hS : IsRieszParticleFlow 2 S)
    (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw f r N)]
    (hb : ∀ Z, |P r Z| ≤ C) (hi : Integrable (P r) (productLaw f r N)) :
    Integrable (fun z => varSupCorrected f S P r z - varSupOverlapWeight f S r z)
      (initialProductLaw (f 0) N) ∧
    (∫ z, |varSupCorrected f S P r z - varSupOverlapWeight f S r z| ∂initialProductLaw (f 0) N) ≤
      Real.exp C * ∫ y, |P r y| ∂productLaw f r N := by
  let g (y : Config N) := Real.exp (P r y) - 1
  have hbound (y : Config N) : |g y| ≤ Real.exp C * |P r y| := mxo_overlap_exp_bound (hb y)
  have hgi : Integrable g (productLaw f r N) :=
    (hi.abs.const_mul (Real.exp C)).mono'
      ((Real.continuous_exp.measurable.comp_aemeasurable hi.aemeasurable).sub
        aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hbound y)
  have he (z : Config N) : varSupOverlapWeight f S r z * g (S r z) =
      varSupCorrected f S P r z - varSupOverlapWeight f S r z := by
    dsimp only [g, varSupCorrected, varSupOverlapWeight]
    rw [mul_sub, mul_one, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  have habs (z : Config N) : varSupOverlapWeight f S r z * |g (S r z)| =
      |varSupCorrected f S P r z - varSupOverlapWeight f S r z| := by
    have hL : 0 < varSupOverlapWeight f S r z := Real.exp_pos _
    rw [← he z, abs_mul (varSupOverlapWeight f S r z) (g (S r z)), abs_of_pos hL]
  refine ⟨(mxo_overlap_weighted hf hS hr hgi).1.congr (Eventually.of_forall he), ?_⟩
  calc
    _ = ∫ y, |g y| ∂productLaw f r N :=
      (integral_congr_ae (Eventually.of_forall habs)).symm.trans
        (mxo_overlap_weighted hf hS hr hgi.abs).2
    _ ≤ ∫ y, Real.exp C * |P r y| ∂productLaw f r N :=
      integral_mono hgi.abs (hi.abs.const_mul _) hbound
    _ = _ := integral_const_mul _ _

theorem mxo_overlap_residual (hf : PolyProfile T f) (hS : IsRieszParticleFlow 2 S)
    (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw f r N)]
    (hb : ∀ Z, |P r Z| ≤ C) (hm : Measurable (P r))
    (hi : Integrable (varSupResidualAt T f S P r) (productLaw f r N))
    (hv : Integrable (varSupSelfField (N := N) f r) (productLaw f r N)) :
    Integrable (varSupCorrectedDeriv T f S P r) (initialProductLaw (f 0) N) ∧
    (∫ z, |varSupCorrectedDeriv T f S P r z| ∂initialProductLaw (f 0) N) ≤
      Real.exp C * ((∫ y, |varSupResidualAt T f S P r y| ∂productLaw f r N) +
        ∫ y, |varSupSelfField (N := N) f r y| ∂productLaw f r N) := by
  let R := varSupResidualAt T f S P r
  let V := varSupSelfField (N := N) f r
  let g (y : Config N) := Real.exp (P r y) * (R y - V y)
  have hbound (y : Config N) : |g y| ≤ Real.exp C * (|R y| + |V y|) := by
    rw [show g y = Real.exp (P r y) * (R y - V y) from rfl,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hb y)))
      (by simpa only [Real.norm_eq_abs] using norm_sub_le (R y) (V y))
      (abs_nonneg _) (Real.exp_pos _).le
  have hgi : Integrable g (productLaw f r N) :=
    ((hi.abs.add hv.abs).const_mul (Real.exp C)).mono'
      ((Real.continuous_exp.measurable.comp hm).aemeasurable.mul
        (hi.aemeasurable.sub hv.aemeasurable)).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound y)
  have he (z : Config N) : varSupOverlapWeight f S r z * g (S r z) = varSupCorrectedDeriv T f S P r z := by
    dsimp only [g, varSupOverlapWeight, varSupCorrectedDeriv, varSupCorrected, R, V]
    rw [← mul_assoc, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  have habs (z : Config N) : varSupOverlapWeight f S r z * |g (S r z)| =
      |varSupCorrectedDeriv T f S P r z| := by
    have hL : 0 < varSupOverlapWeight f S r z := Real.exp_pos _
    rw [← he z, abs_mul (varSupOverlapWeight f S r z) (g (S r z)), abs_of_pos hL]
  refine ⟨(mxo_overlap_weighted hf hS hr hgi).1.congr (Eventually.of_forall he), ?_⟩
  calc
    _ = ∫ y, |g y| ∂productLaw f r N :=
      (integral_congr_ae (Eventually.of_forall habs)).symm.trans
        (mxo_overlap_weighted hf hS hr hgi.abs).2
    _ ≤ ∫ y, Real.exp C * (|R y| + |V y|) ∂productLaw f r N :=
      integral_mono hgi.abs ((hi.abs.add hv.abs).const_mul _) hbound
    _ = _ := by
      rw [integral_const_mul, integral_add hi.abs hv.abs]

theorem mxo_overlap_flow {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) (hN : 0 < N)
    {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    (hm : Measurable (Function.uncurry P)) {s t C : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hC : 0 ≤ C)
    (hb : ∀ r ∈ Ioo 0 T,
      Integrable (varSupCorrectedDeriv T f S P r) (initialProductLaw (f 0) N) ∧
      (∫ z, |varSupCorrectedDeriv T f S P r z| ∂initialProductLaw (f 0) N) ≤ C) :
    Integrable (fun z => varSupCorrected f S P t z - varSupCorrected f S P s z)
      (initialProductLaw (f 0) N) ∧
      (∫ z, |varSupCorrected f S P t z - varSupCorrected f S P s z|
        ∂initialProductLaw (f 0) N) ≤ (t - s) * C := by
  let μ := initialProductLaw (f 0) N
  have : IsProbabilityMeasure μ := mxo_isProb_init hf N
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hfin := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hfree : ∀ᵐ z ∂μ, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro z hz
    by_contra hn
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hn)
  have hmeas (r : ℝ) (hr : r ∈ Icc 0 T) : Measurable (varSupCorrected f S P r) :=
    mxo_corrected_measurable hf hS hm ⟨hr.1, by linarith [hr.2]⟩
  obtain ⟨H, hH, hHeq⟩ := varSup_overlap_version hf.hT (EcS.ecs_measurableSet_free N)
    (varSupCorrected f S P) (varSupCorrectedDeriv T f S P) hmeas
    (fun z hz => (mxo_overlap_path hf hS hN hP hz).1)
    (fun z hz => (mxo_overlap_path hf hS hN hP hz).2)
  refine varSup_overlap_ftc (μ := μ) hs hst ht hC (varSupCorrected f S P) H hH ?_ ?_ ?_
  · exact hfree.mono fun z hz => (mxo_overlap_path hf hS hN hP hz).1
  · filter_upwards [hfree] with z hz
    intro r hr
    rw [hHeq z hz r hr]
    exact (mxo_overlap_path hf hS hN hP hz).2 r hr
  · intro r hr
    have heq : varSupCorrectedDeriv T f S P r =ᵐ[μ] H r :=
      hfree.mono fun z hz => (hHeq z hz r hr).symm
    refine ⟨(hb r hr).1.congr heq, ?_⟩
    rw [← integral_congr_ae (heq.mono fun _ hz => congrArg abs hz)]
    exact (hb r hr).2

end RieszChaos.ProofsB.Mxw
