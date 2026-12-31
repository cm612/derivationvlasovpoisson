module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegA
public import RieszChaos.ProofsB.ZeroSub.Zsp12A

/-! # L12 `zsp_12_static_time`: the static error of the backward kernel, uniformly in the
terminal time -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- Derivative of a kernel composed with a map of the phase pair, in the second factor. -/
theorem zsp12_fderiv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : E × E → G} {J : G × G → ℝ}
    (hJd : Differentiable ℝ J) (hΦd : Differentiable ℝ Φ) {M B : ℝ}
    (hM : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M) (x v : E) (c : G) (hB : ‖fderiv ℝ J (Φ (x, v), c)‖ ≤ B) :
    ‖fderiv ℝ (fun u : E => J (Φ (x, u), c)) v‖ ≤ B * max 1 M := by
  have h0 : HasFDerivAt (fun u : E => Φ (x, u))
      ((fderiv ℝ Φ (x, v)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    (hΦd (x, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)
  have h1 := h0.prodMk (hasFDerivAt_const (𝕜 := ℝ) c v)
  have h2 := (hJd (Φ (x, v), c)).hasFDerivAt.comp v h1
  have e : fderiv ℝ (fun u : E => J (Φ (x, u), c)) v = _ := h2.fderiv
  have hM0 : (0 : ℝ) ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
  have hL : ‖((fderiv ℝ Φ (x, v)).comp (ContinuousLinearMap.inr ℝ E E)).prod
      (0 : E →L[ℝ] G)‖ ≤ max 1 M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun u => ?_
    have hu : ‖(fderiv ℝ Φ (x, v)) (0, u)‖ ≤ max 1 M * ‖u‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have e : ‖((0 : E), u)‖ = ‖u‖ := by simp [Prod.norm_def]
      rw [e]
      exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_right _ _)) (norm_nonneg _)
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    simp only [_root_.zero_apply, norm_zero]
    exact max_le hu (mul_nonneg hM0 (norm_nonneg _))
  rw [e]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul hB hL (norm_nonneg _) ((norm_nonneg _).trans hB)

/-- Velocity gradient of a kernel composed with the backward flow. -/
theorem zsp12_grad {Φ : Phase → Phase} {J : Phase × Phase → ℝ} (hJd : Differentiable ℝ J)
    (hΦd : Differentiable ℝ Φ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M) (z z' : Phase) {B : ℝ}
    (hB : ‖fderiv ℝ J (Φ z, Φ z')‖ ≤ B) :
    ‖beG (fun a b => J (Φ a, Φ b)) z z'‖ ≤ B * max 1 M := by
  obtain ⟨x, v⟩ := z
  have hn : ‖beG (fun a b => J (Φ a, Φ b)) (x, v) z'‖ =
      ‖fderiv ℝ (fun u : Pos => J (Φ (x, u), Φ z')) v‖ :=
    LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ Pos).symm _
  rw [hn]
  exact zsp12_fderiv hJd hΦd hM x v (Φ z') hB

set_option maxHeartbeats 800000 in
/-- L12. Model: `Proofs/BackwardErrorFinal` (`bf_fub`, `bf_joint`, `bf_L1`), `BackwardErrorFub`,
`BackwardErrorQ`. -/
theorem zsp_12_static_time (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (D : LinearisedData α T f) (hχ : SmoothCutoff χ) (P : ZsbArray D F χ) (hP : ZsbRegular P)
    (hb : ZspBasic D F) (hz : ZspBack D P) (hs : ZspStaticTrunc α T F) :
    ∀ R : ℝ, ∀ hR : 0 < R, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ hN : 2 ≤ N,
      ∀ s ∈ processTimeInterval T, ∃ e : Config N → ℝ≥0∞, Measurable e ∧
        (∫⁻ z, e z ∂productLaw (F N) s N) ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1/16 : ℝ))) ∧
        ∀ z, IsCollisionFree z → ∀ t ∈ Icc s T,
          ENNReal.ofReal |beErr α (F N) s
            (zspPhys D P R hR N (le_trans one_le_two hN) s t) N z| ≤ e z := by
  intro R hR
  have hα : IsRieszExponent α :=
    ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
  have hT : 0 < T := H.hT
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  obtain ⟨CP, hCP, hPb'⟩ := hP.2.1 R hR (1 / 1024) (by norm_num) (by norm_num)
  obtain ⟨M, hM0, hM⟩ := hb.deriv
  obtain ⟨C', hC', hst⟩ := hs
  set W : ℝ := CP * max 1 M with hW
  have hW0 : 0 ≤ W := mul_nonneg hCP (le_trans zero_le_one (le_max_left _ _))
  refine ⟨T * C' * W, mul_nonneg (mul_nonneg hT.le hC') hW0, fun N hN s hsT => ?_⟩
  have hN1 : 1 ≤ N := le_trans one_le_two hN
  have hs' : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_processTimeInterval hsT
  have hs0 : 0 ≤ s := hsT.1
  have hsle : s ≤ T := hsT.2
  have htr := H.trans N hN1
  have hFc : ∀ r ∈ profileTimeInterval T, Continuous (F N r) := fun r hr => zsp2r_slice htr hr
  have hF0c : Continuous (F N 0) := hFc 0 h0
  have hF0p : ∀ z, 0 < F N 0 z := htr.positive 0 h0
  have hFsp : ∀ z, 0 < F N s z := htr.positive s hs'
  set a : ℝ := 1 / 512 with ha
  have ea : (2 : ℝ) * (1 / 1024) = a := by rw [ha]; norm_num
  have hdens : ∀ x, F N 0 (D.Φ 0 s x) = F N s x := fun x => (hb.density N hN1 s hs' x).symm
  have hprob : ∀ r ∈ profileTimeInterval T, IsProbabilityMeasure (vlasovMeasure (F N) r) := by
    intro r hr
    have hZ := H.prob N r hr
    refine ⟨?_⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ.2.1 (Eventually.of_forall hZ.1), hZ.2.2,
      ENNReal.ofReal_one]
  haveI hμ0 := hprob 0 h0
  -- the time derivative of the backward kernel
  set J : ℝ → Phase × Phase → ℝ := fun r p =>
    derivWithin (fun u => (P R hR N hN1).P s u p.1 p.2) (profileTimeInterval T) r with hJ
  clear_value J
  have hreg : ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ 1 (J t) ∧ ∀ z w : Phase,
        DifferentiableWithinAt ℝ (fun u => (P R hR N hN1).P s u z w) (profileTimeInterval T) t ∧
        |(P R hR N hN1).P s t z w| ≤ CP * F N 0 z ^ (-a) * F N 0 w ^ (-a) ∧
        |J t (z, w)| ≤ CP * F N 0 z ^ (-a) * F N 0 w ^ (-a) ∧
        ‖fderiv ℝ (J t) (z, w)‖ ≤ CP * F N 0 z ^ (-a) * F N 0 w ^ (-a) := by
    intro t ht
    have h := hPb' N hN1 s hs' t ht
    dsimp only at h
    refine ⟨by rw [hJ]; exact h.2.1, fun z w => ?_⟩
    have h' := h.2.2 z w
    have hb' := h'.2.2
    rw [ea] at hb'
    have n1 := norm_nonneg (fderiv ℝ (Function.uncurry ((P R hR N hN1).P s t)) (z, w))
    have n2 := abs_nonneg ((P R hR N hN1).P s t z w)
    have n3 := abs_nonneg (J t (z, w))
    have n4 := norm_nonneg (fderiv ℝ (J t) (z, w))
    simp only [hJ] at n3 n4 ⊢
    exact ⟨h'.2.1, by linarith, by linarith, by linarith⟩
  have hPcont : ∀ z w : Phase,
      ContinuousOn (fun u => (P R hR N hN1).P s u z w) (profileTimeInterval T) := fun z w u hu =>
    ((hreg u hu).2 z w).1.continuousWithinAt
  -- clamped time
  set ρ : ℝ → ℝ := fun r => (Set.projIcc (0 : ℝ) T hT.le r : ℝ) with hρ
  have hρc : Continuous ρ := continuous_subtype_val.comp continuous_projIcc
  have hρm : ∀ r, ρ r ∈ Icc (0 : ℝ) T := fun r => (Set.projIcc (0 : ℝ) T hT.le r).2
  have hsub : Icc (0 : ℝ) T ⊆ profileTimeInterval T := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  have hρI : ∀ r, ρ r ∈ profileTimeInterval T := fun r => hsub (hρm r)
  have hρe : ∀ r ∈ Icc (0 : ℝ) T, ρ r = r := fun r hr => by
    simp only [hρ, Set.projIcc_of_mem hT.le hr]
  -- difference quotients
  set h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hh
  have hhp : ∀ n, 0 < h n := fun n => by simp only [hh]; positivity
  have hh1 : ∀ n, h n ≤ 1 := fun n => by
    simp only [hh]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hmemI : ∀ r n, ρ r + h n ∈ profileTimeInterval T := fun r n =>
    ⟨add_nonneg (hρm r).1 (hhp n).le, add_le_add (hρm r).2 (hh1 n)⟩
  have hquot : ∀ (r : ℝ) (z w : Phase), Tendsto (fun n => (h n)⁻¹ *
        ((P R hR N hN1).P s (ρ r + h n) z w - (P R hR N hN1).P s (ρ r) z w))
      atTop (𝓝 (J (ρ r) (z, w))) := by
    intro r z w
    have eJ : J (ρ r) (z, w) =
        derivWithin (fun u => (P R hR N hN1).P s u z w) (profileTimeInterval T) (ρ r) := by
      rw [hJ]
    rw [eJ]
    have hd := (((hreg (ρ r) (hρI r)).2 z w).1).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have ht : Tendsto (fun n => ρ r + h n) atTop (𝓝[profileTimeInterval T \ {ρ r}] (ρ r)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨hmemI r n, ?_⟩⟩
      · have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (ρ r)
        rw [add_zero] at h2
        exact h2
      · have := hhp n
        simp only [mem_singleton_iff]
        intro hc
        linarith
    refine (hd.comp ht).congr fun n => ?_
    simp [slope_def_field, div_eq_inv_mul]
  set q : ℝ → Phase → Phase → ℝ := fun r x y => J (ρ r) (D.Φ 0 s x, D.Φ 0 s y) with hq
  clear_value q
  have hΦc := (hM s hs').1
  have hqC : ∀ r, ContDiff ℝ 1 (fun p : Phase × Phase => q r p.1 p.2) := by
    intro r
    rw [hq]
    exact ((hreg (ρ r) (hρI r)).1).comp ((hΦc.comp contDiff_fst).prodMk (hΦc.comp contDiff_snd))
  have hqm : ∀ z z', Measurable fun r => q r z z' := by
    intro z z'
    rw [hq]
    refine measurable_of_tendsto_metrizable
      (f := fun n r => (h n)⁻¹ *
        ((P R hR N hN1).P s (ρ r + h n) (D.Φ 0 s z) (D.Φ 0 s z') -
          (P R hR N hN1).P s (ρ r) (D.Φ 0 s z) (D.Φ 0 s z')))
      (fun n => ?_) (tendsto_pi_nhds.2 fun r => hquot r _ _)
    have h1 : Continuous fun r => (P R hR N hN1).P s (ρ r + h n) (D.Φ 0 s z) (D.Φ 0 s z') :=
      (hPcont _ _).comp_continuous (hρc.add continuous_const) (fun r => hmemI r n)
    have h2 : Continuous fun r => (P R hR N hN1).P s (ρ r) (D.Φ 0 s z) (D.Φ 0 s z') :=
      (hPcont _ _).comp_continuous hρc hρI
    exact ((h1.sub h2).const_mul _).measurable
  have hqb : ∀ r z z', |q r z z'| ≤ CP * F N s z ^ (-a) * F N s z' ^ (-a) := by
    intro r z z'
    rw [hq]
    have h1 := ((hreg (ρ r) (hρI r)).2 (D.Φ 0 s z) (D.Φ 0 s z')).2.2.1
    rwa [hdens, hdens] at h1
  have hCW : CP ≤ W := le_mul_of_one_le_right hCP (le_max_left _ _)
  have hqbW : ∀ r z z', |q r z z'| ≤ W * F N s z ^ (-a) * F N s z' ^ (-a) := fun r z z' =>
    (hqb r z z').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCW (Real.rpow_nonneg (hFsp z).le _))
      (Real.rpow_nonneg (hFsp z').le _))
  have hgb : ∀ r z z', ‖beG (q r) z z'‖ ≤ W * F N s z ^ (-a) * F N s z' ^ (-a) := by
    intro r z z'
    have h3 := ((hreg (ρ r) (hρI r)).2 (D.Φ 0 s z) (D.Φ 0 s z')).2.2.2
    rw [hdens, hdens] at h3
    have key := zsp12_grad (Φ := D.Φ 0 s) (J := J (ρ r))
      (((hreg (ρ r) (hρI r)).1).differentiable one_ne_zero)
      (hΦc.differentiable one_ne_zero) (hM s hs').2 z z' h3
    have eq : q r = fun a b => J (ρ r) (D.Φ 0 s a, D.Φ 0 s b) := by rw [hq]
    rw [eq]
    refine key.trans (le_trans ?_ (le_of_eq (show
      CP * max 1 M * F N s z ^ (-a) * F N s z' ^ (-a) =
        W * F N s z ^ (-a) * F N s z' ^ (-a) by rw [hW])))
    exact le_of_eq (by ring)
  have hsym : ∀ r z z', q r z z' = q r z' z := by
    intro r z z'
    rw [hq, hJ]
    exact derivWithin_congr
      (fun u hu => (P R hR N hN1).symmetric s hs' u hu _ _)
      ((P R hR N hN1).symmetric s hs' (ρ r) (hρI r) _ _)
  -- the weights
  have hfin0 : Integrable (fun w => F N 0 w ^ (-a)) (vlasovMeasure (F N) 0) := by
    obtain ⟨c, hc, h'⟩ := hb.weight a (by rw [ha]; norm_num) (by rw [ha]; norm_num)
    refine ⟨(hF0c.measurable.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun w => Real.rpow_nonneg (hF0p w).le _)]
    exact lt_of_le_of_lt (h' N hN1 0 h0).1 hc
  -- centring of the time derivative
  have hcentJ : ∀ (r : ℝ) (z : Phase),
      ∫ w, J (ρ r) (z, w) ∂(vlasovMeasure (F N) 0) = 0 := by
    intro r z
    have hPsl : ∀ u ∈ profileTimeInterval T, Continuous fun w => (P R hR N hN1).P s u z w :=
      fun u hu => (hP.1 R hR N hN1).comp_continuous
        (f := fun w : Phase => ((s, u), (z, w)))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun w => ⟨⟨hs', hu⟩, mem_univ _⟩)
    have hPi : ∀ u ∈ profileTimeInterval T,
        Integrable (fun w => (P R hR N hN1).P s u z w) (vlasovMeasure (F N) 0) := by
      intro u hu
      refine (hfin0.const_mul (CP * F N 0 z ^ (-a))).mono' (hPsl u hu).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]
      exact ((hreg u hu).2 z w).2.1
    have hz0 : ∀ n, ∫ w, (h n)⁻¹ * ((P R hR N hN1).P s (ρ r + h n) z w -
        (P R hR N hN1).P s (ρ r) z w) ∂(vlasovMeasure (F N) 0) = 0 := by
      intro n
      rw [integral_const_mul, integral_sub (hPi _ (hmemI r n)) (hPi _ (hρI r)),
        ((P R hR N hN1).centred s hs' _ (hmemI r n)).1 z,
        ((P R hR N hN1).centred s hs' _ (hρI r)).1 z, sub_self, mul_zero]
    have hlim := tendsto_integral_of_dominated_convergence (μ := vlasovMeasure (F N) 0)
      (F := fun n w => (h n)⁻¹ * ((P R hR N hN1).P s (ρ r + h n) z w -
        (P R hR N hN1).P s (ρ r) z w))
      (f := fun w => J (ρ r) (z, w)) (fun w => CP * F N 0 z ^ (-a) * F N 0 w ^ (-a))
      (fun n => (((hPsl _ (hmemI r n)).sub (hPsl _ (hρI r))).const_mul _).aestronglyMeasurable)
      (hfin0.const_mul _)
      (fun n => Eventually.of_forall fun w => by
        have hmv := Convex.norm_image_sub_le_of_norm_derivWithin_le
          (s := profileTimeInterval T) (f := fun u => (P R hR N hN1).P s u z w)
          (C := CP * F N 0 z ^ (-a) * F N 0 w ^ (-a))
          (fun u hu => ((hreg u hu).2 z w).1)
          (fun u hu => by
            have h := ((hreg u hu).2 z w).2.2.1
            rw [hJ] at h
            rw [Real.norm_eq_abs]
            exact h)
          (convex_Icc _ _) (hρI r) (hmemI r n)
        rw [add_sub_cancel_left, Real.norm_of_nonneg (hhp n).le] at hmv
        rw [norm_mul, norm_inv, Real.norm_of_nonneg (hhp n).le]
        rw [inv_mul_le_iff₀ (hhp n), mul_comm (h n)]
        exact hmv)
      (Eventually.of_forall fun w => hquot r z w)
    simp only [hz0] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)
  have hcent : ∀ r z, ∫ z', q r z z' ∂(vlasovMeasure (F N) s) = 0 := by
    intro r z
    rw [hq]
    have hpush := hb.push N hN1 s hs' 0 h0
    have hm : Continuous fun w => J (ρ r) (D.Φ 0 s z, w) :=
      ((hreg (ρ r) (hρI r)).1).continuous.comp (continuous_const.prodMk continuous_id)
    have e := integral_map (μ := vlasovMeasure (F N) s) (φ := D.Φ 0 s)
      hpush.measurable.aemeasurable (f := fun w => J (ρ r) (D.Φ 0 s z, w))
      hm.aestronglyMeasurable
    rw [hpush.map_eq] at e
    exact e.symm.trans (hcentJ r _)
  -- data of the time integration
  obtain ⟨c1, hc1, w1⟩ := hb.weight a (by rw [ha]; norm_num) (by rw [ha]; norm_num)
  obtain ⟨c2, hc2, w2⟩ := hb.weight (a + a) (by rw [ha]; norm_num) (by rw [ha]; norm_num)
  obtain ⟨Cψ, hCψ, hψ⟩ := H.score a (by rw [ha]; norm_num) (by rw [ha]; norm_num)
  obtain ⟨CE, hCE, hE⟩ := H.field
  have d : Zsp12Data α a (F N) s q :=
    { alpha := hα
      prob := hprob s hs'
      Fc := hFc s hs'
      Fpos := hFsp
      Cψ := Cψ
      Cψ0 := hCψ
      score := (hψ N hN1 s hs').1
      scorem := H.score_meas N hN1 s hs'
      M := CE
      M0 := hCE
      field := fun x => (hE N hN1 s hs' x).1
      fieldm := H.field_meas N hN1 s hs'
      c := c1 + c2
      ctop := ENNReal.add_lt_top.2 ⟨hc1, hc2⟩
      w1 := (w1 N hN1 s hs').1.trans le_self_add
      w2 := (w2 N hN1 s hs').1.trans le_add_self
      row1 := fun g hg x => ((w1 N hN1 s hs').2 g hg x).trans (mul_le_mul_left le_self_add _)
      row2 := fun g hg x => ((w2 N hN1 s hs').2 g hg x).trans (mul_le_mul_left le_add_self _)
      diff := hqC
      meas := hqm
      B := W
      B0 := hW0
      bound := hqbW
      gbound := hgb }
  -- the fundamental theorem of calculus in the terminal time
  have hftc : ∀ t ∈ Icc s T,
      zspPhys D P R hR N hN1 s t = fun x y => ∫ r in Ioc s t, q r x y := by
    intro t ht
    funext x y
    have ht0 : t ∈ Icc (0 : ℝ) T := ⟨hs0.trans ht.1, ht.2⟩
    have hsubI : Icc s t ⊆ profileTimeInterval T := fun u hu =>
      hsub ⟨hs0.trans hu.1, hu.2.trans ht.2⟩
    have hint : IntervalIntegrable (fun r => q r x y) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact Integrable.mono' (integrable_const (W * F N s x ^ (-a) * F N s y ^ (-a)))
        (hqm x y).aestronglyMeasurable
        (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hqbW r x y)
    have hderiv : ∀ u ∈ Ioo s t, HasDerivAt
        (fun u => (P R hR N hN1).P s u (D.Φ 0 s x) (D.Φ 0 s y)) (q u x y) u := by
      intro u hu
      have hu0 : u ∈ Icc (0 : ℝ) T := ⟨hs0.trans hu.1.le, hu.2.le.trans ht.2⟩
      have h1 := (((hreg u (hsub hu0)).2 (D.Φ 0 s x) (D.Φ 0 s y)).1).hasDerivWithinAt
      have h2 := h1.hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt hs0 hu.1)
        (by linarith [hu.2, ht.2]))
      simp only [hq, hJ, hρe u hu0]
      exact h2
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hPcont _ _).mono hsubI) hderiv hint
    have hss := (hz R hR N hN1 s hs').1 (D.Φ 0 s x) (D.Φ 0 s y)
    rw [hss, sub_zero, intervalIntegral.integral_of_le ht.1] at key
    exact key.symm
  -- the majorant
  have hmeas := zsp12_measurable d N
  have hJm : Measurable (fun p : Config N × ℝ => ‖beErr α (F N) s (q p.2) N p.1‖ₑ) :=
    (Measurable.comp (g := fun p : ℝ × Config N => beErr α (F N) s (q p.1) N p.2)
      (f := Prod.swap) hmeas measurable_swap).enorm
  refine ⟨fun z => ∫⁻ r in Ioc s T, ‖beErr α (F N) s (q r) N z‖ₑ,
    hJm.lintegral_prod_right', ?_, ?_⟩
  · have hmF : Measurable (F N s) := (hFc s hs').measurable
    haveI : SigmaFinite (volume : Measure (Config N)) := RieszChaos.sigmaFinite_volume_config N
    haveI : SFinite (productLaw (F N) s N) := by
      rw [productLaw_eq_withDensity hmF]
      infer_instance
    have hA0 : 0 ≤ C' * W * (N : ℝ) ^ (-(1/16 : ℝ)) :=
      mul_nonneg (mul_nonneg hC' hW0) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    rw [lintegral_lintegral_swap hJm.aemeasurable]
    have hr : ∀ r ∈ Ioc s T, ∫⁻ z, ‖beErr α (F N) s (q r) N z‖ₑ ∂productLaw (F N) s N ≤
        ENNReal.ofReal (C' * W * (N : ℝ) ^ (-(1/16 : ℝ))) := by
      intro r _
      have h1 := hst N hN s hsT (q r) W hW0 (hsym r) (hqC r)
        (fun z z' => by
          have e : (-(1/512 : ℝ)) = -a := by rw [ha]
          rw [e]
          exact ⟨hqbW r z z', hgb r z z'⟩)
        (hcent r)
      rw [← ofReal_integral_norm_eq_lintegral_enorm h1.1]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [Real.norm_eq_abs] using h1.2
    calc ∫⁻ r in Ioc s T, ∫⁻ z, ‖beErr α (F N) s (q r) N z‖ₑ ∂productLaw (F N) s N
        ≤ ∫⁻ _r in Ioc s T, ENNReal.ofReal (C' * W * (N : ℝ) ^ (-(1/16 : ℝ))) :=
          setLIntegral_mono' measurableSet_Ioc hr
      _ = ENNReal.ofReal (C' * W * (N : ℝ) ^ (-(1/16 : ℝ))) * ENNReal.ofReal (T - s) := by
          rw [setLIntegral_const, Real.volume_Ioc]
      _ = ENNReal.ofReal (C' * W * (N : ℝ) ^ (-(1/16 : ℝ)) * (T - s)) := by
          rw [ENNReal.ofReal_mul hA0]
      _ ≤ ENNReal.ofReal (T * C' * W * (N : ℝ) ^ (-(1/16 : ℝ))) :=
          ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_left (show T - s ≤ T by linarith) hA0
            linarith [this])
  · intro z _ t ht
    rw [hftc t ht, (zsp12_fub d s t N z).2, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    exact lintegral_mono_set (Ioc_subset_Ioc_right ht.2)

end RieszChaos.ProofsB
