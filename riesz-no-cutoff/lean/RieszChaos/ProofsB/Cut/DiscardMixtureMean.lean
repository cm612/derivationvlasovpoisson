module

public import RieszChaos.ProofsB.Cut.DiscardField
public import RieszChaos.ProofsB.Cut.DiscardWeightedRows
public import RieszChaos.ProofsB.Cut.MixBracket
public import RieszChaos.ProofsB.Cut.CoulSliceField
public import RieszChaos.ProofsB.Cut.MixFlat
public import RieszChaos.ProofsB.Cut.MixGrowth
public import RieszChaos.ProofsB.Cut.SymbolVelocity
public import RieszChaos.ProofsB.S2.S2CondMCore

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

/-- Velocity form of the density decay of a mixture trial. -/
theorem cut_mix_vel_decay (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ B ≥ 0, ∀ N t, t ∈ profileTimeInterval D.T → ∀ z : Phase,
      0 ≤ D.F N t z ∧ D.F N t z ≤ B * (1 + ‖velocity z‖ ^ 2) ^ (-(4:ℝ)) := by
  obtain ⟨B, hB, H⟩ := cut_mix_density_bracket D hm 8
  refine ⟨B, hB, fun N t ht z => ?_⟩
  obtain ⟨hp, hb⟩ := H N t ht z
  refine ⟨hp, ?_⟩
  have hpos := japaneseBracket_pos z
  have e : japaneseBracket z ^ (-((8:ℕ):ℝ)) = (japaneseBracket z ^ 8)⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [e] at hb
  have h8 : japaneseBracket z ^ 8 * D.F N t z ≤ B := by
    calc japaneseBracket z ^ 8 * D.F N t z
        ≤ japaneseBracket z ^ 8 * (B * (japaneseBracket z ^ 8)⁻¹) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = B := by field_simp
  exact cut_symbol_decay_velocity (x := z.1) (v := z.2) hB h8

/-- Lipschitz bound of a slice along the spatial variable, from a uniform bound on
the spatial derivative. -/
theorem cut_slice_lipschitz {F : Phase → ℝ} (hF : Differentiable ℝ F) {c : ℝ} (v x y : Pos)
    (hb : ∀ u : Pos, ‖fderiv ℝ F (u, v)‖ ≤ c) :
    ‖F (x, v) - F (y, v)‖ ≤ c * ‖x - y‖ := by
  let g : Pos → ℝ := fun u => F (u, v)
  have hg (u : Pos) :
      HasFDerivAt g ((fderiv ℝ F (u, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) u := by
    have hpair : HasFDerivAt (fun u : Pos => (u, v)) (ContinuousLinearMap.inl ℝ Pos Pos) u := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) v u)
      have e : (ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos) =
          ContinuousLinearMap.inl ℝ Pos Pos := ContinuousLinearMap.ext fun x => by simp
      rw [e] at h
      exact h
    exact (hF (u, v)).hasFDerivAt.comp u hpair
  have hbd (u : Pos) (_ : u ∈ (univ : Set Pos)) : ‖fderiv ℝ g u‖ ≤ c := by
    rw [(hg u).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ F (u, v))
      (ContinuousLinearMap.inl ℝ Pos Pos)).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)).trans
      (hb u)
  exact (convex_univ : Convex ℝ (univ : Set Pos)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => (hg u).differentiableAt) hbd (mem_univ y) (mem_univ x)

/-- The spatial density of a mixture trial is Lipschitz, with power growth in the particle
number of arbitrarily small exponent. -/
theorem cut_mix_lip (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ A ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ x y : Pos,
      ‖spatialDensity (D.F N) t x - spatialDensity (D.F N) t y‖ ≤
        A * (N:ℝ)^ε * ‖x - y‖ := by
  obtain ⟨B, hB, hdec⟩ := cut_mix_vel_decay D hm
  obtain ⟨A, hA, H⟩ := cut_mix_density_ratios D hm (ε := 2*ε) (by linarith)
  have hI : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4:ℝ)) :=
    integral_nonneg fun v => by positivity
  refine ⟨A*B*(∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4:ℝ))), mul_nonneg (mul_nonneg hA hB) hI,
    ?_⟩
  filter_upwards [H] with N hN
  intro t ht x y
  have hε2 : (2*ε)/2 = ε := by ring
  have hd1 : ∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ (A*(N:ℝ)^ε) * D.F N t z := by
    intro z
    have h := (hN t ht).2.2.1 z
    rw [hε2] at h
    exact h
  have hcd : ContDiff ℝ 2 (D.F N t) := (hN t ht).1
  have hdiff : Differentiable ℝ (D.F N t) := hcd.differentiable (by norm_num)
  have hcont : Continuous (D.F N t) := hcd.continuous
  have hAN : 0 ≤ A*(N:ℝ)^ε := mul_nonneg hA (by positivity)
  have hint (u : Pos) : Integrable (fun v : Pos => D.F N t (u, v)) := by
    refine (s2_integrable_vel_majorant.const_mul B).mono' ?_ (ae_of_all _ fun v => ?_)
    · exact (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hdec N t ht (u, v)).1]
      exact (hdec N t ht (u, v)).2
  have hsl (x y : Pos) (v : Pos) : ‖D.F N t (x, v) - D.F N t (y, v)‖ ≤
      (A*(N:ℝ)^ε) * (B * (1 + ‖v‖ ^ 2) ^ (-(4:ℝ))) * ‖x - y‖ := by
    refine (cut_slice_lipschitz hdiff v x y
      (c := (A*(N:ℝ)^ε) * (B * (1 + ‖v‖ ^ 2) ^ (-(4:ℝ))))
      fun u => (hd1 (u, v)).trans ?_).trans (le_of_eq (by ring))
    exact mul_le_mul_of_nonneg_left (hdec N t ht (u, v)).2 hAN
  unfold spatialDensity
  rw [← integral_sub (hint x) (hint y)]
  calc ‖∫ v : Pos, (D.F N t (x, v) - D.F N t (y, v))‖
      ≤ ∫ v : Pos, (A*(N:ℝ)^ε*B*‖x - y‖) * (1 + ‖v‖ ^ 2) ^ (-(4:ℝ)) := by
        refine norm_integral_le_of_norm_le (s2_integrable_vel_majorant.const_mul _)
          (ae_of_all _ fun v => ?_)
        refine (hsl x y v).trans (le_of_eq ?_)
        ring
    _ = (A*B*(∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4:ℝ)))) * (N:ℝ)^ε * ‖x - y‖ := by
        rw [integral_const_mul]
        ring

/-- The mean-value bound for the discarded field of a density whose spatial density is
Lipschitz and whose velocity tail is integrable. -/
theorem cut_mix_field_bound {α : ℝ} (hα : IsRieszExponent α) (hα₂ : α ≤ 2)
    (f : ℝ → Phase → ℝ) {s : ℝ} (hfm : Measurable (f s)) (hf0 : ∀ z, 0 ≤ f s z)
    {B : ℝ} (hfb : ∀ z, f s z ≤ B * (1 + ‖velocity z‖ ^ 2) ^ (-(4:ℝ)))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hRp : 0 < R) (hR : 2*R ≤ 1)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : Pos, ‖spatialDensity f s x - spatialDensity f s y‖ ≤ L*‖x-y‖)
    (x : Pos) :
    let K := cut_discard_force α χ R
    Integrable (fun w : Phase => K (x - position w)) (vlasovMeasure f s) ∧
      ‖∫ w : Phase, K (x - position w) ∂vlasovMeasure f s‖ ≤
        (L * (16 * Real.pi / (3-α))) * R^2 := by
  intro K
  obtain ⟨hKi, hWi, hMom⟩ := cut_discard_force_moment hα hα₂ hχ hRp hR
  have hm := cut_discard_force_meas hχ α hRp
  have hprod : Integrable (fun z : Phase => ‖K (x - position z)‖ *
      (B * (1 + ‖velocity z‖ ^ 2) ^ (-(4:ℝ)))) (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    exact (hKi.norm.comp_sub_left x).mul_prod (s2_integrable_vel_majorant.const_mul B)
  have hI : Integrable (fun z : Phase => f s z • K (x - position z))
      (volume : Measure Phase) := by
    refine hprod.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (hfm.smul (hm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (hf0 z), mul_comm ‖K (x - position z)‖]
      exact mul_le_mul_of_nonneg_right (hfb z) (norm_nonneg _)
  have hint : Integrable (fun z : Phase => K (x - position z)) (vlasovMeasure f s) := by
    unfold vlasovMeasure
    rw [integrable_withDensity_iff_integrable_smul' (hfm.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hI.congr (Filter.Eventually.of_forall fun z => ?_)
    show f s z • K (x - position z) = (ENNReal.ofReal (f s z)).toReal • K (x - position z)
    rw [ENNReal.toReal_ofReal (hf0 z)]
  refine ⟨hint, ?_⟩
  have heq : (∫ w : Phase, K (x - position w) ∂vlasovMeasure f s) =
      ∫ y : Pos, spatialDensity f s (x-y) • K y := by
    unfold vlasovMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (hfm.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun w => K (x - position w))]
    have hfl : (∫ z : Phase, (ENNReal.ofReal (f s z)).toReal • K (x - position z)) =
        ∫ z : Phase, f s z • K (x - position z) := by
      congr 1; funext z
      rw [ENNReal.toReal_ofReal (hf0 z)]
    rw [hfl]
    have hfubini : (∫ z : Phase, f s z • K (x - position z)) =
        ∫ y : Pos, spatialDensity f s y • K (x-y) := by
      rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hI)]
      congr 1
      funext y
      change (∫ v : Pos, f s (y,v) • K (x-y)) = spatialDensity f s y • K (x-y)
      rw [spatialDensity, integral_smul_const]
    rw [hfubini]
    let e : Pos ≃ₜ Pos := {
      toFun := fun y => x-y
      invFun := fun y => x-y
      left_inv := fun y => sub_sub_cancel _ _
      right_inv := fun y => sub_sub_cancel _ _
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
    have hh := ((volume : Measure Pos).measurePreserving_sub_left x).integral_comp
      e.measurableEmbedding (fun y => spatialDensity f s (x-y) • K y)
    have hx (y : Pos) : x-(x-y) = y := by abel
    simpa only [hx] using hh
  rw [heq]
  have hcont : Continuous (spatialDensity f s) := by
    refine (LipschitzWith.of_dist_le' (K := L) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x y
  refine (cut_discard_odd_convolution hKi (cut_discard_force_odd α χ R) hWi hcont hL hlip x).trans
    ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hMom hL

set_option maxHeartbeats 800000 in
/-- The core bound for a bounded symbol under a density with a Lipschitz spatial marginal. -/
theorem cut_mix_mean_core (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc 0 D.T)
    {B L M C : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hden : ∀ z, 0 ≤ D.F N s z ∧ D.F N s z ≤ B * (1 + ‖velocity z‖ ^ 2) ^ (-(4:ℝ)))
    (hWeight : ∀ z, ENNReal.ofReal (D.F N s z) ≤ cut_chart_weight C (velocity z))
    (hlip : ∀ x y : Pos,
      ‖spatialDensity (D.F N) s x - spatialDensity (D.F N) s y‖ ≤ L*‖x-y‖)
    (ham : Measurable (D.a N s)) (hbnd : ∀ z, ‖D.a N s z‖ ≤ M)
    (hR₁ : 2*signRstar D.row N ≤ 1) :
    |∫ z, (∫ w, cut_discard_outer D N s z w ∂vlasovMeasure (D.F N) s)
      ∂vlasovMeasure (D.F N) s| ≤
      2 * ((L * (16 * Real.pi / (3-D.α))) * M * signRstar D.row N ^ 2) := by
  have hs' := profileTimeInterval_subset hs
  have hR := signRstar_pos D.row hN
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
  have hd₀ : 0 ≤ (D.row.d : ℝ) := by
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hα₂ : D.α ≤ 2 := by linarith [D.hd]
  let R := signRstar D.row N
  let K := cut_discard_force D.α D.χ R
  let H := fun z w : Phase => ⟪D.a N s z, K (position z - position w)⟫_ℝ
  let d := (D.row.d : ℝ)
  have hfield (x : Pos) := cut_mix_field_bound D.hα hα₂ (D.F N) (D.meas N hN s hs')
    (fun z => (hden z).1)
    (fun z => (hden z).2) D.hχ hR hR₁ hL hlip x
  have hKm : Measurable K := cut_discard_force_meas D.hχ D.α hR
  have hHm : Measurable (Function.uncurry H) :=
    (ham.comp measurable_fst).inner (hKm.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hrad (z w : Phase) : ENNReal.ofReal |H z w| ≤ ENNReal.ofReal M *
      cut_tree_radial R d (position z-position w) := by
    let y := position z-position w
    by_cases hy : y ∈ Metric.ball (0 : Pos) (2*R)
    · have hn : ‖y‖ < 2*R := by simpa only [Metric.mem_ball,dist_zero_right] using hy
      have hk : ‖rieszKernel D.α y‖ ≤ ‖y‖^(-2+d) := by
        by_cases hz : y = 0
        · simp only [hz,rieszKernel_zero,norm_zero]
          exact Real.rpow_nonneg le_rfl _
        · rw [norm_rieszKernel D.α hz]
          exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz)
            (hn.le.trans hR₁) (by dsimp [d]; linarith [D.hd])
      have hχz := div_nonneg (norm_nonneg y) hR.le
      have hk' : ‖K y‖ ≤ ‖y‖^(-2+d) := calc
        _ = ‖D.χ (‖y‖/R)‖ * ‖rieszKernel D.α y‖ := norm_smul _ _
        _ ≤ ‖rieszKernel D.α y‖ := by
          rw [Real.norm_of_nonneg (D.hχ.nonneg hχz)]
          exact mul_le_of_le_one_left (norm_nonneg _) (D.hχ.le_one hχz)
        _ ≤ _ := hk
      unfold cut_tree_radial
      rw [indicator_of_mem hy, ← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hbnd z) hk' (norm_nonneg _) hM))
    · have hn : 2*R ≤ ‖y‖ :=
        le_of_not_gt (by simpa only [Metric.mem_ball,dist_zero_right] using hy)
      have hz : K y = 0 := by
        unfold K cut_discard_force
        rw [D.hχ.eq_zero _ ((le_div_iff₀ hR).2 hn), zero_smul]
      change ENNReal.ofReal |⟪D.a N s z, K y⟫_ℝ| ≤ _
      simp [hz]
  let W := cut_chart_weight C
  let Cw := (∫⁻ v : Pos, W v).toReal
  have hW : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal Cw := (ENNReal.ofReal_toReal hwf.ne).ge
  let B' := M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * Cw * R^(1+d)
  have hrow (z : Phase) : (∫⁻ w, ENNReal.ofReal |H z w| ∂μ) ≤ ENNReal.ofReal B' := by
    refine (cut_discard_spatial_row (D.meas N hN s hs') hW (cut_discard_radial_meas R d)
      (hWeight) z (hrad z)).trans ?_
    rw [cut_tree_radial_integral hR hd₀]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hWint)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM]
    congr 1
    dsimp [B']
    ring
  have hp : (∫⁻ p : Phase × Phase, ENNReal.ofReal |H p.1 p.2| ∂(μ.prod μ)) ≤
      ENNReal.ofReal B' := calc
    _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal |H z w| ∂μ ∂μ :=
      lintegral_prod _ hHm.abs.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal B' ∂μ := lintegral_mono hrow
    _ = ENNReal.ofReal B' := by simp
  have hHp : Integrable (Function.uncurry H) (μ.prod μ) := by
    refine ⟨hHm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [Real.eNorm_eq_ofReal_abs,Function.uncurry]
    exact hp.trans_lt ENNReal.ofReal_lt_top
  have hHswap : Integrable (fun p : Phase × Phase => H p.2 p.1) (μ.prod μ) := hHp.swap
  have he (z w : Phase) : cut_discard_outer D N s z w = H z w + H w z := by
    dsimp [H]
    rw [show position w-position z = -(position z-position w) by abel,
      show ∀ y, K (-y) = -K y from cut_discard_force_odd _ _ _, inner_neg_right,
      ← sub_eq_add_neg, ← inner_sub_left]
    unfold cut_discard_outer symbolKernel K cut_discard_force
    rw [real_inner_smul_right]
  have hEq : (∫ z, ∫ w, cut_discard_outer D N s z w ∂μ ∂μ) =
      2 * ∫ z, ∫ w, H z w ∂μ ∂μ := by
    have hprod : Integrable (fun p : Phase × Phase => cut_discard_outer D N s p.1 p.2)
        (μ.prod μ) := by
      simp_rw [he]
      exact hHp.add hHswap
    rw [← integral_prod _ hprod]
    simp_rw [he]
    have hsum : (∫ p : Phase × Phase, H p.1 p.2 + H p.2 p.1 ∂(μ.prod μ)) =
        (∫ p : Phase × Phase, H p.1 p.2 ∂(μ.prod μ)) +
        ∫ p : Phase × Phase, H p.2 p.1 ∂(μ.prod μ) := integral_add hHp hHswap
    have hl : (∫ p : Phase × Phase, H p.1 p.2 ∂(μ.prod μ)) =
        ∫ z, ∫ w, H z w ∂μ ∂μ := integral_prod _ hHp
    have hr : (∫ p : Phase × Phase, H p.2 p.1 ∂(μ.prod μ)) =
        ∫ z, ∫ w, H z w ∂μ ∂μ := integral_prod_symm _ hHswap
    rw [hsum,hl,hr,two_mul]
  have hHb (z : Phase) :
      ‖∫ w, H z w ∂μ‖ ≤ M * ((L * (16 * Real.pi / (3-D.α))) * R^2) := by
    unfold H
    rw [integral_inner (hfield (position z)).1]
    calc
      _ ≤ ‖D.a N s z‖ * ‖∫ w, K (position z - position w) ∂μ‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ M * ((L * (16 * Real.pi / (3-D.α))) * R^2) :=
        mul_le_mul (hbnd z) (hfield (position z)).2 (norm_nonneg _) hM
  have hHI : Integrable (fun z => ∫ w, H z w ∂μ) μ := hHswap.integral_prod_right
  rw [hEq, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∫ z, ‖∫ w, H z w ∂μ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * ((L * (16 * Real.pi / (3-D.α))) * R^2) ∂μ :=
        integral_mono hHI.norm (integrable_const _) hHb
    _ = M * ((L * (16 * Real.pi / (3-D.α))) * R^2) := by simp
    _ = (L * (16 * Real.pi / (3-D.α))) * M * R^2 := by ring

/-- The scalar mean of the discarded kernel under the mixture law costs the square of the spatial
cutoff, for every symbol whose sup norm grows slower than each power of the particle number. -/
theorem cut_discard_mixture_mean (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      Measurable (D.a N s) ∧ ∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^η) :
    ∀ η : ℝ, 0 < η → ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      |∫ z, (∫ w, cut_discard_outer D N s z w ∂vlasovMeasure (D.F N) s)
        ∂vlasovMeasure (D.F N) s| ≤
        E*(N:ℝ)^η * signRstar D.row N ^ 2 := by
  intro η hη
  obtain ⟨L₀, hL₀, Hs⟩ := ha (η/2) (by linarith)
  obtain ⟨A, hA, Hl⟩ := cut_mix_lip D hm (ε := η/2) (by linarith)
  obtain ⟨B, hB, hdec⟩ := cut_mix_vel_decay D hm
  obtain ⟨C, hC, hW⟩ := cut_mix_chart_weight D hm
  have hc : 0 ≤ 16 * Real.pi / (3 - D.α) := div_nonneg (by positivity) (by linarith [D.hα.2])
  have hlim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    have hrp : (0:ℝ) < D.row.Rstar := by
      rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  refine ⟨2 * ((16 * Real.pi / (3 - D.α)) * A * L₀),
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc hA) hL₀), ?_⟩
  filter_upwards [Hs, Hl, hsmall, eventually_ge_atTop 1] with N hsN hlN hRN hN
  intro s hs
  obtain ⟨hmeas, hbd⟩ := hsN s hs
  have hs' := profileTimeInterval_subset hs
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 2 * signRstar D.row N ≤ 1 := by
    have := Set.mem_Iic.mp hRN
    linarith
  have key := cut_mix_mean_core D hN hs (B := B) (L := A*(N:ℝ)^(η/2)) (M := L₀*(N:ℝ)^(η/2))
    (C := C) hB (mul_nonneg hA (by positivity)) (mul_nonneg hL₀ (by positivity)) hC
    (fun z => ⟨(hdec N s hs' z).1, (hdec N s hs' z).2⟩) (hW N s hs)
    (fun x y => hlN s hs' x y) hmeas hbd hR
  refine key.trans (le_of_eq ?_)
  have hpow : (N:ℝ)^η = (N:ℝ)^(η/2) * (N:ℝ)^(η/2) := by
    rw [← Real.rpow_add hN0, show η/2 + η/2 = η by ring]
  rw [hpow]
  ring

end RieszChaos.ProofsB
