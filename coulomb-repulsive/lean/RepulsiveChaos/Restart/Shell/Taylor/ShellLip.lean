module

public import RepulsiveChaos.Restart.Shell.Taylor.PtLip
public import RepulsiveChaos.Restart.Shell.Taylor.RowC2
public import RepulsiveChaos.Restart.Shell.Taylor.Primitive
public import RepulsiveChaos.Likelihood.Outer.GradBounds
public import RepulsiveChaos.Likelihood.PrimitiveProof

/-! ST8: Lipschitz bound of the shell primitive in the first mark, obtained by integrating the
pointwise-in-lag estimate `pt_diff` over the lag window. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

lemma spacingD_le_radiusR (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (N : ℕ) (hN : (1:ℝ) ≤ N) :
    spacingD N ≤ radiusR δ N := by
  unfold spacingD radiusR
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

lemma spacingD_le_avgTau (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (N : ℕ) (hN : (1:ℝ) ≤ N) :
    spacingD N ≤ avgTau δ N := by
  unfold spacingD avgTau
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Real algebra closing the shell Lipschitz bound: the lag integral of the pair and row estimates
is at most the visit weight times `B`. -/
lemma shell_final_alg (q r L a M d X B Br E K0 : ℝ) (hq : 0 ≤ q) (hr : 0 < r) (hrL : r ≤ L)
    (ha : 0 ≤ a) (haL : a ≤ L) (hM : 0 < M) (hd : 0 ≤ d) (hX : 0 ≤ X)
    (hBrE : Br * E ≤ B) (hK : K0 ≤ B) (hBr : 0 ≤ Br * E) :
    q * (Br * E * r ^ 3 / M ^ 2 * d * (L - a) + K0 * d / (M ^ 2 * (r / L)) * X) ≤
      B * (q * r / M ^ 2) * (d / (r / L)) * (L * r ^ 2 + r⁻¹ * X) := by
  have hL : 0 < L := lt_of_lt_of_le hr hrL
  have hr' : r ≠ 0 := hr.ne'
  have hM' : M ≠ 0 := hM.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hB : 0 ≤ B := le_trans hBr hBrE
  have e_RHS : B * (q * r / M ^ 2) * (d / (r / L)) * (L * r ^ 2 + r⁻¹ * X) =
      q * d / M ^ 2 * (B * L * (L * r ^ 2 + X / r)) := by
    field_simp
  have e_K : K0 * d / (M ^ 2 * (r / L)) * X = d / M ^ 2 * (K0 * L * (X / r)) := by
    field_simp
  rw [e_RHS, e_K]
  have hBr' : Br * E * r ≤ B * L :=
    le_trans (mul_le_mul_of_nonneg_right hBrE hr.le) (mul_le_mul_of_nonneg_left hrL hB)
  have h1a : Br * E * r ^ 3 * (L - a) ≤ Br * E * r ^ 3 * L :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hBr (pow_nonneg hr.le 3))
  have h1b : Br * E * r ^ 3 * L ≤ B * L ^ 2 * r ^ 2 := by
    have := mul_le_mul_of_nonneg_right hBr' (mul_nonneg (sq_nonneg r) hL.le)
    calc Br * E * r ^ 3 * L = Br * E * r * (r ^ 2 * L) := by ring
      _ ≤ B * L * (r ^ 2 * L) := this
      _ = B * L ^ 2 * r ^ 2 := by ring
  have h2 : K0 * L * (X / r) ≤ B * L * (X / r) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hL.le) (div_nonneg hX hr.le)
  have h3 : B * L * (L * r ^ 2 + X / r) = B * L ^ 2 * r ^ 2 + B * L * (X / r) := by ring
  have key : Br * E * r ^ 3 * (L - a) + K0 * L * (X / r) ≤ B * L * (L * r ^ 2 + X / r) := by
    linarith
  have hpos : 0 ≤ q * d / M ^ 2 := div_nonneg (mul_nonneg hq hd) (sq_nonneg M)
  calc q * (Br * E * r ^ 3 / M ^ 2 * d * (L - a) + d / M ^ 2 * (K0 * L * (X / r)))
      = q * d / M ^ 2 * (Br * E * r ^ 3 * (L - a) + K0 * L * (X / r)) := by ring
    _ ≤ q * d / M ^ 2 * (B * L * (L * r ^ 2 + X / r)) := mul_le_mul_of_nonneg_left key hpos

/-- (ST8) Lipschitz bound of the shell primitive in the first mark, with constant
`B * shellU * (‖e-e'‖/ℓ) * shellVisit`: the centred difference is split (`centreKernel_diff_first`)
into a pair term (`pt_pair`, supported on the visit indicator with `ball ≥ 8`) and a row term
(ST7 derivative bound), integrated over the lag window and closed by `shell_final_alg`. -/
theorem shell_primitive_lipschitz (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B small : ℝ, 0 < B ∧ 0 < small ∧ small ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' e e' : Phase, (‖e‖+‖e'‖)/shellEll δ N late sh.r ≤ small →
        |shellPrimitive δ N late sh f φ t (z+stepUnscale N e) z' -
            shellPrimitive δ N late sh f φ t (z+stepUnscale N e') z'| ≤
          B*shellU δ N sh.r*(‖e-e'‖/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, 1/2, one_pos, by norm_num, by norm_num, 0,
      fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₁, hN₁⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  obtain ⟨B7, hB7, N₂, hN₂⟩ := shell_row_terms_C2 δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  have hE : 0 < Real.exp (1 + Cdata) := Real.exp_pos _
  have hρ0 : 0 < 1 / (1 + Real.exp (1 + Cdata)) := div_pos one_pos (by linarith)
  have hρE : (1 + Real.exp (1 + Cdata)) * (1 / (1 + Real.exp (1 + Cdata))) = 1 := by
    field_simp
  refine ⟨B7 * Real.exp (1 + Cdata) + |Cdata * Csh * (Real.exp (1 + Cdata) +
      2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) +
      2 * (1 + Real.exp (1 + Cdata)) * ball)| + 1, 1 / (1 + Real.exp (1 + Cdata)), ?_, hρ0, ?_,
    max N₁ N₂, fun N f φ t late sh hN hS z z' e e' hsmall => ?_⟩
  · have h1 := mul_pos hB7 hE
    have h2 := abs_nonneg (Cdata * Csh * (Real.exp (1 + Cdata) +
      2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) +
      2 * (1 + Real.exp (1 + Cdata)) * ball))
    linarith
  · nlinarith [mul_pos hE hρ0]
  -- per-N estimate
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hf := hS.data
  obtain ⟨hflow, htr⟩ := hS.flow
  obtain ⟨hr0, hrR, -, hKc, hKodd, hKs, hKb, -, -, -, -, -, hKL⟩ := hS.valid
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast (le_trans (by norm_num) hS.two_le)
  have hNpos : (0:ℝ) < N := by linarith
  have hτ : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos hNpos _
  have hτ1 : avgTau δ N ≤ 1 := by
    unfold avgTau; exact Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  have hNav : avgTau δ N ≤ pad / 2 := hN₁ N hN1
  have hrad : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hsp1 := spacingD_le_radiusR δ hδ hδ' N hN1r
  have hsp2 := spacingD_le_avgTau δ hδ hδ' N hN1r
  have hlag0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hlagab : lagStart δ N late ≤ lagEnd δ N late := by
    unfold lagStart lagEnd; split_ifs <;> linarith
  have hLpos : 0 < lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hLav : lagEnd δ N late ≤ avgTau δ N := by unfold lagEnd; split_ifs <;> linarith
  have hLhalf : lagEnd δ N late ≤ pad / 2 := le_trans hLav hNav
  have hL1 : lagEnd δ N late ≤ 1 := le_trans hLav hτ1
  have hrL : sh.r ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hDL : spacingD N ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have hcov : Icc t (t + lagEnd δ N late) ⊆ paddedWindow T pad := by
    intro x hx
    exact ⟨by linarith [hS.time.1, hx.1], by linarith [hS.time.2, hx.2, hLhalf]⟩
  have hτwin : ∀ u ∈ Icc 0 (lagEnd δ N late), t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hM : 0 < max sh.r (coreRadius δ N) := lt_of_lt_of_le hr0 (le_max_left _ _)
  have hr1 : sh.r ≤ 1 := le_trans hrL hL1
  have hrow : ∀ s ∈ paddedWindow T pad,
      ContDiff ℝ 1 (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) ∧
      ∀ z : Phase, ‖fderiv ℝ (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) z‖ ≤
        B7 * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 := by
    intro s hs
    obtain ⟨hc, hb⟩ := hN₂ N f φ t sh hN2 hS s hs
    refine ⟨hc.of_le (by norm_num), fun z => ?_⟩
    rw [← norm_iteratedFDeriv_one]
    exact hb 1 (by norm_num) z
  have hρE' : (1 + Real.exp (1 + Cdata)) * (1 / (1 + Real.exp (1 + Cdata))) ≤ 4 := by
    rw [hρE]; norm_num
  have hell : 0 < shellEll δ N late sh.r := div_pos hr0 hLpos
  have hsm : ‖e‖ + ‖e'‖ ≤ 1 / (1 + Real.exp (1 + Cdata)) * shellEll δ N late sh.r :=
    (div_le_iff₀ hell).1 hsmall
  have hpt : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      ‖(1 - u / avgTau δ N) * (centredScore f sh.kernel (t + u)
          (φ (t + u) t (z + stepUnscale N e)) (φ (t + u) t z') -
        centredScore f sh.kernel (t + u) (φ (t + u) t (z + stepUnscale N e')) (φ (t + u) t z'))‖ ≤
      B7 * Real.exp (1 + Cdata) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 * ‖e - e'‖ +
        (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then
          Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) *
            Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) +
            2 * (1 + Real.exp (1 + Cdata)) * ball) * ‖e - e'‖ / (max sh.r (coreRadius δ N)) ^ 2 *
            (1 + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) / (sh.r / lagEnd δ N late))
        else 0) := by
    intro u hu
    have hu' : u ∈ Icc 0 (lagEnd δ N late) := ⟨le_trans hlag0 hu.1, hu.2⟩
    have hτu : u ≤ avgTau δ N := le_trans hu.2 hLav
    have hw0 : 0 ≤ 1 - u / avgTau δ N := by
      rw [sub_nonneg, div_le_one hτ]; exact hτu
    have hw1 : 1 - u / avgTau δ N ≤ 1 := by
      have : 0 ≤ u / avgTau δ N := div_nonneg (le_trans hlag0 hu.1) hτ.le
      linarith
    rw [norm_mul, Real.norm_of_nonneg hw0]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ?_
    exact pt_diff hf hflow ht hcov hLpos hL1 hN1r hDL hKb hKL hKs hrow hB7.le hCsh.le hr0 hM hrL
      hball hρ0.le hρE' hu' z z' e e' hsm
  have hwin : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late), t + u ∈ paddedWindow T pad :=
    fun u hu => hτwin u ⟨le_trans hlag0 hu.1, hu.2⟩
  have hcsc : ∀ p : Phase, ContinuousOn (fun u => centredScore f sh.kernel (t + u)
      (φ (t + u) t p) (φ (t + u) t z')) (Icc (lagStart δ N late) (lagEnd δ N late)) := by
    intro p
    have hq := tp_centredScore_jointCont hf hKc hKodd hKb (div_nonneg hCsh.le (sq_nonneg _))
    have hp' : ContinuousOn (fun u => φ (t + u) t p) (Icc (lagStart δ N late) (lagEnd δ N late)) :=
      (flow_lag_continuousOn hflow ht hτwin p).mono (Icc_subset_Icc hlag0 le_rfl)
    have hz' : ContinuousOn (fun u => φ (t + u) t z') (Icc (lagStart δ N late) (lagEnd δ N late)) :=
      (flow_lag_continuousOn hflow ht hτwin z').mono (Icc_subset_Icc hlag0 le_rfl)
    have hg : ContinuousOn (fun u : ℝ => ((t + u), φ (t + u) t p, φ (t + u) t z'))
        (Icc (lagStart δ N late) (lagEnd δ N late)) :=
      (continuousOn_const.add continuousOn_id).prodMk (hp'.prodMk hz')
    have hmaps : MapsTo (fun u : ℝ => ((t + u), φ (t + u) t p, φ (t + u) t z'))
        (Icc (lagStart δ N late) (lagEnd δ N late)) (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
      fun u hu => mk_mem_prod (hwin u hu) (mk_mem_prod (mem_univ _) (mem_univ _))
    have hc := hq.comp hg hmaps
    exact hc
  have hI : ∀ p : Phase, IntegrableOn (fun u => (1 - u / avgTau δ N) *
      centredScore f sh.kernel (t + u) (φ (t + u) t p) (φ (t + u) t z'))
      (Icc (lagStart δ N late) (lagEnd δ N late)) := by
    intro p
    have hw : ContinuousOn (fun u : ℝ => 1 - u / avgTau δ N)
        (Icc (lagStart δ N late) (lagEnd δ N late)) :=
      continuousOn_const.sub (continuousOn_id.div_const _)
    exact (hw.mul (hcsc p)).integrableOn_Icc
  have hdiff : shellPrimitive δ N late sh f φ t (z + stepUnscale N e) z' -
      shellPrimitive δ N late sh f φ t (z + stepUnscale N e') z' =
      charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        (1 - u / avgTau δ N) * (centredScore f sh.kernel (t + u)
            (φ (t + u) t (z + stepUnscale N e)) (φ (t + u) t z') -
          centredScore f sh.kernel (t + u) (φ (t + u) t (z + stepUnscale N e')) (φ (t + u) t z')) := by
    unfold shellPrimitive
    rw [← mul_sub, ← integral_sub (hI _) (hI _)]
    congr 2
    funext u
    ring
  have hXc : ContinuousOn (fun u => (φ (t + u) t z).1 - (φ (t + u) t z').1) (Icc 0 (lagEnd δ N late)) :=
    (continuous_fst.comp_continuousOn (flow_lag_continuousOn hflow ht hτwin z)).sub
      (continuous_fst.comp_continuousOn (flow_lag_continuousOn hflow ht hτwin z'))
  have hVc : ContinuousOn (fun u => (φ (t + u) t z).2 - (φ (t + u) t z').2) (Icc 0 (lagEnd δ N late)) :=
    (continuous_snd.comp_continuousOn (flow_lag_continuousOn hflow ht hτwin z)).sub
      (continuous_snd.comp_continuousOn (flow_lag_continuousOn hflow ht hτwin z'))
  have hmin_int := shell_visit_integrable (ρ := ball * sh.r) hr0.le hXc hVc
  have hone_int := shell_visit_integrable (ρ := ball * sh.r) (V := fun _ : ℝ => (0 : Pos))
    hr0.le hXc continuousOn_const
  have hsub : Icc (lagStart δ N late) (lagEnd δ N late) ⊆ Icc 0 (lagEnd δ N late) :=
    Icc_subset_Icc hlag0 le_rfl
  have hgV_int : IntegrableOn (fun u => if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then
      shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)
      (Icc (lagStart δ N late) (lagEnd δ N late)) := by
    have h1 := (hone_int.mono_set hsub).const_mul (shellEll δ N late sh.r / sh.r)
    have h2 := hmin_int.mono_set hsub
    refine IntegrableOn.congr_fun (h1.add h2) ?_ measurableSet_Icc
    intro u _
    by_cases hc : ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r
    · simp only [Pi.add_apply, hc, if_true, norm_zero, add_zero, min_eq_right hr1]
      rw [div_mul_cancel₀ _ hr0.ne']
    · simp [hc]
  have hgG_eq : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then (Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / (max sh.r (coreRadius δ N)) ^ 2 * (1 + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) / (sh.r / lagEnd δ N late)) else 0) = ((Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / ((max sh.r (coreRadius δ N)) ^ 2 * (sh.r / lagEnd δ N late))) * (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0) := by
    intro u _
    by_cases hc : ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r
    · simp only [hc, if_true]
      unfold shellEll
      field_simp
    · simp [hc]
  have hgG_int : IntegrableOn (fun u => (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then (Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / (max sh.r (coreRadius δ N)) ^ 2 * (1 + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) / (sh.r / lagEnd δ N late)) else 0)) (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    IntegrableOn.congr_fun (hgV_int.const_mul ((Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / ((max sh.r (coreRadius δ N)) ^ 2 * (sh.r / lagEnd δ N late)))) (fun u hu => (hgG_eq u hu).symm) measurableSet_Icc
  have hgG_val : ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then (Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / (max sh.r (coreRadius δ N)) ^ 2 * (1 + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) / (sh.r / lagEnd δ N late)) else 0) = ((Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / ((max sh.r (coreRadius δ N)) ^ 2 * (sh.r / lagEnd δ N late))) * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun u hu => hgG_eq u hu), integral_const_mul]
  have hconst : ∫ _ in Icc (lagStart δ N late) (lagEnd δ N late), (B7 * Real.exp (1 + Cdata) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 * ‖e - e'‖) =
      (B7 * Real.exp (1 + Cdata) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 * ‖e - e'‖) * (lagEnd δ N late - lagStart δ N late) := by
    rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith)]
    simp only [smul_eq_mul]
    ring
  have hQI : IntegrableOn (fun _ : ℝ => (B7 * Real.exp (1 + Cdata) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 * ‖e - e'‖)) (Icc (lagStart δ N late) (lagEnd δ N late)) :=
    integrableOn_const
  have hbound : ‖∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (1 - u / avgTau δ N) * (centredScore f sh.kernel (t + u) (φ (t + u) t (z + stepUnscale N e)) (φ (t + u) t z') - centredScore f sh.kernel (t + u) (φ (t + u) t (z + stepUnscale N e')) (φ (t + u) t z'))‖ ≤
      ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), ((B7 * Real.exp (1 + Cdata) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 * ‖e - e'‖) + (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then (Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / (max sh.r (coreRadius δ N)) ^ 2 * (1 + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) / (sh.r / lagEnd δ N late)) else 0)) :=
    norm_integral_le_of_norm_le (hQI.add hgG_int)
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hpt u hu))
  have hJ2 : ‖∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (1 - u / avgTau δ N) * (centredScore f sh.kernel (t + u) (φ (t + u) t (z + stepUnscale N e)) (φ (t + u) t z') - centredScore f sh.kernel (t + u) (φ (t + u) t (z + stepUnscale N e')) (φ (t + u) t z'))‖ ≤
      (B7 * Real.exp (1 + Cdata) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 * ‖e - e'‖) * (lagEnd δ N late - lagStart δ N late) + ((Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / ((max sh.r (coreRadius δ N)) ^ 2 * (sh.r / lagEnd δ N late))) * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) := by
    refine hbound.trans (le_of_eq ?_)
    rw [integral_add hQI hgG_int, hconst, hgG_val]
  have hmass : shellMass δ N late sh.r / N = lagEnd δ N late * sh.r ^ 2 := by
    unfold shellMass
    field_simp
  have hV : shellVisit δ N late sh.r ball φ t z z' =
      lagEnd δ N late * sh.r ^ 2 + sh.r⁻¹ * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) := by
    unfold shellVisit
    rw [hmass]
    simp only [relRefPos, relRefVel]
    rfl
  have hX : 0 ≤ (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) := by
    refine setIntegral_nonneg measurableSet_Icc (fun u _ => ?_)
    split_ifs with hc
    · unfold shellEll
      exact add_nonneg (div_nonneg hr0.le hLpos.le) (le_min zero_le_one (add_nonneg hr0.le (norm_nonneg _)))
    · exact le_rfl
  have hq0 : 0 ≤ charge N := by unfold charge; positivity
  have hBrE : B7 * Real.exp (1 + Cdata) ≤ (B7 * Real.exp (1 + Cdata) + |(Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball))| + 1) := by
    have := abs_nonneg ((Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)))
    linarith
  have hK : (Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) ≤ (B7 * Real.exp (1 + Cdata) + |(Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball))| + 1) := by
    have := le_abs_self ((Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)))
    have := mul_pos hB7 (Real.exp_pos (1 + Cdata))
    linarith
  have hBr : 0 ≤ B7 * Real.exp (1 + Cdata) := (mul_pos hB7 (Real.exp_pos _)).le
  rw [hdiff, hV, ← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg hq0]
  calc charge N * ‖∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (1 - u / avgTau δ N) * (centredScore f sh.kernel (t + u) (φ (t + u) t (z + stepUnscale N e)) (φ (t + u) t z') - centredScore f sh.kernel (t + u) (φ (t + u) t (z + stepUnscale N e')) (φ (t + u) t z'))‖
      ≤ charge N * ((B7 * Real.exp (1 + Cdata) * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 * ‖e - e'‖) * (lagEnd δ N late - lagStart δ N late) + ((Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball)) * ‖e - e'‖ / ((max sh.r (coreRadius δ N)) ^ 2 * (sh.r / lagEnd δ N late))) * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0))) :=
        mul_le_mul_of_nonneg_left hJ2 hq0
    _ ≤ _ := by
        unfold shellU shellEll
        exact shell_final_alg (charge N) sh.r (lagEnd δ N late) (lagStart δ N late)
          (max sh.r (coreRadius δ N)) ‖e - e'‖ (∫ u in Icc (lagStart δ N late) (lagEnd δ N late), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ ball * sh.r then shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) (B7 * Real.exp (1 + Cdata) + |(Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball))| + 1) (B7) (Real.exp (1 + Cdata)) (Cdata * Csh * (Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * ball))
          hq0 hr0 hrL hlag0 hlagab hM (norm_nonneg _) hX hBrE hK hBr

end RepulsiveChaos
