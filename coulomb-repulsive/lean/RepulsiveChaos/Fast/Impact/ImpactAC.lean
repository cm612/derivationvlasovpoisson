module
public import RepulsiveChaos.Fast.Impact.Direction
public import RepulsiveChaos.Stress.Chord.Gap

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem fast_relX_regularity {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    AbsolutelyContinuousOnInterval (fun t => relX a (t/H) i j) 0 (H*s) ∧
    (∀ t ∈ Ioo 0 (H*s), HasDerivAt (fun u => relX a (u/H) i j) (scaledW a H t i j) t) ∧
    ContinuousOn (fun t => scaledW a H t i j) (Icc 0 (H*s)) := by
  have hmap : MapsTo (fun τ : ℝ => τ/H) (Icc 0 (H*s)) (Icc 0 p.T) := by
    intro t ht
    exact ⟨div_nonneg ht.1 hH.le,((div_le_iff₀ hH).2 (by nlinarith [ht.2])).trans hs.2⟩
  have hX (k : Fin n) : ContinuousOn (fun t => a.x (t/H) k) (Icc 0 (H*s)) :=
    (ha.continuous_x k).comp (continuousOn_id.div_const _) hmap
  have hV (k : Fin n) : ContinuousOn (fun t => scaledV a H t k) (Icc 0 (H*s)) :=
    (continuousOn_const (c:=H⁻¹)).smul ((ha.continuous_v k).comp (continuousOn_id.div_const _) hmap)
  have hD (k : Fin n) (t : ℝ) (ht : t ∈ Ioo 0 (H*s)) :
      HasDerivAt (fun u => a.x (u/H) k) (scaledV a H t k) t := by
    have hts : t/H < s := (div_lt_iff₀ hH).mpr (by nlinarith [ht.2])
    have ht₀ : 0 < t/H := div_pos ht.1 hH
    have htT : t/H < p.T := hts.trans_le hs.2
    have hx := (ha.pos_ode k (t/H) ⟨ht₀.le,htT.le⟩).hasDerivAt (Icc_mem_nhds ht₀ htT)
    have hh : HasDerivAt (fun u : ℝ => u/H) (1/H) t := (hasDerivAt_id' t).div_const H
    simpa [Function.comp_def,scaledV,one_div] using hx.scomp t hh
  have hDc (t : ℝ) (ht : t ∈ Ioo 0 (H*s)) :
      HasDerivAt (fun u => relX a (u/H) i j) (scaledW a H t i j) t :=
    (hD i t ht).sub (hD j t ht)
  have hVc : ContinuousOn (fun u => scaledW a H u i j) (Icc 0 (H*s)) := (hV i).sub (hV j)
  have hint : IntervalIntegrable (fun u => scaledW a H u i j) volume 0 (H*s) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hH.le hs.1)).2 hVc.integrableOn_Icc
  exact ⟨StressChord.chord_ac_of_deriv (mul_nonneg hH.le hs.1) ((hX i).sub (hX j)) hDc hint,hDc,hVc⟩

theorem fast_perpendicular_deriv_norm (x ω ω' : Pos) (hw : ‖ω‖ = 1) (horth : inner ℝ ω ω' = 0) :
    ‖-(inner ℝ x ω') • ω - (inner ℝ x ω) • ω'‖ ≤ ‖x‖*‖ω'‖ := by
  have ht := abs_real_inner_le_norm (x-(inner ℝ x ω) • ω) ω'
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 ht
  rw [sq_abs,mul_pow,inner_sub_left,real_inner_smul_left,horth,mul_zero,sub_zero,
    ← real_inner_comm x ω, finiteDim_residual_sq ω x hw] at hs
  have he : ‖-(inner ℝ ω' x) • ω - (inner ℝ ω x) • ω'‖^2 =
      (inner ℝ ω' x)^2+(inner ℝ ω x)^2*‖ω'‖^2 := by
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,horth,mul_zero,mul_zero,
      norm_smul,norm_smul,hw,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,mul_pow,sq_abs]
    ring
  rw [← real_inner_comm x ω',← real_inner_comm x ω]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [he,mul_pow,← real_inner_comm ω' x]
  nlinarith

/-- Norm derivative comparison, including zeros, on differentiability points. -/
theorem fast_norm_deriv_le {f : ℝ → Pos} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ (fun u => ‖f u‖) t) :
    |deriv (fun u => ‖f u‖) t| ≤ ‖deriv f t‖ := by
  by_cases h0 : f t = 0
  · have hm : IsLocalMin (fun u => ‖f u‖) t := by
      apply Filter.Eventually.of_forall
      intro u
      change ‖f t‖ ≤ ‖f u‖
      rw [h0,norm_zero]
      exact norm_nonneg _
    rw [hm.deriv_eq_zero,abs_zero]
    exact norm_nonneg _
  · have hN : DifferentiableAt ℝ (fun x : Pos => ‖x‖) (f t) :=
      (contDiffAt_norm ℝ h0 : ContDiffAt ℝ 1 _ _).differentiableAt (by norm_num)
    have hcomp := hN.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
    change HasDerivAt (fun u => ‖f u‖) _ t at hcomp
    rw [hcomp.deriv,← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (by
        simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E:=Pos)) (x₀:=f t)))

/-- P4.4: the perpendicular residual varies only with rotation, not translational velocity. -/
theorem impact_function_ac {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) (hC : 1 ≤ C)
    (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    AbsolutelyContinuousOnInterval
      (fun τ => crossNorm (relX a (τ / H) i j) (fastDirection a H τ i j)) e.1 e.2 ∧
    ∀ᵐ τ ∂(volume.restrict (Icc e.1 e.2)),
      |deriv (fun u => crossNorm (relX a (u / H) i j) (fastDirection a H u i j)) τ| ≤
        ‖deriv (fun u => fastDirection a H u i j) τ‖ := by
  let X (t : ℝ) := relX a (t/H) i j
  let W (t : ℝ) := scaledW a H t i j
  let ω (t : ℝ) := fastDirection a H t i j
  let Y (t : ℝ) := X t-(inner ℝ (X t) (ω t)) • ω t
  let g (t : ℝ) := crossNorm (X t) (ω t)
  have hab := he.1.2.1.le
  have hHs : 0 ≤ H*s := mul_nonneg hH.le hs.1
  obtain ⟨hXac,hXd,hWc⟩ := fast_relX_regularity p a ha H s hH hs i j
  have hXa : AbsolutelyContinuousOnInterval X e.1 e.2 := hXac.mono (by
    rw [uIcc_of_le hab,uIcc_of_le hHs]; exact retained_time_mem he)
  obtain ⟨hωac,hω,hωae⟩ := fastDirection_regularity_core p a ha H s rho C hH hs hC i j e he hv
  have hinner := StressChord.chord_ac_inner hab hXa hωac
  have hYac : AbsolutelyContinuousOnInterval Y e.1 e.2 := hXa.sub (hinner.smul hωac)
  have hgac : AbsolutelyContinuousOnInterval (fun t => ‖Y t‖) e.1 e.2 :=
    (lipschitzWith_one_norm (E:=Pos)).comp_absolutelyContinuousOnInterval hYac
  have heq (t : ℝ) (ht : t ∈ Icc e.1 e.2) : g t = ‖Y t‖ := crossNorm_residual _ _ (hω t ht)
  have hgac' : AbsolutelyContinuousOnInterval g e.1 e.2 := hgac.congr (by
    rw [uIcc_of_le hab]
    intro t ht
    exact (heq t ht).symm)
  refine ⟨hgac',?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc] at hωae ⊢
  have hgdae := hgac.ae_differentiableAt
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=e.1) (b:=e.2)),
    hωae,ae_restrict_of_ae hgdae] with t ht hωd hgder
  have hωt := hω t (Ioo_subset_Icc_self ht)
  have hX := hXd t ⟨he.1.1.trans_lt ht.1, ht.2.trans_le he.1.2.2.1⟩
  change HasDerivAt X (W t) t at hX
  have hωD : HasDerivAt ω (deriv ω t) t := hωd.hasDerivAt
  have horth : inner ℝ (ω t) (deriv ω t) = 0 := by
    have he : (fun u => ‖ω u‖^2) =ᶠ[nhds t] (fun _ => (1:ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      rw [hω u (Ioo_subset_Icc_self hu),one_pow]
    have hzero := (hωD.norm_sq.congr_of_eventuallyEq he.symm).deriv
    simp at hzero
    linarith
  have hparallel : W t = ‖W t‖ • ω t := by
    have hn : 0 < ‖W t‖ := (show 0 < 1/(C*(e.2-e.1)) by have := he.1.2.1; positivity).trans_le (hv t (Ioo_subset_Icc_self ht))
    dsimp [ω,fastDirection,W]
    rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have hcancel : (inner ℝ (W t) (ω t)) • ω t = W t := by
    conv_lhs => rw [hparallel]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hωt]
    norm_num
    exact hparallel.symm
  have hY := hX.sub ((HasDerivAt.inner ℝ hX hωD).smul hωD)
  have hY' : HasDerivAt Y (-(inner ℝ (X t) (deriv ω t)) • ω t-(inner ℝ (X t) (ω t)) • deriv ω t) t := by
    convert hY using 1
    rw [add_smul,hcancel]
    module
  have hgd : DifferentiableAt ℝ (fun u => ‖Y u‖) t := hgder (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht)
  have hevent : g =ᶠ[nhds t] (fun u => ‖Y u‖) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact heq u (Ioo_subset_Icc_self hu)
  change |deriv g t| ≤ ‖deriv ω t‖
  rw [Filter.EventuallyEq.deriv_eq hevent]
  calc
    _ ≤ ‖deriv Y t‖ := fast_norm_deriv_le hY'.differentiableAt hgd
    _ ≤ ‖X t‖*‖deriv ω t‖ := by rw [hY'.deriv]; exact fast_perpendicular_deriv_norm _ _ _ hωt horth
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) ((retained_radius_le he t (Ioo_subset_Icc_self ht)).trans hrho.2)

end RepulsiveChaos
