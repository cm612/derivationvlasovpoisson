module

public import ChaosF.Final.Proofs.SgaIA
public import ChaosF.Final.Proofs.FluxLoc
public import ChaosF.Final.Proofs.FluxF7
public import ChaosF.Final.Proofs.FluxInt
public import ChaosF.Final.Proofs.FluxEq
public import ChaosF.Final.Proofs.FluxRep

/-! # Job S-A, A7 (prefix `sgi_`): integrability of `u |-> int <J_u, A_u>` on `[0,t]`

* `sgi_grad_bd`: copy of `sga_grad_bd` (A0), since `SgaLem` imports this file.
* `sgi_V_cont`: `(u,z) |-> nabla_v phi_{clamp u}(z)` is jointly continuous on `R x Phase`.
* `sgi_G1`, `sgi_G2`: the two terms of `sga_A1` (particle force sum, mean field), as functions of `u`.
* `sgi_G1_meas`, `sgi_G2_meas`: their measurability in `u` (parametric integrals); `sgi_G1_bound`, `sgi_G2_bound`: uniform bounds
  on `[0,T]` (force cap; `F7` for the mean field, `|E| <= C0`).
* `sga_A7`: `sga_A1` gives `int <J_u, A_u> = G1 u - G2 u` on `[0,T]`, hence integrability on `[0,t]`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter InnerProductSpace intervalIntegral
open scoped ENNReal ContDiff

lemma sgi_Icc_pad {T pad : ℝ} (hpad : 0 < pad) {u : ℝ} (hu : u ∈ Icc 0 T) : u ∈ paddedWindow T pad :=
  ⟨by linarith [hu.1, hpad], by linarith [hu.2, hpad]⟩

/-- Copy of `sga_grad_bd` (A0). -/
theorem sgi_grad_bd {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hpad : 0 < pad) (hφ : WeakTest T pad K φ) :
    ∀ t ∈ Icc 0 T, Continuous (velocityGrad φ t) ∧ ∀ z : Phase, ‖velocityGrad φ t z‖ ≤ K := by
  intro t ht
  have hwin : t ∈ paddedWindow T pad := sgi_Icc_pad hpad ht
  have hsm : ContDiff ℝ 4 (φ t) := hφ.smooth_phase t hwin
  have hgrad : ∀ z : Phase, velocityGrad φ t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    intro z
    unfold velocityGrad gradient
    congr 1
    have hd : HasFDerivAt (fun v : Pos => φ t (z.1, v))
        ((fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
      ((ContDiff.differentiable hsm (by norm_num) (z.1, z.2)).hasFDerivAt).comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
    exact hd.fderiv
  constructor
  · have hcont1 : Continuous (fun z : Phase => fderiv ℝ (φ t) (z.1, z.2)) :=
      (ContDiff.continuous_fderiv hsm (by norm_num)).comp (continuous_fst.prodMk continuous_snd)
    have hcont2 : Continuous (fun z : Phase =>
        (fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
      hcont1.clm_comp continuous_const
    have hcont3 := (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hcont2
    have hfun : velocityGrad φ t = fun z : Phase =>
        (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := funext hgrad
    rw [hfun]
    exact hcont3
  · intro z
    rw [hgrad z, LinearIsometryEquiv.norm_map]
    have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (φ t) (z.1, z.2))
      (ContinuousLinearMap.inr ℝ Pos Pos)
    have h2 : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := le_of_eq (ContinuousLinearMap.norm_inr ℝ Pos Pos)
    have h3 : ‖fderiv ℝ (φ t) (z.1, z.2)‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]
      exact hφ.bounded t hwin (z.1, z.2) 1 (by norm_num)
    calc ‖(fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (φ t) (z.1, z.2)‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := h1
      _ ≤ K * 1 := mul_le_mul h3 h2 (norm_nonneg _) (hφ.K_pos.le)
      _ = K := mul_one K

/-- The time-slice derivative in the velocity direction, as the joint derivative of `Φ(t,z) = φ t z`. -/
lemma sgi_fderiv_phi {T pad K : ℝ} (hpad : 0 < pad) {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (p : Phase) :
    fderiv ℝ (φ t) p = (fderiv ℝ (fun q : ℝ × Phase => φ q.1 q.2) (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
    unfold paddedWindow; exact isOpen_Ioo.prod isOpen_univ
  have hd : DifferentiableAt ℝ (fun q : ℝ × Phase => φ q.1 q.2) (t, p) :=
    (hφ.time_C1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds ⟨ht, mem_univ _⟩)
  have h := hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)
  exact h.fderiv

lemma sgi_vg_eq {T pad K : ℝ} (hpad : 0 < pad) {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    velocityGrad φ t z = (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun q : ℝ × Phase => φ q.1 q.2) (t, z)).comp
        ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos))) := by
  have hsm : ContDiff ℝ 4 (φ t) := hφ.smooth_phase t ht
  have hd : HasFDerivAt (fun v : Pos => φ t (z.1, v))
      ((fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    ((ContDiff.differentiable hsm (by norm_num) (z.1, z.2)).hasFDerivAt).comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  have hgrad : velocityGrad φ t z = (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    unfold velocityGrad gradient
    congr 1
    exact hd.fderiv
  rw [hgrad, sgi_fderiv_phi hpad hφ ht (z.1, z.2), ContinuousLinearMap.comp_assoc]

lemma sgi_vg_cont {T pad K : ℝ} (hpad : 0 < pad) {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) :
    ContinuousOn (fun q : ℝ × Phase => velocityGrad φ q.1 q.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
    unfold paddedWindow; exact isOpen_Ioo.prod isOpen_univ
  have hD := hφ.time_C1.continuousOn_fderiv_of_isOpen hopen (by norm_num)
  have hL : ContinuousOn (fun q : ℝ × Phase => (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) q).comp
      ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)))
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hD.clm_comp continuousOn_const
  have hV := (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hL
  refine hV.congr ?_
  rintro ⟨t, z⟩ hq
  exact sgi_vg_eq hpad hφ hq.1 z

/-- The clamped velocity gradient `(u,z) |-> nabla_v phi_{clamp u}(z)` is continuous on `R x Phase`. -/
lemma sgi_V_cont {T pad K : ℝ} (hT : 0 < T) (hpad : 0 < pad) {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) :
    Continuous (fun q : ℝ × Phase => velocityGrad φ (fi_clamp T q.1) q.2) := by
  have hmap : ∀ q : ℝ × Phase, ((fi_clamp T q.1, q.2) : ℝ × Phase) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) :=
    fun q => ⟨sgi_Icc_pad hpad (fi_clamp_mem hT q.1), mem_univ _⟩
  exact (sgi_vg_cont hpad hφ).comp_continuous (((fi_clamp_cont T).comp continuous_fst).prodMk continuous_snd) hmap

/-- The force of particle `i` is bounded by the cap `8 / coreRadius^2` (copy of `fe_force_bound` for any `i`). -/
lemma sgi_force_bound_i (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {N : ℕ} (hN0 : 0 < N) (i : Fin N) (Y : Config N) :
    ‖newtonForce ζ β Y i‖ ≤ 8 / coreRadius β N ^ 2 := by
  have hε : 0 < coreRadius β N := sgi_hr β hN0
  have hc0 : 0 ≤ 8 / coreRadius β N ^ 2 := by positivity
  unfold newtonForce CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  have hS : ‖∑ j ∈ Finset.univ.erase i,
      coreForce ζ (coreRadius β N) ((Y i).1 - (Y j).1)‖ ≤ (N : ℝ) * (8 / coreRadius β N ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => sgi_cf_bound hζ hε _)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_erase_le).trans (by simp)
    exact mul_le_mul_of_nonneg_right hcard hc0
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (8 / coreRadius β N ^ 2)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 8 / coreRadius β N ^ 2 := by field_simp

/-- The force of particle `i` is measurable in the configuration (copy of `fe_force_meas` for any `i`). -/
lemma sgi_force_meas_i (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {N : ℕ} (hN0 : 0 < N) (i : Fin N) :
    Measurable (fun Y : Config N => newtonForce ζ β Y i) := by
  have hε : 0 < coreRadius β N := sgi_hr β hN0
  unfold newtonForce CoulombCutoff.particleForce
  have hsum : Measurable (fun Y : Config N => ∑ j ∈ Finset.univ.erase i,
      coreForce ζ (coreRadius β N) ((Y i).1 - (Y j).1)) :=
    Finset.measurable_sum _ (fun j _ => (sgi_cf_meas hζ hε).comp ((measurable_fst.comp
      (measurable_pi_apply _)).sub (measurable_fst.comp (measurable_pi_apply _))))
  exact hsum.const_smul ((N : ℝ)⁻¹)

/-- The particle-side term of `sga_A1`, as a function of `u` (clamped velocity gradient). -/
noncomputable def sgi_G1 (ζ : ℝ → ℝ) (β : ℝ) (T pad : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∫ Z : Config N, (N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ (fi_clamp T u) (particleFlow ζ β u Z i))
      (newtonForce ζ β (particleFlow ζ β u Z) i) ∂(productLaw f 0 N)

/-- The mean-field term of `sga_A1`, as a function of `u`. -/
noncomputable def sgi_G2 (ζ : ℝ → ℝ) (β : ℝ) (T pad : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (u : ℝ) : ℝ :=
  ∫ z : Phase, inner ℝ (velocityGrad φ (fi_clamp T u) z) (fluxField (N := N) ζ β f u (by omega) z.1)
    ∂(firstMarginal (N := N) ζ β f u (by omega))

lemma sgi_G1_meas (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad K C₀ c₀ : ℝ} (hT : 0 < T) (hpad : 0 < pad)
    {f φ : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) {N : ℕ} (hN1 : 1 ≤ N) :
    Measurable (sgi_G1 ζ β T pad f φ N) := by
  haveI := tag_productLaw_probB hf N
  have hN0 : 0 < N := hN1
  have hV := sgi_V_cont hT hpad hφ
  have hX : Measurable (fun q : ℝ × Config N => particleFlow ζ β q.1 q.2) := tag_flow_meas ζ hζ β hN1
  have hH : Measurable (fun q : ℝ × Config N => (N : ℝ)⁻¹ * ∑ i,
      inner ℝ (velocityGrad φ (fi_clamp T q.1) (particleFlow ζ β q.1 q.2 i))
        (newtonForce ζ β (particleFlow ζ β q.1 q.2) i)) := by
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    refine Measurable.inner ?_ ?_
    · exact hV.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp hX))
    · exact (sgi_force_meas_i ζ β hζ hN0 i).comp hX
  have := (hH.stronglyMeasurable.integral_prod_right' (ν := productLaw f 0 N)).measurable
  exact this

lemma sgi_G2_meas (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad K C₀ c₀ : ℝ} (hT : 0 < T) (hpad : 0 < pad)
    {f φ : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 2 ≤ N) :
    Measurable (sgi_G2 ζ β T pad f φ N hN) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  haveI := tag_productLaw_probB hf N
  have hV := sgi_V_cont hT hpad hφ
  have hX0 : Measurable (fun q : ℝ × Config N => particleFlow ζ β q.1 q.2 ⟨0, hN0⟩) :=
    (measurable_pi_apply _).comp (tag_flow_meas ζ hζ β hN1)
  have hHm : Measurable (fun q : ℝ × Config N => inner ℝ (velocityGrad φ (fi_clamp T q.1)
      (particleFlow ζ β q.1 q.2 ⟨0, hN0⟩)) (fe_H ζ β f hN0 q.1 (particleFlow ζ β q.1 q.2 ⟨0, hN0⟩).1)) := by
    refine Measurable.inner ?_ ?_
    · exact hV.measurable.comp (measurable_fst.prodMk hX0)
    · have hpair : Measurable (fun q : ℝ × Config N => ((q.1, (particleFlow ζ β q.1 q.2 ⟨0, hN0⟩).1) : ℝ × Pos)) :=
        measurable_fst.prodMk (measurable_fst.comp hX0)
      have hfe : Measurable (fun p : ℝ × Pos => fe_H ζ β f hN0 p.1 p.2) :=
        (fe_H_sm ζ β hζ hf hN1 hN0).measurable
      have hcomp := hfe.comp hpair
      exact hcomp
  have hcongr : sgi_G2 ζ β T pad f φ N hN = fun u => ∫ Z : Config N,
      inner ℝ (velocityGrad φ (fi_clamp T u) (particleFlow ζ β u Z ⟨0, hN0⟩))
        (fe_H ζ β f hN0 u (particleFlow ζ β u Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N) := by
    funext u
    unfold sgi_G2
    have hg : Measurable (fun z : Phase => inner ℝ (velocityGrad φ (fi_clamp T u) z)
        (fluxField (N := N) ζ β f u (by omega) z.1)) :=
      (hV.measurable.comp (measurable_const.prodMk measurable_id)).inner
        ((fe_flux_meas_base ζ β hζ hf hN1 hN0 u).comp measurable_fst)
    rw [fe_int_first_base ζ β hζ hf hN1 hN0 u _ hg]
    simp only [fe_fluxField_eq_base ζ β hζ hf hN1 hN0]
  rw [hcongr]
  exact (hHm.stronglyMeasurable.integral_prod_right' (ν := productLaw f 0 N)).measurable

/-- An average of `N` numbers of modulus `<= c` has modulus `<= c`. -/
lemma sgi_avg_bound {N : ℕ} (hN0 : 0 < N) (a : Fin N → ℝ) (c : ℝ) (h : ∀ i, ‖a i‖ ≤ c) :
    ‖(N : ℝ)⁻¹ * ∑ i, a i‖ ≤ c := by
  have hNp : (N : ℝ) ≠ 0 := by positivity
  have hNpos : (0 : ℝ) < N := by positivity
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hNpos.le)]
  have h1 : ‖∑ i, a i‖ ≤ (N : ℝ) * c := (norm_sum_le _ _).trans (by
    calc ∑ i, ‖a i‖ ≤ ∑ _i : Fin N, c := Finset.sum_le_sum fun i _ => h i
      _ = (N : ℝ) * c := by simp)
  calc (N : ℝ)⁻¹ * ‖∑ i, a i‖ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * c) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hNpos.le)
    _ = c := by rw [← mul_assoc, inv_mul_cancel₀ hNp, one_mul]

/-- Bound of the force term `G1` uniformly in `u in [0,T]`, from the force cap. -/
lemma sgi_G1_bound (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ K : ℝ} (hpad : 0 < pad)
    {f φ : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ} (hu : u ∈ Icc 0 T) :
    ‖sgi_G1 ζ β T pad f φ N u‖ ≤ K * (8 / coreRadius β N ^ 2) := by
  have hN0 : 0 < N := by omega
  haveI := tag_productLaw_probB hf N
  have hK : 0 ≤ K := hφ.K_pos.le
  have hc0 : 0 ≤ K * (8 / coreRadius β N ^ 2) := mul_nonneg hK (by positivity)
  unfold sgi_G1
  rw [fi_clamp_eq hu]
  have hpt : ∀ Z : Config N, ‖(N : ℝ)⁻¹ * ∑ i, inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i))
      (newtonForce ζ β (particleFlow ζ β u Z) i)‖ ≤ K * (8 / coreRadius β N ^ 2) := fun Z =>
    sgi_avg_bound hN0 (fun i => inner ℝ (velocityGrad φ u (particleFlow ζ β u Z i))
      (newtonForce ζ β (particleFlow ζ β u Z) i)) _ (fun i =>
      (norm_inner_le_norm _ _).trans (mul_le_mul ((sgi_grad_bd hpad hφ u hu).2 _)
        (sgi_force_bound_i ζ β hζ hN0 i _) (norm_nonneg _) hK))
  have h := norm_integral_le_of_norm_le_const (μ := productLaw f 0 N) (ae_of_all _ hpt)
  simpa using h

/-- Pointwise bound of the inner product with the flux field, in real form. -/
lemma sgi_inner_bd {v F E : Pos} {K C₀ : ℝ} (hK : 0 ≤ K) (hv : ‖v‖ ≤ K) (hE : ‖E‖ ≤ C₀) :
    ‖inner ℝ v F‖ ≤ K * ‖F - E‖ + K * C₀ := by
  have hFE : ‖F‖ ≤ ‖F - E‖ + C₀ := by
    have := norm_add_le (F - E) E
    rw [sub_add_cancel] at this
    linarith
  calc ‖inner ℝ v F‖ ≤ ‖v‖ * ‖F‖ := norm_inner_le_norm _ _
    _ ≤ K * (‖F - E‖ + C₀) := mul_le_mul hv hFE (norm_nonneg _) hK
    _ = K * ‖F - E‖ + K * C₀ := by ring

/-- Bound of the mean-field term `G2` uniformly in `u in [0,T]`, from `F7` (`flx_B`) and `|E| <= C0`. -/
lemma sgi_G2_bound (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ K : ℝ} (hpad : 0 < pad)
    {f φ : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ} (hu : u ∈ Icc 0 T) {CB : ℝ} (hCB : 0 ≤ CB)
    (hB : flx_B ζ β f N hN u ≤ ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))) :
    ‖sgi_G2 ζ β T pad f φ N hN u‖ ≤ K * (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) + K * C₀ := by
  have hN1 : 1 ≤ N := by omega
  have hK : 0 ≤ K := hφ.K_pos.le
  have hA : 0 ≤ CB * (N : ℝ) ^ (-(1 / 3 : ℝ)) := mul_nonneg hCB (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (fi_E_bound_base hf hu 0)
  haveI : IsProbabilityMeasure (firstMarginal (N := N) ζ β f u (by omega)) := by
    haveI := flx_prob_base ζ hζ β hf hN1 hu
    unfold firstMarginal
    exact ⟨by rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpt : ∀ z : Phase, ENNReal.ofReal ‖inner ℝ (velocityGrad φ u z)
      (fluxField (N := N) ζ β f u (by omega) z.1)‖ ≤
      ENNReal.ofReal K * ((‖fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1‖₊ : NNReal) : ENNReal)
        + ENNReal.ofReal (K * C₀) := by
    intro z
    have hV : ‖velocityGrad φ u z‖ ≤ K := (sgi_grad_bd hpad hφ u hu).2 z
    have hE : ‖E f u z.1‖ ≤ C₀ := fi_E_bound_base hf hu z.1
    have hreal := sgi_inner_bd (F := fluxField (N := N) ζ β f u (by omega) z.1) (E := E f u z.1) hK hV hE
    calc ENNReal.ofReal ‖inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1)‖
        ≤ ENNReal.ofReal (K * ‖fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1‖ + K * C₀) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal K * ENNReal.ofReal ‖fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1‖
            + ENNReal.ofReal (K * C₀) := by
          rw [ENNReal.ofReal_add (mul_nonneg hK (norm_nonneg _)) (mul_nonneg hK hC0), ENNReal.ofReal_mul hK]
      _ = _ := by simp <;> rfl
  have hint : ∫⁻ z, ENNReal.ofReal ‖inner ℝ (velocityGrad φ u z)
      (fluxField (N := N) ζ β f u (by omega) z.1)‖ ∂(firstMarginal (N := N) ζ β f u (by omega)) ≤
      ENNReal.ofReal (K * (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) + K * C₀) := by
    calc ∫⁻ z, ENNReal.ofReal ‖inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1)‖
          ∂(firstMarginal (N := N) ζ β f u (by omega))
        ≤ ∫⁻ z, (ENNReal.ofReal K * ((‖fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1‖₊ : NNReal) : ENNReal)
            + ENNReal.ofReal (K * C₀)) ∂(firstMarginal (N := N) ζ β f u (by omega)) := lintegral_mono hpt
      _ = ENNReal.ofReal K * ∫⁻ z, ((‖fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1‖₊ : NNReal) : ENNReal)
            ∂(firstMarginal (N := N) ζ β f u (by omega)) + ENNReal.ofReal (K * C₀) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) + ENNReal.ofReal (K * C₀) :=
          add_le_add (mul_le_mul_of_nonneg_left hB zero_le) le_rfl
      _ = ENNReal.ofReal (K * (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) + K * C₀) := by
          rw [ENNReal.ofReal_add (mul_nonneg hK hA) (mul_nonneg hK hC0), ENNReal.ofReal_mul hK,
            ENNReal.ofReal_mul hK]
  unfold sgi_G2
  rw [fi_clamp_eq hu]
  exact (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg hK hA) (mul_nonneg hK hC0)) hint)

end ChaosF.Proofs

namespace ChaosF

open MeasureTheory InformationTheory Set Filter InnerProductSpace intervalIntegral
open scoped ENNReal ContDiff
open ChaosF.Proofs

/-- The flux bounds `F5`, `F6`, `F7` for a class `Cls` with the Hessian bound `flx_HessG` as input. -/
theorem sga_F7G (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hH : ChaosF.Proofs.flx_HessG T Cls) (hM : sgaFlxMainG ζ β T Cls) : flx_F7StmtG ζ β T Cls := by
  have hF5 := ChaosF.Proofs.flx_F5_ofG ζ β T pad C₀ c₀ hζ Cls hCls hH
  have hF6 := ChaosF.Proofs.flx_F6_proofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hM hF5
  exact ChaosF.Proofs.flx_F7_proofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hM hF5 hF6

/-- **A7** (integrability): `u |-> int <J_u, A_u>` is integrable on `[0,t]`, `A_u = nabla_v phi_u`.
Uses `hM` (through `F5`, `F6`, `F7`) for the uniform bound of the mean-field term. -/
theorem sga_A7 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ) (hT : 0 < T)
    (hpad : 0 < pad) (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hH : ChaosF.Proofs.flx_HessG T Cls) (hM : sgaFlxMainG ζ β T Cls)
    (f : ℝ → Phase → ℝ) (hfC : Cls f) (φ : ℝ → Phase → ℝ) (hφ : WeakTest T pad K φ)
    (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos) (hJ : sgaIsFlux ζ β T f N hN J) (t : ℝ) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) (Icc 0 t) := by
  obtain ⟨CB, hCB, hB⟩ := sga_F7G ζ hζ β hβ T pad C₀ c₀ Cls hCls hH hM
  have hf := hCls f hfC
  have hK : 0 ≤ K := hφ.K_pos.le
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  set M : ℝ := K * (8 / coreRadius β N ^ 2) + (K * (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) + K * C₀) with hMdef
  have hbd : ∀ u ∈ Icc 0 T, ‖sgi_G1 ζ β T pad f φ N u - sgi_G2 ζ β T pad f φ N hN u‖ ≤ M := by
    intro u hu
    have h1 := sgi_G1_bound ζ β hζ hpad hf hφ hN hu
    have h2 := sgi_G2_bound ζ β hζ hpad hf hφ hN hu hCB.le (hB f hfC N hN u hu)
    have h3 := norm_sub_le (sgi_G1 ζ β T pad f φ N u) (sgi_G2 ζ β T pad f φ N hN u)
    linarith
  have hmeas : Measurable (fun u => sgi_G1 ζ β T pad f φ N u - sgi_G2 ζ β T pad f φ N hN u) :=
    (sgi_G1_meas ζ β hζ hT hpad hf hφ hN1).sub (sgi_G2_meas ζ β hζ hT hpad hf hφ hN)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hint : IntegrableOn (fun u => sgi_G1 ζ β T pad f φ N u - sgi_G2 ζ β T pad f φ N hN u) (Icc 0 t) := by
    refine Measure.integrableOn_of_bounded (M := M) (by simp) hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact hbd u (hsub hu)
  have hid : ∀ u ∈ Icc 0 T, ∫ z, inner ℝ (J u z) (velocityGrad φ u z) =
      sgi_G1 ζ β T pad f φ N u - sgi_G2 ζ β T pad f φ N hN u := by
    intro u hu
    have hA := sga_A1 ζ hζ β hβ T pad C₀ c₀ f hf N hN J hJ u hu (fun z => velocityGrad φ u z)
      (sgi_grad_bd hpad hφ u hu).1.measurable K (fun z => (sgi_grad_bd hpad hφ u hu).2 z)
    rw [show (fun z => inner ℝ (J u z) (velocityGrad φ u z)) = fun z => inner ℝ (velocityGrad φ u z) (J u z)
      from funext fun z => real_inner_comm _ _]
    unfold sgi_G1 sgi_G2
    rw [fi_clamp_eq hu]
    exact hA
  refine hint.congr_fun ?_ measurableSet_Icc
  intro u hu
  exact (hid u (hsub hu)).symm

end ChaosF
