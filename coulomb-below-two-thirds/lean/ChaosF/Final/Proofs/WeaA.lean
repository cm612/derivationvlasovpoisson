module

public import ChaosF.Final.Proofs.WeaChain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Job W, step (a): particle FTC along the Newton flow (prefix `wea_`)

`wea_a`: for `Z₀` in `goodInitial`, `q sum phi_t(Z_i(t))` minus its value at `0` is the time integral of
`q sum (D_0 phi + <nabla_v phi, F_i>)(Z_i(u))`, with `F_i = newtonForce`; the integrand is continuous on `[0,T]`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- `coreForce` is continuous away from `0` (copy of `coreForce_contAt`). -/
theorem wea_coreForce_contAt {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε) {x : Pos}
    (hx : x ≠ 0) : ContinuousAt (coreForce ζ ε) x := by
  have hr : 0 < ‖x‖ / ε := div_pos (norm_pos_iff.2 hx) hε
  have hζc : ContinuousAt ζ (‖x‖ / ε) := hζ.continuousAt (Ici_mem_nhds hr)
  have hg : ContinuousAt (coreProfile ζ) (‖x‖ / ε) := by
    unfold coreProfile
    refine ContinuousAt.add (ContinuousAt.mul hζc ?_) (ContinuousAt.mul (continuousAt_const.sub hζc) ?_)
    · exact continuousAt_id.rpow_const (Or.inl hr.ne')
    · exact continuousAt_id.rpow_const (Or.inl hr.ne')
  have hr' : ContinuousAt (fun y : Pos => ‖y‖ / ε) x := (continuous_norm.div_const ε).continuousAt
  have hprof : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖ / ε)) x :=
    ContinuousAt.comp (f := fun y : Pos => ‖y‖ / ε) hg hr'
  have hcf : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x :=
    (continuousAt_const.mul hprof).smul
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
  refine hcf.congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [coreForce, hy]

/-- The force along a collision-free continuous trajectory is continuous. -/
theorem wea_force_cont {N : ℕ} {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {β : ℝ} (hε : 0 < coreRadius β N)
    {γ : ℝ → Config N} (hγc : Continuous γ) (hdist : ∀ u, DistinctPositions (γ u)) (i : Fin N) :
    Continuous fun u => newtonForce ζ β (γ u) i := by
  have hγi : ∀ k : Fin N, Continuous fun u => (γ u k).1 := fun k =>
    continuous_fst.comp ((continuous_apply k).comp hγc)
  unfold newtonForce CoulombCutoff.particleForce
  refine Continuous.const_smul ?_ ((N : ℝ)⁻¹)
  refine continuous_finsetSum _ fun j hj => ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hx : ∀ u, (γ u i).1 - (γ u j).1 ≠ 0 :=
    fun u => sub_ne_zero.2 (hdist u i j hij)
  have hxc : Continuous fun u => (γ u i).1 - (γ u j).1 := (hγi i).sub (hγi j)
  exact continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (f := fun u => (γ u i).1 - (γ u j).1)
      (wea_coreForce_contAt hζ hε (hx u)) hxc.continuousAt

theorem wea_a (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (T pad C₀ c₀ K : ℝ) (f φ : ℝ → Phase → ℝ)
    (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 2 ≤ N) (Z₀ : Config N)
    (hZ : Z₀ ∈ goodInitial ζ β) (t : ℝ) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun u => (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (particleFlow ζ β u Z₀ i) +
      inner ℝ (velocityGrad φ u (particleFlow ζ β u Z₀ i)) (newtonForce ζ β (particleFlow ζ β u Z₀) i)))
      volume 0 t ∧
    (N : ℝ)⁻¹ * ∑ i, φ t (particleFlow ζ β t Z₀ i) - (N : ℝ)⁻¹ * ∑ i, φ 0 (Z₀ i) =
      ∫ u in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (particleFlow ζ β u Z₀ i) +
        inner ℝ (velocityGrad φ u (particleFlow ζ β u Z₀ i)) (newtonForce ζ β (particleFlow ζ β u Z₀) i)) := by
  have key : ∀ u, particleFlow ζ β u Z₀ = Classical.choose hZ u := fun u => by
    unfold particleFlow; rw [dif_pos hZ]
  set γ := Classical.choose hZ with hγdef
  obtain ⟨hγ0, hdist, hder⟩ := Classical.choose_spec hZ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun u => (hder u).continuousAt
  have hγi : ∀ i, Continuous fun u => γ u i := fun i => (continuous_apply i).comp hγc
  have hwin : ∀ u ∈ Icc (0 : ℝ) T, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos, hf.T_pos]⟩
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hFc : ∀ i, Continuous fun u => newtonForce ζ β (γ u) i := fun i =>
    wea_force_cont hζ.smooth.continuousOn hε hγc hdist i
  -- continuity of the integrand (in the form of the directional derivative)
  have hΦc : ContinuousOn (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2)) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hφ.time_C1.continuousOn_fderiv_of_isOpen (by unfold paddedWindow; exact isOpen_Ioo.prod isOpen_univ) (by norm_num)
  have hDcont : ∀ i, ContinuousOn (fun u => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)
      (1, ((γ u i).2, newtonForce ζ β (γ u) i))) (Icc 0 T) := by
    intro i
    have hmap : MapsTo (fun u => (u, γ u i)) (Icc 0 T) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      fun u hu => ⟨hwin u hu, mem_univ _⟩
    have hg1 : ContinuousOn (fun u => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)) (Icc 0 T) :=
      hΦc.comp ((continuous_id.prodMk (hγi i)).continuousOn) hmap
    have hg2 : ContinuousOn (fun u => ((1 : ℝ), ((γ u i).2, newtonForce ζ β (γ u) i))) (Icc 0 T) :=
      continuousOn_const.prodMk ((continuous_snd.comp (hγi i)).continuousOn.prodMk (hFc i).continuousOn)
    exact hg1.clm_apply hg2
  -- the derivative of each particle term
  have hD : ∀ i, ∀ u ∈ paddedWindow T pad, HasDerivAt (fun s => φ s (γ s i))
      (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i) (1, ((γ u i).2, newtonForce ζ β (γ u) i))) u := by
    intro i u hu
    have hc : HasDerivAt (fun s => γ s i) ((γ u i).2, newtonForce ζ β (γ u) i) u :=
      (ContinuousLinearMap.proj i : Config N →L[ℝ] Phase).hasFDerivAt.comp_hasDerivAt u (hder u)
    have h1 := wea_chain T pad K φ hφ hu (fun s => γ s i) (newtonForce ζ β (γ u) i) hc
    convert h1 using 1
    exact (wea_dir T pad K φ hφ hu (γ u i) (newtonForce ζ β (γ u) i)).symm
  have hG : ∀ u ∈ paddedWindow T pad, HasDerivAt (fun s => (N : ℝ)⁻¹ * ∑ i, φ s (γ s i))
      ((N : ℝ)⁻¹ * ∑ i, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)
        (1, ((γ u i).2, newtonForce ζ β (γ u) i))) u := by
    intro u hu
    have h := (HasDerivAt.sum (u := Finset.univ) (fun i _ => hD i u hu)).const_mul ((N : ℝ)⁻¹)
    convert h using 1
    funext s
    simp [Finset.sum_apply]
  have ht0 : 0 ≤ t := ht.1
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hEq : EqOn (fun u => (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (γ u i) +
      inner ℝ (velocityGrad φ u (γ u i)) (newtonForce ζ β (γ u) i)))
      (fun u => (N : ℝ)⁻¹ * ∑ i, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)
        (1, ((γ u i).2, newtonForce ζ β (γ u) i))) (uIcc 0 t) := by
    intro u hu
    rw [uIcc_of_le ht0] at hu
    have hu' : u ∈ paddedWindow T pad := hwin u (hsub hu)
    simp only
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact wea_dir T pad K φ hφ hu' (γ u i) (newtonForce ζ β (γ u) i)
  have hc2 : ContinuousOn (fun u => (N : ℝ)⁻¹ * ∑ i, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)
      (1, ((γ u i).2, newtonForce ζ β (γ u) i))) (uIcc 0 t) := by
    rw [uIcc_of_le ht0]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => (hDcont i).mono hsub)
  have hint2 : IntervalIntegrable (fun u => (N : ℝ)⁻¹ * ∑ i, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)
      (1, ((γ u i).2, newtonForce ζ β (γ u) i))) volume 0 t :=
    hc2.intervalIntegrable
  have hint : IntervalIntegrable (fun u => (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (γ u i) +
      inner ℝ (velocityGrad φ u (γ u i)) (newtonForce ζ β (γ u) i))) volume 0 t :=
    hint2.congr ((hEq.mono Set.uIoc_subset_uIcc).symm)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (N : ℝ)⁻¹ * ∑ i, φ s (γ s i))
    (f' := fun u => (N : ℝ)⁻¹ * ∑ i, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)
        (1, ((γ u i).2, newtonForce ζ β (γ u) i)))
    (fun u hu => hG u (hwin u (by rw [uIcc_of_le ht0] at hu; exact hsub hu))) hint2
  simp_rw [key]
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr hEq, hFTC]
  rw [show γ 0 = Z₀ from hγ0]

end ChaosF
