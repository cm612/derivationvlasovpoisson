module

public import ChaosF.Final.Proofs.SgaDefs
public import ChaosF.Final.Proofs.WeaA

/-! # Job A-R: `sga_A2`, the particle FTC along the Newton flow (prefix `sga_`)

Copy of `wea_a` (`WeaA.lean`) without the datum: the window is `[0,T] ⊆ paddedWindow T pad`, which needs only `pad > 0`
(for `N = 0` both sides vanish since `(0 : ℝ)⁻¹ = 0`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

set_option maxHeartbeats 400000 in
theorem sga_A2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad K : ℝ) (hpad : 0 < pad)
    (φ : ℝ → Phase → ℝ) (hφ : WeakTest T pad K φ) (N : ℕ) (Z₀ : Config N) (hZ : Z₀ ∈ goodInitial ζ β)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (N : ℝ)⁻¹ * ∑ i, φ t (particleFlow ζ β t Z₀ i) - (N : ℝ)⁻¹ * ∑ i, φ 0 (Z₀ i) =
      ∫ u in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (particleFlow ζ β u Z₀ i) +
        inner ℝ (velocityGrad φ u (particleFlow ζ β u Z₀ i)) (newtonForce ζ β (particleFlow ζ β u Z₀) i)) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp
  have key : ∀ u, particleFlow ζ β u Z₀ = Classical.choose hZ u := fun u => by
    unfold particleFlow; rw [dif_pos hZ]
  set γ := Classical.choose hZ with hγdef
  obtain ⟨hγ0, hdist, hder⟩ := Classical.choose_spec hZ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun u => (hder u).continuousAt
  have hγi : ∀ i, Continuous fun u => γ u i := fun i => (continuous_apply i).comp hγc
  have hwin : ∀ u ∈ Icc (0 : ℝ) T, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1, hpad], by linarith [hu.2, hpad]⟩
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hFc : ∀ i, Continuous fun u => newtonForce ζ β (γ u) i := fun i =>
    wea_force_cont hζ.smooth.continuousOn hε hγc hdist i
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
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (N : ℝ)⁻¹ * ∑ i, φ s (γ s i))
    (f' := fun u => (N : ℝ)⁻¹ * ∑ i, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (u, γ u i)
        (1, ((γ u i).2, newtonForce ζ β (γ u) i)))
    (fun u hu => hG u (hwin u (by rw [uIcc_of_le ht0] at hu; exact hsub hu))) hint2
  simp_rw [key]
  rw [intervalIntegral.integral_congr hEq, hFTC]
  rw [show γ 0 = Z₀ from hγ0]

end ChaosF.Proofs
