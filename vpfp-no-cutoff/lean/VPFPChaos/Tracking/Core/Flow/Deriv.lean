module

public import VPFPChaos.Tracking.Core.Flow.Diff

/-!
# Differentiability of the endpoint map with respect to the initial phase

Theorem `trkCF_hasFDerivAt`: the endpoint map `Φ` of integral solutions of a Lipschitz ODE with
`C¹` dependence is Fréchet differentiable at every point, and its derivative is the value at
time `t` of the linearized solution.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open MeasureTheory Set Metric Filter Topology

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]

lemma trkCF_clamp_mem {s t : ℝ} (hst : s ≤ t) (r : ℝ) : trkCF_clamp s t r ∈ Icc s t :=
  ⟨le_max_left _ _, max_le hst (min_le_right _ _)⟩

lemma trkCF_clamp_eq {s t r : ℝ} (hr : r ∈ Icc s t) : trkCF_clamp s t r = r := by
  unfold trkCF_clamp
  rw [min_eq_left hr.2, max_eq_right hr.1]

/-- Integral Grönwall bound for a function given by an integral of a bounded-by-linear integrand. -/
lemma trkCF_integral_bound {e f : ℝ → V} {s t c₁ L : ℝ} (hst : s ≤ t) (hL : 0 ≤ L)
    (hc₁ : 0 ≤ c₁) (hecont : ContinuousOn e (Icc s t)) (hfc : ContinuousOn f (Icc s t))
    (hrep : ∀ u ∈ Icc s t, e u = ∫ r in s..u, f r)
    (hf : ∀ r ∈ Icc s t, ‖f r‖ ≤ c₁ + L * ‖e r‖) :
    ∀ u ∈ Icc s t, ‖e u‖ ≤ c₁ * (t - s) * Real.exp (L * (t - s)) := by
  have hnc : ContinuousOn (fun r => ‖e r‖) (Icc s t) := hecont.norm
  have hnn : ∀ r ∈ Icc s t, 0 ≤ ‖e r‖ := fun r _ => norm_nonneg _
  have hstep : ∀ u ∈ Icc s t, ‖e u‖ ≤ c₁ * (t - s) + L * ∫ r in s..u, ‖e r‖ := by
    intro u hu
    have hsu : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
    have hI1 : IntervalIntegrable (fun r => ‖f r‖) volume s u :=
      ((hfc.mono hsu).norm).intervalIntegrable_of_Icc hu.1
    have hI2 : IntervalIntegrable (fun r => c₁ + L * ‖e r‖) volume s u :=
      ((continuousOn_const.add (continuousOn_const.mul (hnc.mono hsu))).intervalIntegrable_of_Icc
        hu.1)
    rw [hrep u hu]
    refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
    refine (intervalIntegral.integral_mono_on hu.1 hI1 hI2 ?_).trans ?_
    · intro r hr
      exact hf r ⟨hr.1, hr.2.trans hu.2⟩
    · rw [intervalIntegral.integral_add intervalIntegrable_const
        (((hnc.mono hsu).const_mul L).intervalIntegrable_of_Icc hu.1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      have : c₁ * (u - s) ≤ c₁ * (t - s) := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hc₁
      linarith
  have hG := VPFPChaos.Tracking.S2.trkS2_gronwall_integral hst hnc hnn
    (mul_nonneg hc₁ (sub_nonneg.2 hst)) hL hstep
  intro u hu
  refine (hG u hu).trans ?_
  have hexp : Real.exp (L * (u - s)) ≤ Real.exp (L * (t - s)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hL)
  exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hc₁ (sub_nonneg.2 hst))

/-- The endpoint map of a Lipschitz ODE is Fréchet differentiable in the initial phase, and its
derivative is the value at time `t` of the linearized solution along the trajectory. -/
theorem trkCF_hasFDerivAt {G : ℝ → V → V} {Dg : ℝ → V → V →L[ℝ] V} {T L K₂ : ℝ}
    (hc : ContinuousOn (fun p : ℝ × V => G p.1 p.2) (Icc 0 T ×ˢ univ))
    (hlip : ∀ r ∈ Icc (0 : ℝ) T, ∀ y y' : V, ‖G r y - G r y'‖ ≤ L * ‖y - y'‖)
    (hL : 0 ≤ L)
    (hd : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, HasFDerivAt (G r) (Dg r y) y)
    (hDc : ContinuousOn (fun p : ℝ × V => Dg p.1 p.2) (Icc 0 T ×ˢ univ))
    (hDn : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, ‖Dg r y‖ ≤ L)
    (hDl : ∀ r ∈ Icc (0 : ℝ) T, ∀ y y' : V, ‖Dg r y - Dg r y'‖ ≤ K₂ * ‖y - y'‖)
    (hK₂ : 0 ≤ K₂)
    {s t : ℝ} (hsub : Icc s t ⊆ Icc 0 T) (hst : s ≤ t) {Φ : V → V}
    (hΦ : ∀ z, ∃ γ : ℝ → V, trkCF_IsSol G s t γ ∧ γ s = z ∧ Φ z = γ t) (z : V) :
    ∃ Lz : V →L[ℝ] V, HasFDerivAt Φ Lz z ∧
      ∀ (γ η : ℝ → V) (h : V), trkCF_IsSol G s t γ → γ s = z →
        trkCF_linSol Dg γ s t η h → Lz h = η t := by
  obtain ⟨γ₀, hγ₀, hγ₀s, hΦz⟩ := hΦ z
  set C : ℝ → V →L[ℝ] V := fun r => Dg r (γ₀ (trkCF_clamp s t r)) with hCdef
  have hcl : Continuous (trkCF_clamp s t) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hγ₀c : ContinuousOn (fun r => γ₀ (trkCF_clamp s t r)) univ :=
    hγ₀.1.comp hcl.continuousOn (fun r _ => trkCF_clamp_mem hst r)
  have hCc : ContinuousOn (fun p : ℝ × V => C p.1 p.2) (Icc 0 T ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × V => (p.1, γ₀ (trkCF_clamp s t p.1)))
        (Icc 0 T ×ˢ univ) :=
      continuous_fst.continuousOn.prodMk
        (hγ₀c.comp continuous_fst.continuousOn (fun p _ => mem_univ _))
    have h2 : ContinuousOn (fun p : ℝ × V => Dg p.1 (γ₀ (trkCF_clamp s t p.1)))
        (Icc 0 T ×ˢ univ) :=
      hDc.comp h1 (fun p hp => ⟨hp.1, mem_univ _⟩)
    have happ : Continuous (fun q : (V →L[ℝ] V) × V => q.1 q.2) :=
      isBoundedBilinearMap_apply.continuous
    exact happ.comp_continuousOn (h2.prodMk continuousOn_snd)
  have hCn : ∀ r ∈ Icc (0 : ℝ) T, ‖C r‖ ≤ L := fun r hr => hDn r hr _
  have hClip : ∀ r ∈ Icc (0 : ℝ) T, ∀ v v' : V, ‖C r v - C r v'‖ ≤ L * ‖v - v'‖ := by
    intro r hr v v'
    rw [← map_sub]
    exact ((C r).le_opNorm (v - v')).trans (mul_le_mul_of_nonneg_right (hCn r hr) (norm_nonneg _))
  have hC0 : ∀ r ∈ Icc (0 : ℝ) T, ‖C r 0‖ ≤ 0 := fun r _ => by simp
  set b := Module.finBasis ℝ V with hb
  have hlin : ∀ i, ∃ η : ℝ → V, trkCF_IsSol (fun r v => C r v) s t η ∧ η s = b i :=
    fun i => trkCF_exists (G := fun r v => C r v) (L := L) (B := 0) hCc hClip hC0 hL le_rfl
      hsub hst (b i)
  choose η hη using hlin
  have hrep_sum : ∀ x : V, trkCF_IsSol (fun r v => C r v) s t
      (fun u => ∑ i, b.coord i x • η i u) ∧ (∑ i, b.coord i x • η i s = x) := by
    intro x
    refine ⟨trkCF_lin_sum hCc hsub Finset.univ (fun i => b.coord i x) η
      (fun i _ => (hη i).1), ?_⟩
    simp only [(hη _).2, Module.Basis.coord_apply]
    exact b.sum_repr x
  have hrep : ∀ (ζ : ℝ → V) (x : V), trkCF_IsSol (fun r v => C r v) s t ζ → ζ s = x →
      ∀ u ∈ Icc s t, ζ u = ∑ i, b.coord i x • η i u := by
    intro ζ x hζ hζs u hu
    obtain ⟨hψ, hψs⟩ := hrep_sum x
    have hd' := trkCF_diff_le hCc hClip hL hsub hst hζ hψ u hu
    have h0 : ζ s - ∑ i, b.coord i x • η i s = 0 := by rw [hζs, hψs, sub_self]
    rw [h0, norm_zero, zero_mul] at hd'
    have := norm_le_zero_iff.1 hd'
    exact sub_eq_zero.1 this
  set Lz : V →L[ℝ] V := ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (η i t)
    with hLz
  have hLz_apply : ∀ x, Lz x = ∑ i, b.coord i x • η i t := by
    intro x
    simp [hLz]
  refine ⟨Lz, ?_, ?_⟩
  · set D : ℝ := Real.exp (L * (t - s)) with hD
    have hest : ∀ x : V, ‖Φ (z + x) - Φ z - Lz x‖ ≤ (K₂ * (t - s) * D ^ 3) * ‖x‖ ^ 2 := by
      intro x
      obtain ⟨γ', hγ', hγ's, hΦx⟩ := hΦ (z + x)
      obtain ⟨hζsol, hζs⟩ := hrep_sum x
      set ζ : ℝ → V := fun u => ∑ i, b.coord i x • η i u with hζdef
      have hζs' : ζ s = x := hζs
      have hδ : ∀ u ∈ Icc s t, ‖γ' u - γ₀ u‖ ≤ ‖x‖ * D := by
        intro u hu
        have hd' := trkCF_diff_le hc hlip hL hsub hst hγ' hγ₀ u hu
        have hxs : γ' s - γ₀ s = x := by rw [hγ's, hγ₀s]; abel
        rw [hxs] at hd'
        refine hd'.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hL)
      set c₁ : ℝ := K₂ * (‖x‖ * D) ^ 2 with hc₁
      have hc₁0 : 0 ≤ c₁ := by positivity
      set e : ℝ → V := fun u => γ' u - γ₀ u - ζ u with he
      set f : ℝ → V := fun r => G r (γ' r) - G r (γ₀ r) - C r (ζ r) with hf
      have hγ'c : ContinuousOn γ' (Icc s t) := hγ'.1
      have hγ₀c' : ContinuousOn γ₀ (Icc s t) := hγ₀.1
      have hζc : ContinuousOn ζ (Icc s t) := hζsol.1
      have hI1c := trkCF_integrand_continuousOn hc hsub hγ'c
      have hI2c := trkCF_integrand_continuousOn hc hsub hγ₀c'
      have hI3c := trkCF_integrand_continuousOn (G := fun r v => C r v) hCc hsub hζc
      have hfc : ContinuousOn f (Icc s t) := (hI1c.sub hI2c).sub hI3c
      have hecont : ContinuousOn e (Icc s t) := (hγ'c.sub hγ₀c').sub hζc
      have hrepe : ∀ u ∈ Icc s t, e u = ∫ r in s..u, f r := by
        intro u hu
        have hsu : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
        have I1 : IntervalIntegrable (fun r => G r (γ' r)) volume s u :=
          (hI1c.mono hsu).intervalIntegrable_of_Icc hu.1
        have I2 : IntervalIntegrable (fun r => G r (γ₀ r)) volume s u :=
          (hI2c.mono hsu).intervalIntegrable_of_Icc hu.1
        have I3 : IntervalIntegrable (fun r => C r (ζ r)) volume s u :=
          (hI3c.mono hsu).intervalIntegrable_of_Icc hu.1
        have hγ'u := hγ'.2 u hu
        have hγ₀u := hγ₀.2 u hu
        have hζu := hζsol.2 u hu
        show γ' u - γ₀ u - ζ u = ∫ r in s..u, (G r (γ' r) - G r (γ₀ r) - C r (ζ r))
        rw [intervalIntegral.integral_sub (I1.sub I2) I3, intervalIntegral.integral_sub I1 I2]
        rw [hγ'u, hγ₀u]
        have hζu' : ζ u = ζ s + ∫ r in s..u, C r (ζ r) := hζu
        rw [hζu', hγ's, hγ₀s, hζs']
        abel
      have hf_bd : ∀ r ∈ Icc s t, ‖f r‖ ≤ c₁ + L * ‖e r‖ := by
        intro r hr
        have hr0 : r ∈ Icc (0 : ℝ) T := hsub hr
        have hCr : C r = Dg r (γ₀ r) := by
          simp only [hCdef]; rw [trkCF_clamp_eq hr]
        have hT := trkCF_taylor (G := G r) (Dg := Dg r) (hd r hr0) (hDl r hr0) hK₂ (γ₀ r) (γ' r)
        have hn : ‖γ' r - γ₀ r‖ ≤ ‖x‖ * D := hδ r hr
        have hn2 : K₂ * ‖γ' r - γ₀ r‖ ^ 2 ≤ c₁ := by
          rw [hc₁]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hK₂
        have hdecomp : f r = (G r (γ' r) - G r (γ₀ r) - Dg r (γ₀ r) (γ' r - γ₀ r))
            + C r (e r) := by
          simp only [hf, he]
          rw [hCr]
          simp only [map_sub]
          abel
        have hCe : ‖C r (e r)‖ ≤ L * ‖e r‖ :=
          ((C r).le_opNorm (e r)).trans (mul_le_mul_of_nonneg_right (hCn r hr0) (norm_nonneg _))
        rw [hdecomp]
        calc ‖(G r (γ' r) - G r (γ₀ r) - Dg r (γ₀ r) (γ' r - γ₀ r)) + C r (e r)‖
            ≤ ‖G r (γ' r) - G r (γ₀ r) - Dg r (γ₀ r) (γ' r - γ₀ r)‖ + ‖C r (e r)‖ :=
              norm_add_le _ _
          _ ≤ K₂ * ‖γ' r - γ₀ r‖ ^ 2 + L * ‖e r‖ := add_le_add hT hCe
          _ ≤ c₁ + L * ‖e r‖ := by linarith
      have hbound := trkCF_integral_bound hst hL hc₁0 hecont hfc hrepe hf_bd
      have hΦdiff : Φ (z + x) - Φ z - Lz x = e t := by
        rw [hΦx, hΦz, hLz_apply]
      rw [hΦdiff]
      calc ‖e t‖ ≤ c₁ * (t - s) * D := hbound t ⟨hst, le_rfl⟩
        _ = (K₂ * (t - s) * D ^ 3) * ‖x‖ ^ 2 := by rw [hc₁]; ring
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hO : (fun h : V => Φ (z + h) - Φ z - Lz h) =O[𝓝 0] (fun h : V => ‖h‖ ^ 2) := by
      refine Asymptotics.IsBigO.of_bound (K₂ * (t - s) * D ^ 3) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hest x
    exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (by norm_num))
  · intro γ ζ h hγ hγz hlinear
    have hγeq : ∀ u ∈ Icc s t, γ u = γ₀ u := by
      intro u hu
      have hd' := trkCF_diff_le hc hlip hL hsub hst hγ hγ₀ u hu
      rw [hγz, hγ₀s, sub_self, norm_zero, zero_mul] at hd'
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hd')
    unfold trkCF_linSol at hlinear
    obtain ⟨hlsol, hζ0⟩ := hlinear
    have hcoef : (fun r v => Dg r (γ (trkCF_clamp s t r)) v) = (fun r v => C r v) := by
      funext r v
      simp only [hCdef]
      rw [hγeq _ (trkCF_clamp_mem hst r)]
    rw [hcoef] at hlsol
    rw [hLz_apply, ← hrep ζ h hlsol hζ0 t ⟨hst, le_rfl⟩]

end VPFPChaos.Tracking.Core.Flow
