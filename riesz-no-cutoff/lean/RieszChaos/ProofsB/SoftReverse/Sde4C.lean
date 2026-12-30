module

public import RieszChaos.ProofsB.SoftReverse.Sde4B

/-! # Trace identity for a general kernel `W`: pairing, derivative and the integrated identity
(prefix `sde4_`, part C)

Port of `ExactCoulombIdentityTrace.lean` (`ec_G_eigen` through `ec_pairing_integral_eq_m`).
Main result: `sde4_trace`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {C d T : ℝ} {W : ℝ → Phase → Phase → ℝ}

lemma sde4_G_eigen (O : SdyOps C d T μ W) {r t : ℝ}
    (hr : r ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T)
    (res : HasSpectralResolution (-P_R O.U r t)) (i : res.ι) :
    sde4_G O r t (res.b i) = km_dg (res.lam i) • res.b i := by
  have hu := sde4_isUnit_one_sub O hr ht
  have hM : Ring.inverse (1 - P_R O.U r t) *
      (1 + -P_R O.U r t) = 1 := by
    rw [← sub_eq_add_neg]
    exact Ring.inverse_mul_cancel _ hu
  exact bt_G_eigen (-P_R O.U r t) _ res hM i

lemma sde4_inner_eq (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {s t : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T)
    {κ : Type*} (e : HilbertBasis κ ℝ (Lp ℝ 2 μ)) :
    ⟪hlJ e (sde4_G O s t), hlJ e (sde4_Xop O s t)⟫_ℝ =
      ⟪hlJ e (-P_R O.U s t), hlJ e (O.Tt s)⟫_ℝ := by
  have hu := sde4_isUnit_one_sub O hs ht
  have hMN : (1 - P_R O.U s t) *
      Ring.inverse (1 - P_R O.U s t) = 1 :=
    Ring.mul_inverse_cancel _ hu
  have hNM : Ring.inverse (1 - P_R O.U s t) *
      (1 - P_R O.U s t) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have hPa : (P_R O.U s t)† = P_R O.U s t := by
    unfold P_R
    rw [map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hMa : (1 - P_R O.U s t)† = 1 - P_R O.U s t := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hPa]
  have hAa : (-P_R O.U s t)† = -P_R O.U s t := by
    rw [map_neg, hPa]
  have hMA : (1 - P_R O.U s t) * (-P_R O.U s t) =
      (-P_R O.U s t) * (1 - P_R O.U s t) := by
    noncomm_ring
  have hA := hl_isHilbertSchmidt_neg (sde4_P_HS O hs ht)
  have hT := sde4_T_HS O hWc hWb hs
  exact bt_inner_alg (-P_R O.U s t) (1 - P_R O.U s t)
    (Ring.inverse (1 - P_R O.U s t)) (O.Tt s) e hA hT
    hMN hNM hMa hAa hMA

/-- The pairing identity: `⟪G, X⟫ = - ∫∫ P_{s,t} W_s`. -/
lemma sde4_pairing_eq (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {s t : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T)
    {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 μ)) :
    ⟪hlJ e (sde4_G O s t), hlJ e (sde4_Xop O s t)⟫_ℝ =
      - kernelPairing μ (O.P s t) (W s) := by
  rw [sde4_inner_eq O hWc hWb hs ht e, hl_neg (sde4_P_HS O hs ht) e, inner_neg_left]
  congr 1
  unfold kernelPairing
  have hPm : Measurable (fun p : Phase × Phase => O.P s t p.1 p.2) :=
    (O.P_C1 s hs t ht).continuous.measurable
  have hWm : Measurable (fun p : Phase × Phase => W s p.1 p.2) :=
    (sde4_W_cont hWc hs).measurable
  exact hk_inner (μ := μ) e (k := O.P s t) (l := W s) hPm
    (C := C / d) (fun z z' => by rw [Real.norm_eq_abs]; exact O.P_sup s hs t ht z z')
    hWm (D := B) (fun z z' => by rw [Real.norm_eq_abs]; exact hWb s hs z z')
    (O.P_rep s hs t ht) (O.T_rep s hs)

/-- Derivative of `r ↦ m(-P_R (U) r t)` on `[0,t]`. -/
theorem sde4_deriv (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {t : ℝ} (ht : t ∈ softTimeInterval T) {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 μ)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) :
    HasDerivWithinAt (fun r : ℝ => RieszChaos.m (-P_R O.U r t))
      ⟪hlJ e (sde4_G O s t), hlJ e (sde4_Xop O s t)⟫_ℝ (Set.Icc (0 : ℝ) t) s := by
  have hsP : ∀ r ∈ Set.Icc (0 : ℝ) t, r ∈ softTimeInterval T :=
    fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hsP' : s ∈ softTimeInterval T := hsP s hs
  have hres : ∀ r ∈ Set.Icc (0 : ℝ) t,
      Nonempty (HasSpectralResolution (-P_R O.U r t)) := fun r hr =>
    bt_spectral O.prop (hsP r hr) ht
      (hl_isHilbertSchmidt_neg (sde4_P_HS O (hsP r hr) ht))
  have hsand : ∀ r ∈ Set.Icc (0 : ℝ) t,
      ⟪hlJ e (sde4_G O s t), hlJ e (-P_R O.U r t - -P_R O.U s t)⟫_ℝ ≤
          RieszChaos.m (-P_R O.U r t) - RieszChaos.m (-P_R O.U s t) ∧
        RieszChaos.m (-P_R O.U r t) - RieszChaos.m (-P_R O.U s t) ≤
          ⟪hlJ e (sde4_G O r t), hlJ e (-P_R O.U r t - -P_R O.U s t)⟫_ℝ := by
    intro r hr
    have hBA := hl_isHilbertSchmidt_sub
      (hl_isHilbertSchmidt_neg (sde4_P_HS O (hsP r hr) ht))
      (hl_isHilbertSchmidt_neg (sde4_P_HS O hsP' ht))
    exact bt_sandwich (-P_R O.U s t) (-P_R O.U r t)
      (sde4_G O s t) (sde4_G O r t)
      (hres s hs).some (hres r hr).some e
      (sde4_G_isHS O hsP' ht)
      (sde4_G_isHS O (hsP r hr) ht) hBA
      (sde4_G_eigen O hsP' ht (hres s hs).some)
      (sde4_G_eigen O (hsP r hr) ht (hres r hr).some)
  have htay := sde4_path_taylor O hWc hWb ht e s hs
  have hGc : ContinuousWithinAt (fun r : ℝ => hlJ e (sde4_G O r t))
      (Set.Icc (0 : ℝ) t) s :=
    ((sde4_G_J_cont O ht e) s hsP').mono (fun r hr => hsP r hr)
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨ε, hεpos, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ε ≤ c / (2 * (‖hlJ e (sde4_G O s t)‖ + 1)) :=
    ⟨min (c / (2 * (‖hlJ e (sde4_G O s t)‖ + 1))) 1, lt_min (by positivity) one_pos,
      min_le_right _ _, min_le_left _ _⟩
  obtain ⟨δ₁, hδ₁, hT⟩ := htay ε hεpos
  have hη : 0 < c / (2 * (‖hlJ e (sde4_Xop O s t)‖ + 1)) := by positivity
  obtain ⟨δ₂, hδ₂, hG⟩ := Metric.continuousWithinAt_iff.1 hGc _ hη
  refine hp_eventually_nhdsWithin ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r' hr' hrδ => ?_⟩
  have hPr : IsHilbertSchmidt (-P_R O.U r' t) :=
    hl_isHilbertSchmidt_neg (sde4_P_HS O (hsP r' hr') ht)
  have hPs : IsHilbertSchmidt (-P_R O.U s t) :=
    hl_isHilbertSchmidt_neg (sde4_P_HS O hsP' ht)
  obtain ⟨hL, hU⟩ := hsand r' hr'
  have hD : hlJ e (-P_R O.U r' t - -P_R O.U s t) =
      hlJ e (-P_R O.U r' t) - hlJ e (-P_R O.U s t) := hl_sub hPr hPs e
  rw [hD] at hL hU
  have hTr := hT r' hr' (lt_of_lt_of_le hrδ (min_le_left _ _))
  have hGr' : dist (hlJ e (sde4_G O r' t)) (hlJ e (sde4_G O s t)) <
      c / (2 * (‖hlJ e (sde4_Xop O s t)‖ + 1)) :=
    hG hr' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hrδ (min_le_right _ _))
  rw [dist_eq_norm] at hGr'
  show ‖RieszChaos.m (-P_R O.U r' t) - RieszChaos.m (-P_R O.U s t) -
      (r' - s) * ⟪hlJ e (sde4_G O s t), hlJ e (sde4_Xop O s t)⟫_ℝ‖ ≤ c * ‖r' - s‖
  set g := hlJ e (sde4_G O s t) with hg
  set g' := hlJ e (sde4_G O r' t) with hg'
  set X := hlJ e (sde4_Xop O s t) with hXd
  set Dd := hlJ e (-P_R O.U r' t) - hlJ e (-P_R O.U s t) with hDd
  set φr := RieszChaos.m (-P_R O.U r' t) with hφr
  set φs := RieszChaos.m (-P_R O.U s t) with hφs
  have hIR : ⟪g, Dd⟫_ℝ - (r' - s) * ⟪g, X⟫_ℝ = ⟪g, Dd - (r' - s) • X⟫_ℝ := by
    simp only [inner_sub_right, real_inner_smul_right]
  have hR1 := abs_le.1 (abs_real_inner_le_norm g (Dd - (r' - s) • X))
  have hG1 : ⟪g', Dd⟫_ℝ - ⟪g, Dd⟫_ℝ = ⟪g' - g, Dd⟫_ℝ := (inner_sub_left _ _ _).symm
  have hG2 := abs_le.1 (abs_real_inner_le_norm (g' - g) Dd)
  have hDdb : ‖Dd‖ ≤ (‖X‖ + 1) * |r' - s| := by
    have h1 : Dd = (r' - s) • X + (Dd - (r' - s) • X) := by abel
    calc ‖Dd‖ = ‖(r' - s) • X + (Dd - (r' - s) • X)‖ := by rw [← h1]
      _ ≤ ‖(r' - s) • X‖ + ‖Dd - (r' - s) • X‖ := norm_add_le _ _
      _ ≤ |r' - s| * ‖X‖ + ε * |r' - s| := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (le_of_eq (by ring)) hTr
      _ ≤ (‖X‖ + 1) * |r' - s| := by
          nlinarith [abs_nonneg (r' - s), norm_nonneg X]
  have hkey1 : ‖g' - g‖ * ‖Dd‖ ≤ c / 2 * |r' - s| := by
    have hq : ‖g' - g‖ * (‖X‖ + 1) ≤ c / 2 := by
      have hpos : (0 : ℝ) < 2 * (‖X‖ + 1) := by positivity
      rw [lt_div_iff₀ hpos] at hGr'
      nlinarith
    calc ‖g' - g‖ * ‖Dd‖ ≤ ‖g' - g‖ * ((‖X‖ + 1) * |r' - s|) :=
          mul_le_mul_of_nonneg_left hDdb (norm_nonneg _)
      _ = (‖g' - g‖ * (‖X‖ + 1)) * |r' - s| := by ring
      _ ≤ c / 2 * |r' - s| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hkey2 : ‖g‖ * ‖Dd - (r' - s) • X‖ ≤ c / 2 * |r' - s| := by
    have hpos : (0 : ℝ) < 2 * (‖g‖ + 1) := by positivity
    have hq : ε * (‖g‖ + 1) ≤ c / 2 := by
      rw [le_div_iff₀ hpos] at hε2
      nlinarith
    calc ‖g‖ * ‖Dd - (r' - s) • X‖ ≤ ‖g‖ * (ε * |r' - s|) :=
          mul_le_mul_of_nonneg_left hTr (norm_nonneg _)
      _ = (ε * ‖g‖) * |r' - s| := by ring
      _ ≤ c / 2 * |r' - s| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          nlinarith [norm_nonneg g]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [abs_nonneg (r' - s)]

/-- The integrated identity: `∫_0^t ∫∫ P_{s,t} W_s = m(A_t)` together with the integrability. -/
theorem sde4_pairing_integral_eq_m (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {t : ℝ} (ht : t ∈ softTimeInterval T) {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 μ)) :
    IntervalIntegrable (fun s : ℝ => kernelPairing μ (O.P s t) (W s)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, kernelPairing μ (O.P s t) (W s)) =
        RieszChaos.m (A_t_R O.U t) := by
  have hIcc : Set.Icc (0 : ℝ) t ⊆ softTimeInterval T :=
    fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hF_cont : ContinuousOn (fun s : ℝ =>
      ⟪hlJ e (sde4_G O s t), hlJ e (sde4_Xop O s t)⟫_ℝ) (Set.Icc 0 t) :=
    (ContinuousOn.inner (sde4_G_J_cont O ht e)
      (sde4_Xop_J_cont O hWc hWb ht e)).mono hIcc
  have hKF : ∀ s ∈ Set.Icc (0 : ℝ) t, kernelPairing μ (O.P s t) (W s) =
      -⟪hlJ e (sde4_G O s t), hlJ e (sde4_Xop O s t)⟫_ℝ := fun s hs => by
    have := sde4_pairing_eq O hWc hWb (hIcc hs) ht e
    linarith
  have hK_cont : ContinuousOn (fun s : ℝ => kernelPairing μ (O.P s t) (W s))
      (Set.Icc 0 t) :=
    (hF_cont.neg).congr hKF
  have hφc : ContinuousOn (fun s : ℝ => RieszChaos.m (-P_R O.U s t))
      (Set.Icc 0 t) := fun s hs => (sde4_deriv O hWc hWb ht e hs).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => RieszChaos.m (-P_R O.U s t))
        ⟪hlJ e (sde4_G O x t), hlJ e (sde4_Xop O x t)⟫_ℝ x := fun x hx =>
    (sde4_deriv O hWc hWb ht e (Set.Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hFint := hF_cont.intervalIntegrable_of_Icc (μ := volume) ht.1
  have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hφc hderiv hFint
  have hKint := hK_cont.intervalIntegrable_of_Icc (μ := volume) ht.1
  have hKeq : (∫ s in (0 : ℝ)..t, kernelPairing μ (O.P s t) (W s)) =
      -∫ s in (0 : ℝ)..t,
        ⟪hlJ e (sde4_G O s t), hlJ e (sde4_Xop O s t)⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht.1] at hs
    exact hKF s hs
  refine ⟨hKint, ?_⟩
  rw [hKeq, hFT]
  have hPt : P_R O.U t t = 0 := by
    unfold P_R
    rw [O.prop.identity t ht]
    ext x
    simp
  have hm0 : RieszChaos.m (-P_R O.U t t) = 0 := by
    rw [hPt, neg_zero, RieszChaos.m_zero]
  show -(RieszChaos.m (-P_R O.U t t) -
    RieszChaos.m (-P_R O.U 0 t)) = RieszChaos.m (A_t_R O.U t)
  rw [hm0]
  unfold A_t_R
  ring

/-- **Trace identity** for a general kernel `W` (prefix `sde4_`).

For a probability measure `μ`, an open-positive-free general kernel `W` continuous on `[0,T]×Phase²`
and bounded there (`hWc`, `hWb`), and operator data `O : SdyOps C d T μ W`, for `t ∈ [0,T]`
the time integral of the pairing `∫∫ P_{s,t}(z,z') W_s(z,z') dμ dμ` equals
`m (A_t^R)` (`A_t^R = -P^R_{0,t}`), and the integrand is interval integrable on `[0,t]`. -/
theorem sde4_trace (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {t : ℝ} (ht : t ∈ softTimeInterval T) :
    IntervalIntegrable (fun s : ℝ => ∫ z, (∫ z', O.P s t z z' * W s z z' ∂μ) ∂μ)
        volume 0 t ∧
      (∫ s in (0 : ℝ)..t, ∫ z, (∫ z', O.P s t z z' * W s z z' ∂μ) ∂μ) =
        RieszChaos.m (A_t_R O.U t) := by
  obtain ⟨κ, e, hκ⟩ := hk_exists_countable_basis μ
  have : Countable κ := hκ
  exact sde4_pairing_integral_eq_m O hWc hWb ht e

end RieszChaos.ProofsB
