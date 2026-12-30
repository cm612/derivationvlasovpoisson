module

public import RieszChaos.ProofsB.SoftReverse.SdgVolS
public import RieszChaos.ProofsB.SoftReverse.SdkBound
public import RieszChaos.ProofsB.SoftReverse.SdkWk2
public import RieszChaos.ProofsB.SoftReverse.SdtMeas
public import RieszChaos.ProofsB.SoftReverse.SdtRowMain

/-! # The time-integrated symmetric kernel `∫_s^t sdyB` (prefix `sdg_`, item (1) input)

`∫_{z'} (∫_s^t b_u(z,z') du)² ≤ 8 C_W² (∫_{z'} (∫_s^t E₂(X_u(z,z')) du)² + (t-s)²)`,
with `C_W` from `sdk_W_bound`. Time is clamped to `[0,T]` so that all integrands are globally continuous. -/

@[expose] public section

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

/-- Clamping of the time variable to `[0,T]`. -/
noncomputable def sdgClamp (T u : ℝ) : ℝ := max 0 (min u T)

lemma sdgClamp_mem {T : ℝ} (hT : 0 < T) (u : ℝ) : sdgClamp T u ∈ softTimeInterval T :=
  ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

lemma sdgClamp_eq {T u : ℝ} (hu : u ∈ softTimeInterval T) : sdgClamp T u = u := by
  obtain ⟨h0, h1⟩ := hu
  unfold sdgClamp
  rw [min_eq_left h1, max_eq_right h0]

lemma sdgClamp_cont (T : ℝ) : Continuous (sdgClamp T) := by
  unfold sdgClamp; fun_prop

set_option maxHeartbeats 800000 in
lemma sdg_comp_W {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (f : ℝ → ℝ) (hf : Continuous f) (hmem : ∀ u : ℝ, f u ∈ softTimeInterval T) :
    Continuous (fun p : ℝ × Phase × Phase => sdyW χ d g Φ (f p.1) p.2.1 p.2.2) := by
  have hg : Continuous (fun p : ℝ × Phase × Phase => (f p.1, p.2)) :=
    (hf.comp continuous_fst).prodMk continuous_snd
  have hJ := sdk_W_jointCont hD
  have hmem' : ∀ p : ℝ × Phase × Phase, (f p.1, p.2) ∈ (softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))) :=
    fun p => Set.mk_mem_prod (hmem p.1) (Set.mem_univ _)
  have := hJ.comp_continuous hg hmem'
  exact this

set_option maxHeartbeats 800000 in
lemma sdg_comp_Wsw {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (f : ℝ → ℝ) (hf : Continuous f) (hmem : ∀ u : ℝ, f u ∈ softTimeInterval T) :
    Continuous (fun p : ℝ × Phase × Phase => sdyW χ d g Φ (f p.1) p.2.2 p.2.1) := by
  have hg : Continuous (fun p : ℝ × Phase × Phase => (f p.1, (p.2.2, p.2.1))) :=
    (hf.comp continuous_fst).prodMk ((continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_snd))
  have hJ := sdk_W_jointCont hD
  have hmem' : ∀ p : ℝ × Phase × Phase, (f p.1, (p.2.2, p.2.1)) ∈ (softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))) :=
    fun p => Set.mk_mem_prod (hmem p.1) (Set.mem_univ _)
  have := hJ.comp_continuous hg hmem'
  exact this

set_option maxHeartbeats 800000 in
lemma sdg_comp_E {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (f : ℝ → ℝ) (hf : Continuous f) (hmem : ∀ u : ℝ, f u ∈ softTimeInterval T) :
    Continuous (fun p : ℝ × Phase × Phase => sdyE 2 d (sdyX Φ (f p.1) p.2.1 p.2.2)) := by
  have hg : Continuous (fun p : ℝ × Phase × Phase => (f p.1, p.2)) :=
    (hf.comp continuous_fst).prodMk continuous_snd
  have hJ := sdt_sdyE_joint_continuousOn hD.frame 2 hD.d_pos
  have hmem' : ∀ p : ℝ × Phase × Phase, (f p.1, p.2) ∈ (softTimeInterval T ×ˢ (Set.univ ×ˢ Set.univ)) :=
    fun p => Set.mk_mem_prod (hmem p.1) (Set.mk_mem_prod (Set.mem_univ _) (Set.mem_univ _))
  have := hJ.comp_continuous hg hmem'
  exact this

/-- Continuity of a slice of a continuous function of `(u, z, z')` (generic, to keep unification cheap). -/
lemma sdg_slice {F : ℝ × Phase × Phase → ℝ} (hF : Continuous F) (z z' : Phase) :
    Continuous (fun u : ℝ => F (u, z, z')) :=
  hF.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))

/-- Continuity of the time integral of a continuous function of `(u, z, z')` in `z'` (generic). -/
lemma sdg_param_gen {F : ℝ × Phase × Phase → ℝ} (hF : Continuous F) (z : Phase) (s t : ℝ) :
    Continuous (fun z' : Phase => ∫ u in s..t, F (u, z, z')) := by
  have hm : Continuous (fun p : Phase × ℝ => ((p.2, z, p.1) : ℝ × Phase × Phase)) :=
    continuous_snd.prodMk (continuous_const.prodMk continuous_fst)
  exact sdg_param_int (fun z' u => F (u, z, z')) (hF.comp hm) s t

/-- Abstract time-integral bound: `|∫ g| ≤ 2 CW ∫ f + 2 CW (t-s)`. -/
lemma sdg_ib_gen {f g : ℝ → ℝ} {s t CW : ℝ} (hst : s ≤ t)
    (hf : Continuous f) (hgb : ∀ u ∈ uIcc s t, |g u| ≤ 2 * CW * (f u + 1)) :
    |∫ u in s..t, g u| ≤ 2 * CW * (∫ u in s..t, f u) + 2 * CW * (t - s) := by
  have hgi : IntervalIntegrable (fun u => 2 * CW * (f u + 1)) volume s t :=
    (continuous_const.mul (hf.add continuous_const)).intervalIntegrable _ _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hst
    (g := fun u => 2 * CW * (f u + 1))
    (Filter.Eventually.of_forall fun u hu => by
      rw [Real.norm_eq_abs]
      exact hgb u (by rw [uIcc_of_le hst]; exact Set.Ioc_subset_Icc_self hu))
    hgi
  have e : ∫ u in s..t, 2 * CW * (f u + 1)
      = 2 * CW * (∫ u in s..t, f u) + 2 * CW * (t - s) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [Real.norm_eq_abs] at h1
  linarith [h1, e]

/-- Algebra for the squared bound. -/
lemma sdg_pt_alg {x J CW h : ℝ} (hCW : 0 ≤ CW) (hJ : 0 ≤ J)
    (hb : |x| ≤ 2 * CW * J + 2 * CW * h) : x ^ 2 ≤ 8 * CW ^ 2 * (J ^ 2 + h ^ 2) := by
  have hab : |x| ^ 2 ≤ (2 * CW * J + 2 * CW * h) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hab
  nlinarith [sq_nonneg (J - h), mul_nonneg hCW hCW, mul_nonneg (mul_nonneg hCW hCW) (sq_nonneg (J - h))]

set_option maxHeartbeats 800000 in
lemma sdg_beta_abs {μ : Measure Phase} [IsProbabilityMeasure μ] {a y : Phase → ℝ} {K h : ℝ}
    (hK : 0 ≤ K) (ha : Integrable (fun z' => a z' ^ 2) μ) (hy : Integrable (fun z' => y z' ^ 2) μ)
    (hpt : ∀ z', a z' ^ 2 ≤ K * (y z' ^ 2 + h ^ 2)) :
    ∫ z', a z' ^ 2 ∂μ ≤ K * (∫ z', y z' ^ 2 ∂μ + h ^ 2) := by
  have hR : Integrable (fun z' => K * (y z' ^ 2 + h ^ 2)) μ :=
    (hy.add (integrable_const (h ^ 2))).const_mul K
  have h1 := integral_mono ha hR hpt
  have h2 : ∫ z', K * (y z' ^ 2 + h ^ 2) ∂μ = K * (∫ z', y z' ^ 2 ∂μ + h ^ 2) := by
    rw [integral_const_mul, integral_add hy (integrable_const _), integral_const]
    simp
  linarith

set_option maxHeartbeats 800000 in
lemma sdg_beta_fix {C d T CW : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (hCW0 : 0 ≤ CW)
    (hsymm : ∀ u ∈ softTimeInterval T, ∀ a b : Phase,
      |sdyB χ d g Φ u a b| ≤ 2 * CW * (sdyE 2 d (sdyX Φ u a b) + 1))
    (hsymm2 : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |sdyB χ d g Φ u a b| ≤ 2 * CW * (1 / d ^ 2))
    {s t : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T) (hst : s ≤ t) (z : Phase) :
    ∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0)
      ≤ 8 * CW ^ 2 * (∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
        + (t - s) ^ 2) := by
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hT : 0 < T := hD.T_pos
  have hd : 0 < d := hD.d_pos
  have hWc := sdg_comp_W hD (sdgClamp T) (sdgClamp_cont T) (sdgClamp_mem hT)
  have hBc : Continuous (fun p : ℝ × Phase × Phase => sdyB χ d g Φ (sdgClamp T p.1) p.2.1 p.2.2) := by
    unfold sdyB
    exact Continuous.add hWc (sdg_comp_Wsw hD (sdgClamp T) (sdgClamp_cont T) (sdgClamp_mem hT))
  have hEc := sdg_comp_E hD (sdgClamp T) (sdgClamp_cont T) (sdgClamp_mem hT)
  have hκ : ∀ u ∈ uIcc s t, sdgClamp T u = u := fun u hu => by
    apply sdgClamp_eq
    rw [uIcc_of_le hst] at hu
    exact ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hJ : ∀ z' : Phase, (∫ u in s..t, sdyE 2 d (sdyX Φ u z z'))
      = ∫ u in s..t, sdyE 2 d (sdyX Φ (sdgClamp T u) z z') := by
    intro z'
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [hκ u hu]
  have hI : ∀ z' : Phase, (∫ u in s..t, sdyB χ d g Φ u z z')
      = ∫ u in s..t, sdyB χ d g Φ (sdgClamp T u) z z' := by
    intro z'
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [hκ u hu]
  have hEnn : ∀ (u : ℝ) (z' : Phase), 0 ≤ sdyE 2 d (sdyX Φ (sdgClamp T u) z z') := fun u z' =>
    sdk_E_nonneg hd (sdyX Φ (sdgClamp T u) z z')
  have hc1 : ∀ z' : Phase, Continuous (fun u => sdyE 2 d (sdyX Φ (sdgClamp T u) z z')) :=
    fun z' => sdg_slice hEc z z'
  have hIb : ∀ z' : Phase, |∫ u in s..t, sdyB χ d g Φ (sdgClamp T u) z z'|
      ≤ 2 * CW * (∫ u in s..t, sdyE 2 d (sdyX Φ (sdgClamp T u) z z')) + 2 * CW * (t - s) := fun z' =>
    sdg_ib_gen hst (hc1 z') (fun u _ => hsymm _ (sdgClamp_mem hT u) z z')
  have hy0 : ∀ z' : Phase, 0 ≤ ∫ u in s..t, sdyE 2 d (sdyX Φ (sdgClamp T u) z z') := fun z' =>
    intervalIntegral.integral_nonneg hst (fun u _ => hEnn u z')
  have hpt : ∀ z' : Phase, (∫ u in s..t, sdyB χ d g Φ (sdgClamp T u) z z') ^ 2
      ≤ 8 * CW ^ 2 * ((∫ u in s..t, sdyE 2 d (sdyX Φ (sdgClamp T u) z z')) ^ 2 + (t - s) ^ 2) :=
    fun z' => sdg_pt_alg hCW0 (hy0 z') (hIb z')
  have hBcz : Continuous (fun z' => ∫ u in s..t, sdyB χ d g Φ (sdgClamp T u) z z') :=
    sdg_param_gen hBc z s t
  have hEcz : Continuous (fun z' => ∫ u in s..t, sdyE 2 d (sdyX Φ (sdgClamp T u) z z')) :=
    sdg_param_gen hEc z s t
  have hLI : Integrable (fun z' => (∫ u in s..t, sdyB χ d g Φ (sdgClamp T u) z z') ^ 2)
      (vlasovMeasure g 0) :=
    sdg_integrable_of_bdd (hBcz.pow 2) (B := ((2 * CW * (1 / d ^ 2)) * (t - s)) ^ 2) (fun z' => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (sdg_ibd (f := fun u => sdyB χ d g Φ (sdgClamp T u) z z') hst
          (fun u _ => hsymm2 _ (sdgClamp_mem hT u) z z')) 2)
  have hJI : Integrable (fun z' => (∫ u in s..t, sdyE 2 d (sdyX Φ (sdgClamp T u) z z')) ^ 2)
      (vlasovMeasure g 0) :=
    sdg_integrable_of_bdd (hEcz.pow 2) (B := ((1 / d ^ 2) * (t - s)) ^ 2) (fun z' => by
      have hb := sdg_ibd (f := fun u => sdyE 2 d (sdyX Φ (sdgClamp T u) z z')) hst
        (fun u _ => by rw [abs_of_nonneg (hEnn u z')]; exact sdk_E_le hd _)
      rw [abs_pow, abs_of_nonneg (hy0 z')]
      exact pow_le_pow_left₀ (hy0 z') (le_trans (le_abs_self _) hb) 2)
  have e1 : (∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0))
      = ∫ z', (∫ u in s..t, sdyB χ d g Φ (sdgClamp T u) z z') ^ 2 ∂(vlasovMeasure g 0) := by
    congr 1; funext z'; rw [hI z']
  have e2 : (∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0))
      = ∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ (sdgClamp T u) z z')) ^ 2 ∂(vlasovMeasure g 0) := by
    congr 1; funext z'; rw [hJ z']
  rw [e1, e2]
  exact sdg_beta_abs (K := 8 * CW ^ 2) (h := t - s) (by positivity) hLI hJI
    (fun z' => by
      have := hpt z'
      linarith [this])

set_option maxHeartbeats 800000 in
/-- Item (1) input: the time integral of the symmetrised kernel. -/
theorem sdg_beta (C : ℝ) : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∀ z : Phase,
      ∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0)
        ≤ C₃ * (∫ z', (∫ u in s..t, sdyE 2 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0)
          + (t - s) ^ 2) := by
  obtain ⟨CW, hCW0, hCW⟩ := sdk_W_bound C
  refine ⟨8 * CW ^ 2, by positivity, fun d T χ g Φ hD s hs t ht hst z => ?_⟩
  have hWb := fun u (hu : u ∈ softTimeInterval T) z' z'' => hCW d T χ g Φ hD u hu z' z''
  have hsymm : ∀ u ∈ softTimeInterval T, ∀ a b : Phase,
      |sdyB χ d g Φ u a b| ≤ 2 * CW * (sdyE 2 d (sdyX Φ u a b) + 1) := fun u hu a b => by
    unfold sdyB
    have h1 := (hWb u hu a b).1
    have h2 := (hWb u hu b a).1
    rw [sdt_sdyE_swap 2 d Φ u b a] at h2
    have h3 : |sdyW χ d g Φ u a b| + |sdyW χ d g Φ u b a|
        ≤ 2 * CW * (sdyE 2 d (sdyX Φ u a b) + 1) := by
      have := sdt_sdyE_swap 2 d Φ u a b
      rw [this] at h1 ⊢
      nlinarith [h1, h2]
    exact (abs_add_le _ _).trans h3
  have hsymm2 : ∀ u ∈ softTimeInterval T, ∀ a b : Phase,
      |sdyB χ d g Φ u a b| ≤ 2 * CW * (1 / d ^ 2) := fun u hu a b => by
    unfold sdyB
    have h1 := (hWb u hu a b).2
    have h2 := (hWb u hu b a).2
    have h3 := abs_add_le (sdyW χ d g Φ u a b) (sdyW χ d g Φ u b a)
    have h4 : 2 * CW * (1 / d ^ 2) = CW / d ^ 2 + CW / d ^ 2 := by ring
    linarith [h1, h2, h3, h4]
  exact sdg_beta_fix hD hCW0 hsymm hsymm2 hs ht hst z

end RieszChaos.ProofsB
