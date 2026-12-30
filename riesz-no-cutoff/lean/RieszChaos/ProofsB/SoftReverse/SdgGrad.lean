module

public import RieszChaos.ProofsB.SoftReverse.SdgGradD
public import RieszChaos.ProofsB.SoftReverse.SdgRow
public import RieszChaos.ProofsB.SoftReverse.Sdu2
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.Sdk2Rd
public import RieszChaos.ProofsB.SoftReverse.SdkDiff3

/-! # Item (4): the gradient bound for the two-point kernel (prefix `sdg_`)

`‖D₁P_{s,t}‖_{L²(μ⊗μ)} ≤ C' (1+ℓ)² min(√(t-s)/d, (t-s)/d^{3/2})`, and the same for the second mark. -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

attribute [local irreducible] sdx_D1 sdx_D2 sdgV1 sdgV2 sdgV3

set_option maxHeartbeats 800000 in
/-- **Item (4)**: the gradient bound for `O.P` in the first mark. -/
theorem sdg_grad (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t →
      Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P s t a z') z‖ ^ 2
          ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
        ≤ C' * (1 + Real.log (1 / d)) ^ 2
          * min (Real.sqrt (t - s) / d) ((t - s) / d ^ ((3 : ℝ) / 2)) := by
  obtain ⟨Cr, hCr0, hrow⟩ := sdg_row C C₁
  obtain ⟨c3, hc30, htime⟩ := sdt_time3 C
  obtain ⟨Cd, hCd0, hdiff⟩ := sdk_W_diff C
  obtain ⟨Λc, hΛc0, hderiv⟩ := sdk_rowcol_deriv C
  obtain ⟨L, hL0, hLb⟩ := sdg_Lbound C
  obtain ⟨CW, hCW0, hCW⟩ := sdk_W_bound C
  set c : ℝ := 24 * Cd ^ 2 * (c3 + 1) + 3 * Λc ^ 2 * Cr with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  refine ⟨Real.sqrt (c * Real.exp (3 * L ^ 2)), Real.sqrt_nonneg _,
    fun d T χ g Φ hD O s hs t ht hst => ?_⟩
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have hT : 0 < T := hD.T_pos
  have hd : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have hT1 : T ≤ 1 := sdt_T_le_one hD
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).2 hd1)
  set ℓ : ℝ := Real.log (1 / d) with hℓdef
  set Wf : ℝ → Phase → Phase → ℝ := fun u => sdyW χ d g Φ (sdgClamp T u) with hWfdef
  set Pf : ℝ → Phase → Phase → ℝ := fun u => O.P (sdgClamp T u) t with hPfdef
  have hmem : ∀ u, sdgClamp T u ∈ softTimeInterval T := sdgClamp_mem hT
  -- the data of `W`
  have hW : SdgKer Wf (CW / d ^ 2) (Cd * (d ^ (-(3 : ℝ)) + 1)) := by
    have hj : ∀ u a b, ‖fderiv ℝ (fun q : Phase × Phase => Wf u q.1 q.2) (a, b)‖
        ≤ Cd * (d ^ (-(3 : ℝ)) + 1) := by
      intro u a b
      refine ((hdiff d T χ g Φ hD _ (hmem u)).2 a b).trans ?_
      have hE : sdyE 3 d (sdyX Φ (sdgClamp T u) a b) ≤ d ^ (-(3 : ℝ)) :=
        (le_abs_self _).trans (sdt_E_abs (by norm_num) hd _)
      exact mul_le_mul_of_nonneg_left (by linarith) hCd0
    have hc1 : ∀ u, ContDiff ℝ 1 (fun q : Phase × Phase => Wf u q.1 q.2) := fun u =>
      (hdiff d T χ g Φ hD _ (hmem u)).1
    exact
      { cont := sdg_comp_W hD (sdgClamp T) (sdgClamp_cont T) hmem
        c1 := hc1
        bd := fun u a b => (hCW d T χ g Φ hD _ (hmem u) a b).2
        bd1 := fun u a b => ((sdg_D_le _ (hc1 u) a b).1).trans (hj u a b)
        bd2 := fun u a b => ((sdg_D_le _ (hc1 u) a b).2).trans (hj u a b) }
  -- the data of `P`
  obtain ⟨LP, hLP⟩ := sdg_P_dbd hD O
  set DP : ℝ := max LP 0 with hDPdef
  have hDP0 : 0 ≤ DP := le_max_right _ _
  have hPc1 : ∀ u, ContDiff ℝ 1 (fun q : Phase × Phase => Pf u q.1 q.2) := fun u =>
    O.P_C1 _ (hmem u) t ht
  have hPj : ∀ u a b, ‖fderiv ℝ (fun q : Phase × Phase => Pf u q.1 q.2) (a, b)‖ ≤ DP := fun u a b =>
    (hLP _ (hmem u) t ht a b).trans (le_max_left _ _)
  have hP : SdgKer Pf (C₁ / d) DP :=
    { cont := sdg_P_clamp_cont O (sdgClamp T) (sdgClamp_cont T) hmem t ht
      c1 := hPc1
      bd := fun u a b => O.P_sup _ (hmem u) t ht a b
      bd1 := fun u a b => ((sdg_D_le _ (hPc1 u) a b).1).trans (hPj u a b)
      bd2 := fun u a b => ((sdg_D_le _ (hPc1 u) a b).2).trans (hPj u a b) }
  set F : ℝ → ℝ := fun r => ∫ z, ∫ z', ‖sdx_D1 (O.P r t) z z'‖ ^ 2
    ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) with hFdef
  -- the recursion
  have hrec : ∀ (N0 B1 : ℝ), ∀ r ∈ softTimeInterval T, r ≤ t →
      (∀ u ∈ Ioc r t, ∫ z, ∫ z', (Pf u z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) ≤ N0) →
      (∫ z, ∫ z', ‖∫ u in Ioc r t, sdgV1 Wf (u, z, z')‖ ^ 2
        ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) ≤ B1) →
      ∀ A : ℝ → ℝ, Continuous A → (∀ u ∈ Ioc r t, F u ≤ A (t - u)) →
        F r ≤ (3 * B1 + 3 * (t - r) ^ 2 * (Λc * (1 + ℓ)) ^ 2 * N0)
          + 3 * L ^ 2 * (t - r) * ∫ σ in (0 : ℝ)..(t - r), A σ := by
    intro N0 B1 r hr hrt hN hB1 A hA hIH
    have hIcc : ∀ u ∈ Icc r t, u ∈ softTimeInterval T := fun u hu =>
      ⟨hr.1.trans hu.1, hu.2.trans ht.2⟩
    have hcl : ∀ u ∈ Icc r t, sdgClamp T u = u := fun u hu => sdgClamp_eq (hIcc u hu)
    have hvol : ∀ z z', O.P r t z z' = ∫ u in r..t, ((Wf u z z' + Wf u z' z)
        - ∫ w, (Wf u w z * Pf u w z' + Pf u z w * Wf u w z') ∂(vlasovMeasure g 0)) := by
      intro z z'
      rw [O.P_volterra r hr t ht z z']
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hrt] at hu
      simp only [hWfdef, hPfdef, hcl u hu]
    have hΛ0 : 0 ≤ Λc * (1 + ℓ) := mul_nonneg hΛc0 (by linarith)
    have hsl : ∀ u a b, fderiv ℝ (fun y => Wf u a y) b = sdx_D2 (Wf u) a b := fun u a b =>
      (sdx_D2_has (hW.c1 u) a b).fderiv
    have key := sdg_grad_step (μ := vlasovMeasure g 0) hW hP hrt (P0 := O.P r t) hvol
      (L := L) (Λ := Λc * (1 + ℓ)) (N0 := N0) (B1 := B1) hL0 hΛ0
      (fun u _ z' => (hLb d T χ g Φ hD _ (hmem u)).1 z')
      (fun u _ w => (hLb d T χ g Φ hD _ (hmem u)).2 w)
      (fun u _ z => by
        have h := (hderiv d T χ g Φ hD _ (hmem u)).2.2.2.2.2 z
        have e : ∀ w, ‖fderiv ℝ (fun y => sdyW χ d g Φ (sdgClamp T u) w y) z‖ = ‖sdx_D2 (Wf u) w z‖ :=
          fun w => congrArg _ (hsl u w z)
        simp only [e] at h
        exact h)
      (fun u _ w => by
        have h := (hderiv d T χ g Φ hD _ (hmem u)).2.2.2.2.1 w
        have e : ∀ z, ‖fderiv ℝ (fun y => sdyW χ d g Φ (sdgClamp T u) w y) z‖ = ‖sdx_D2 (Wf u) w z‖ :=
          fun z => congrArg _ (hsl u w z)
        simp only [e] at h
        exact h)
      hN hB1 A hA
      (fun u hu => by
        have e : Pf u = O.P u t := by
          simp only [hPfdef, hcl u (Ioc_subset_Icc_self hu)]
        rw [e]
        exact hIH u hu)
    have eF : (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P r t a z') z‖ ^ 2
        ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)) = F r := by
      have e : ∀ z z', fderiv ℝ (fun a => O.P r t a z') z = sdx_D1 (O.P r t) z z' := fun z z' =>
        (sdx_D1_has (O.P_C1 r hr t ht) z z').fderiv
      simp only [hFdef, e]
    rw [eF] at key
    exact key
  -- the initial majorant
  have hF0 : ∀ r ∈ softTimeInterval T, F r ≤ DP ^ 2 := by
    intro r hr
    have hb : ∀ z z', ‖sdx_D1 (O.P r t) z z'‖ ^ 2 ≤ DP ^ 2 := fun z z' =>
      pow_le_pow_left₀ (norm_nonneg _) (((sdg_D_le _ (O.P_C1 r hr t ht) z z').1).trans
        ((hLP r hr t ht z z').trans (le_max_left _ _))) 2
    have h1 : ∀ z, ∫ z', ‖sdx_D1 (O.P r t) z z'‖ ^ 2 ∂(vlasovMeasure g 0) ≤ DP ^ 2 := fun z => by
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (integrable_const (DP ^ 2)) (ae_of_all _ (hb z))).trans ?_
      simp
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun _ => sq_nonneg _)
      (integrable_const (DP ^ 2)) (ae_of_all _ h1)).trans ?_
    simp
  -- one bound per regime
  have hmain : ∀ (κ : ℝ) (q : ℕ), 0 ≤ κ →
      (∀ r ∈ softTimeInterval T, r ≤ t → ∃ N0 B1 : ℝ,
        (∀ u ∈ Ioc r t, ∫ z, ∫ z', (Pf u z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) ≤ N0) ∧
        (∫ z, ∫ z', ‖∫ u in Ioc r t, sdgV1 Wf (u, z, z')‖ ^ 2
          ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) ≤ B1) ∧
        3 * B1 + 3 * (t - r) ^ 2 * (Λc * (1 + ℓ)) ^ 2 * N0 ≤ c * κ * (t - r) ^ q) →
      F s ≤ c * κ * (t - s) ^ q * Real.exp (3 * L ^ 2) := by
    intro κ q hκ hforce
    have hK : (0 : ℝ) ≤ 3 * L ^ 2 := by positivity
    have hC₀ : (0 : ℝ) ≤ c * κ := mul_nonneg hc0 hκ
    have hM : (0 : ℝ) ≤ DP ^ 2 := sq_nonneg _
    have hind : ∀ n : ℕ, ∀ r ∈ softTimeInterval T, r ≤ t →
        F r ≤ c * κ * (t - r) ^ q * sdgTh (3 * L ^ 2) n (t - r)
          + DP ^ 2 * sdgEp (3 * L ^ 2) n (t - r) := by
      intro n
      induction n with
      | zero =>
        intro r hr _
        have e1 : sdgTh (3 * L ^ 2) 0 (t - r) = 0 := by simp [sdgTh]
        have e2 : sdgEp (3 * L ^ 2) 0 (t - r) = 1 := by simp [sdgEp]
        rw [e1, e2, mul_zero, zero_add, mul_one]
        exact hF0 r hr
      | succ n ih =>
        intro r hr hrt
        set A : ℝ → ℝ := fun σ => c * κ * σ ^ q * sdgTh (3 * L ^ 2) n σ
          + DP ^ 2 * sdgEp (3 * L ^ 2) n σ with hAdef
        have hA : Continuous A :=
          Continuous.add (Continuous.mul (Continuous.mul continuous_const (continuous_pow q))
            (sdg_th_cont _ n)) (Continuous.mul continuous_const (sdg_ep_cont _ n))
        obtain ⟨N0, B1, hN, hB1, hle⟩ := hforce r hr hrt
        have h := hrec N0 B1 r hr hrt hN hB1 A hA (fun u hu =>
          ih u ⟨hr.1.trans hu.1.le, hu.2.trans ht.2⟩ hu.2)
        have hp := sdg_pic_step (3 * L ^ 2) (c * κ) (DP ^ 2) q n hK hC₀ hM (sub_nonneg.2 hrt)
        refine le_trans (h.trans (add_le_add hle le_rfl)) ?_
        exact hp
    have hh0 : 0 ≤ t - s := sub_nonneg.2 hst
    have hh1 : t - s ≤ 1 := by linarith [hs.1, ht.2]
    exact sdg_pic_limit (3 * L ^ 2) (c * κ) (DP ^ 2) q hK hC₀ hM hh0 hh1
      (fun n => hind n s hs hst)
  -- the rows of `P`
  have hNrow : ∀ (u : ℝ), u ∈ softTimeInterval T → u ≤ t → ∀ X : ℝ,
      (∀ z, ∫ z', (O.P u t z z') ^ 2 ∂(vlasovMeasure g 0) ≤ X) →
      sdgClamp T u = u →
      ∫ z, ∫ z', (Pf u z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) ≤ X := by
    intro u _ _ X hX hcl
    have e : Pf u = O.P u t := by simp only [hPfdef, hcl]
    rw [e]
    have hX0 : 0 ≤ X := (integral_nonneg fun _ => sq_nonneg _).trans (hX 0)
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun _ => sq_nonneg _)
      (integrable_const X) (ae_of_all _ hX)).trans ?_
    simp
  have hsource := fun (r : ℝ) (hr : r ∈ softTimeInterval T) (hrt : r ≤ t) (I : ℝ)
      (hI : ∀ z : Phase, ∫ z', (∫ u in r..t, sdyE 3 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0) ≤ I) =>
    sdg_grad_source hD hCd0 (fun u hu => hdiff d T χ g Φ hD u hu) hr ht hrt hI
  have R1 : F s ≤ c * ((1 + ℓ) ^ 3 / d ^ 2) * (t - s) ^ 1 * Real.exp (3 * L ^ 2) := by
    refine hmain _ 1 (div_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg d)) (fun r hr hrt => ?_)
    have hh0 : 0 ≤ t - r := sub_nonneg.2 hrt
    have hh1 : t - r ≤ 1 := by linarith [hr.1, ht.2]
    refine ⟨Cr * (t - r) * (1 + ℓ), 8 * Cd ^ 2 * (c3 * (t - r) / d ^ 2 + (t - r) ^ 2),
      fun u hu => ?_, ?_, ?_⟩
    · have hu' : u ∈ softTimeInterval T := ⟨hr.1.trans hu.1.le, hu.2.trans ht.2⟩
      refine hNrow u hu' hu.2 _ (fun z => ?_) (sdgClamp_eq hu')
      refine ((hrow d T χ g Φ hD O u hu' t ht hu.2 z).1).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hCr0) (by rw [← hℓdef]; linarith)
    · exact hsource r hr hrt _ (fun z => (htime d T χ g Φ hD r t hr.1 hrt ht.2 z).1)
    · exact sdg_force1 (Cd := Cd) (Λc := Λc) hc30 hCr0 hd hd1 hh0 hh1 hℓ
  have R2 : F s ≤ c * ((1 + ℓ) ^ 3 / d ^ 3) * (t - s) ^ 2 * Real.exp (3 * L ^ 2) := by
    refine hmain _ 2 (div_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg hd.le 3))
      (fun r hr hrt => ?_)
    have hh0 : 0 ≤ t - r := sub_nonneg.2 hrt
    have hh1 : t - r ≤ 1 := by linarith [hr.1, ht.2]
    refine ⟨Cr * (t - r) ^ 2 / d, 8 * Cd ^ 2 * (c3 * (t - r) ^ 2 / d ^ 3 + (t - r) ^ 2),
      fun u hu => ?_, ?_, ?_⟩
    · have hu' : u ∈ softTimeInterval T := ⟨hr.1.trans hu.1.le, hu.2.trans ht.2⟩
      refine hNrow u hu' hu.2 _ (fun z => ?_) (sdgClamp_eq hu')
      refine ((hrow d T χ g Φ hD O u hu' t ht hu.2 z).2).trans ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCr0) hd.le
      exact pow_le_pow_left₀ (sub_nonneg.2 hu.2) (by linarith [hu.1]) 2
    · exact hsource r hr hrt _ (fun z => (htime d T χ g Φ hD r t hr.1 hrt ht.2 z).2)
    · exact sdg_force2 (Cd := Cd) (Λc := Λc) hc30 hCr0 hd hd1 hh0 hh1 hℓ
  have eF : (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P s t a z') z‖ ^ 2
      ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)) = F s := by
    have e : ∀ z z', fderiv ℝ (fun a => O.P s t a z') z = sdx_D1 (O.P s t) z z' := fun z z' =>
      (sdx_D1_has (O.P_C1 s hs t ht) z z').fderiv
    simp only [hFdef, e]
  rw [eF]
  exact sdg_grad_final hc0 (Real.exp_pos _).le hd (sub_nonneg.2 hst) hℓ R1 R2

set_option maxHeartbeats 800000 in
/-- **Item (4), second mark**: by the symmetry of `O.P`. -/
theorem sdg_grad' (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t →
      Real.sqrt (∫ z, ∫ z', ‖fderiv ℝ (fun a => O.P s t z a) z'‖ ^ 2
          ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
        ≤ C' * (1 + Real.log (1 / d)) ^ 2
          * min (Real.sqrt (t - s) / d) ((t - s) / d ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C', hC', h⟩ := sdg_grad C C₁
  refine ⟨C', hC', fun d T χ g Φ hD O s hs t ht hst => ?_⟩
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  refine le_of_eq_of_le ?_ (h d T χ g Φ hD O s hs t ht hst)
  congr 1
  have hsym : ∀ z z' : Phase, fderiv ℝ (fun a => O.P s t z a) z'
      = fderiv ℝ (fun a => O.P s t a z) z' := fun z z' => by
    have e : (fun a => O.P s t z a) = fun a => O.P s t a z :=
      funext fun a => O.P_symm s hs t ht z a
    rw [e]
  have e2 : ∀ z z', fderiv ℝ (fun a => O.P s t a z') z = sdx_D1 (O.P s t) z z' := fun z z' =>
    (sdx_D1_has (O.P_C1 s hs t ht) z z').fderiv
  simp only [hsym]
  simp only [e2]
  obtain ⟨LP, hLP⟩ := sdg_P_dbd hD O
  have hm : Measurable (fun p : Phase × Phase => ‖sdx_D1 (O.P s t) p.1 p.2‖ ^ 2) :=
    (sdx_D1_cont (O.P_C1 s hs t ht)).norm.measurable.pow_const 2
  have hb : ∀ p : Phase × Phase, |‖sdx_D1 (O.P s t) p.1 p.2‖ ^ 2| ≤ LP ^ 2 := fun p => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((sdg_D_le _ (O.P_C1 s hs t ht) p.1 p.2).1).trans (hLP s hs t ht p.1 p.2)) 2
  exact (integral_integral_swap (f := fun z z' => ‖sdx_D1 (O.P s t) z z'‖ ^ 2)
    (sdx_bdd_int2 hm hb)).symm

end RieszChaos.ProofsB
