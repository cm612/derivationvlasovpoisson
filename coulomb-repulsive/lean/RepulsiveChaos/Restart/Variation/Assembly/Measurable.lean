module

public import RepulsiveChaos.Restart.Shell.Taylor.ShellAssembly
public import RepulsiveChaos.Restart.Variation.VisitMeas
public import RepulsiveChaos.Restart.Variation.AnnulusMeas
public import RepulsiveChaos.Restart.Variation.Assembly.Defs
public import RepulsiveChaos.Restart.Rest.Step.ShellCost
public import RepulsiveChaos.Restart.Shell.Arith
public import RepulsiveChaos.Likelihood.Stop
public import RepulsiveChaos.Likelihood.Outer.GradBounds

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open scoped ENNReal

/-- (VB3) Joint measurability of the visit weight in the two marks (needed by VT1 (`omit_rows` wants `Measurable (uncurry U)`) and by VT6).
`shellVisit = const + r⁻¹ ∫_{Icc} (clamped integrand)(u, z, z')`; proof in `RepulsiveChaos.Restart.Variation.VisitMeas`. -/
theorem shell_visit_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (fun p : Phase × Phase => shellVisit δ N late sh.r ball φ t p.1 p.2) := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  refine ⟨N₀, fun N f φ t late sh hN hS => ?_⟩
  have hf := hS.data
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)
  have hτN : avgTau δ N ≤ pad / 2 := hN₀ N hN
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := by
    unfold lagEnd; split_ifs
    · exact hτN
    · exact hRτ.trans hτN
  exact shellVisit_uncurry_measurable hS.flow.1 δ N late sh.r ball hf.T_pos hp
    hS.time.1 hS.time.2 hS0 hLp

/-- (VB4) Joint measurability of the annulus term in `(z, z', w)`: the `w`-dependence is through the
indicator `|‖rel‖ - r| ≤ ball r w`; `crossesCore = false` gives the constant `0`.
Proof in `RepulsiveChaos.Restart.Variation.AnnulusMeas`. -/
theorem shell_annulus_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (fun q : Phase × Phase × ℝ => shellAnnulus δ N late sh ball φ t q.1 q.2.1 q.2.2) := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  refine ⟨N₀, fun N f φ t late sh hN hS => ?_⟩
  have hf := hS.data
  have hT0 : 0 < T := hf.T_pos
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)
  have hτN : avgTau δ N ≤ pad / 2 := hN₀ N hN
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := by
    unfold lagEnd; split_ifs
    · exact hτN
    · exact hRτ.trans hτN
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have ha : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hb : T + pad / 2 ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hab : (0:ℝ) ≤ T + pad / 2 := by linarith
  by_cases hc : sh.crossesCore
  · have hI := annulus_lag_integral_measurable hS.flow.1 ha hb hab ht ball sh.r
      (shellEll δ N late sh.r) (lagStart δ N late) (lagEnd δ N late)
    have hfun : (fun q : Phase × Phase × ℝ => shellAnnulus δ N late sh ball φ t q.1 q.2.1 q.2.2) =
        fun q : Phase × Phase × ℝ => sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          (if |‖(φ (max 0 (min (T + pad / 2) (t + u))) t q.1).1
                - (φ (max 0 (min (T + pad / 2) (t + u))) t q.2.1).1‖ - sh.r| ≤ ball * sh.r * q.2.2 ∧
              ‖(φ (max 0 (min (T + pad / 2) (t + u))) t q.1).1
                - (φ (max 0 (min (T + pad / 2) (t + u))) t q.2.1).1‖ ≤ ball * sh.r then
            shellEll δ N late sh.r + min 1 (sh.r + ‖(φ (max 0 (min (T + pad / 2) (t + u))) t q.1).2
                - (φ (max 0 (min (T + pad / 2) (t + u))) t q.2.1).2‖)
          else 0) := by
      funext q
      unfold shellAnnulus
      rw [if_pos hc]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
      have h1 : t + u ≤ T + pad / 2 := by linarith [hu.2, hS.time.2, hLp]
      have h0 : 0 ≤ t + u := by linarith [hu.1, hS0, hS.time.1]
      have hcl : max 0 (min (T + pad / 2) (t + u)) = t + u := by
        rw [min_eq_right h1, max_eq_right h0]
      rw [hcl]
      simp only [relRefPos, relRefVel]
      congr 1
    rw [hfun]
    exact measurable_const.mul hI
  · have hfun : (fun q : Phase × Phase × ℝ => shellAnnulus δ N late sh ball φ t q.1 q.2.1 q.2.2) =
        fun _ => (0:ℝ) := by
      funext q
      unfold shellAnnulus
      rw [if_neg hc]
    rw [hfun]
    exact measurable_const

/-- (VB5) Joint measurability of the clamped cost `costClamp` in `(z, z', s)`: composition of VB3 and VB4
with the measurable maps `s ↦ max s 0`, `w ↦ min w 1`. -/
theorem costClamp_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (fun q : Phase × Phase × ℝ => costClamp δ N late sh ball φ t q.1 q.2.1 q.2.2) := by
  obtain ⟨N₁, h1⟩ := shell_visit_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball
  obtain ⟨N₂, h2⟩ := shell_annulus_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball
  refine ⟨max N₁ N₂, fun N f φ t late sh hN hS => ?_⟩
  have hVm := h1 N f φ t late sh ((le_max_left _ _).trans hN) hS
  have hAm := h2 N f φ t late sh ((le_max_right _ _).trans hN) hS
  have hw : Measurable (fun q : Phase × Phase × ℝ => max q.2.2 0) :=
    measurable_snd.snd.max measurable_const
  have hm1 : Measurable (fun q : Phase × Phase × ℝ => min (max q.2.2 0) 1) :=
    hw.min measurable_const
  have hpair : Measurable (fun q : Phase × Phase × ℝ => ((q.1, q.2.1) : Phase × Phase)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hV : Measurable (fun q : Phase × Phase × ℝ => shellVisit δ N late sh.r ball φ t q.1 q.2.1) :=
    by
      have h := hVm.comp hpair
      exact h
  have htrip : Measurable (fun q : Phase × Phase × ℝ =>
      ((q.1, q.2.1, min (max q.2.2 0) 1) : Phase × Phase × ℝ)) :=
    by
      have h := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hm1)
      exact h
  have hA : Measurable (fun q : Phase × Phase × ℝ =>
      shellAnnulus δ N late sh ball φ t q.1 q.2.1 (min (max q.2.2 0) 1)) :=
    by
      have h := hAm.comp htrip
      exact h
  have hc2 : Measurable (fun q : Phase × Phase × ℝ =>
      min (max q.2.2 0) 1 * shellVisit δ N late sh.r ball φ t q.1 q.2.1) := hm1.mul hV
  have hc3 : Measurable (fun q : Phase × Phase × ℝ =>
      min (max q.2.2 0) 1 * shellVisit δ N late sh.r ball φ t q.1 q.2.1 +
        shellAnnulus δ N late sh ball φ t q.1 q.2.1 (min (max q.2.2 0) 1)) := hc2.add hA
  have hc4 : Measurable (fun q : Phase × Phase × ℝ =>
      shellU δ N sh.r * max q.2.2 0 *
        (min (max q.2.2 0) 1 * shellVisit δ N late sh.r ball φ t q.1 q.2.1 +
          shellAnnulus δ N late sh ball φ t q.1 q.2.1 (min (max q.2.2 0) 1))) :=
    (measurable_const.mul hw).mul hc3
  have hfun : (fun q : Phase × Phase × ℝ => costClamp δ N late sh ball φ t q.1 q.2.1 q.2.2) =
      fun q : Phase × Phase × ℝ => shellU δ N sh.r * max q.2.2 0 *
        (min (max q.2.2 0) 1 * shellVisit δ N late sh.r ball φ t q.1 q.2.1 +
          shellAnnulus δ N late sh ball φ t q.1 q.2.1 (min (max q.2.2 0) 1)) := by
    funext q
    simp only [costClamp, shellTaylorCost]
  rw [hfun]
  exact hc4

/-- (VB6) Facts on `costClamp` for `ball ≥ 4`: nonnegative for all `s`, monotone on `ℝ`, `≤ Bm U s I` for `s ≥ 0`,
integrable slices with `∫ ≤ Bm U s² m/N` (from `shell_cost_bounds` (ST5) and `shell_cost_mono_lower`,
`shell_annulus_mono`). -/
theorem costClamp_facts (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 4 ≤ ball) :
    ∃ Bm : ℝ, 0 < Bm ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      (∀ z z' : Phase, Monotone (costClamp δ N late sh ball φ t z z') ∧ ∀ s, 0 ≤ costClamp δ N late sh ball φ t z z' s) ∧
      (∀ z z' (s : ℝ), 0 ≤ s → costClamp δ N late sh ball φ t z z' s ≤
        Bm*shellU δ N sh.r*s*shellVisit δ N late sh.r ball φ t z z') ∧
      (∀ (z : Phase) (s : ℝ), Integrable (fun z' => costClamp δ N late sh ball φ t z z' s) (markLaw f t)) ∧
      (∀ (z : Phase) (s : ℝ), 0 ≤ s → (∫ z', costClamp δ N late sh ball φ t z z' s ∂markLaw f t) ≤
        Bm*shellU δ N sh.r*s^2*shellMass δ N late sh.r/N) := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨B, hB, N₁, hBd⟩ := shell_cost_bounds δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨Ne, hNe⟩ := shell_ell_range δ σ Csh hδ hδ'
  obtain ⟨Np, hNp⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  refine ⟨B, hB, max N₁ (max Ne Np), ?_⟩
  intro N f φ t late sh hN hS
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNe' : Ne ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNp' : Np ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hcb1, hcb2⟩ := hBd N f φ t late sh hN1 hS
  have hf := hS.data
  have hT0 : 0 < T := hf.T_pos
  have hr0 : 0 < sh.r := hS.valid.1
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)
  obtain ⟨hellLo, hell1, -⟩ := hNe N hNe' late sh hS.valid
  have hell0 : 0 ≤ shellEll δ N late sh.r := (by positivity : (0:ℝ) ≤ (N:ℝ)^(-6:ℝ)).trans hellLo
  have hτ : avgTau δ N ≤ pad / 2 := hNp N hNp'
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := by
    unfold lagEnd; split_ifs
    · exact hτ
    · exact hRτ.trans hτ
  have hLag : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      0 ≤ t + u ∧ t + u ≤ T + pad / 2 := fun u hu =>
    ⟨by linarith [hS.time.1, hu.1, hS0], by linarith [hS.time.2, hu.2, hLp]⟩
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have ha : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hb : T + pad / 2 ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hab : (0:ℝ) ≤ T + pad / 2 := by linarith
  have hAnn : ∀ z z' : Phase, (∀ w, 0 ≤ shellAnnulus δ N late sh ball φ t z z' w) ∧
      Monotone (shellAnnulus δ N late sh ball φ t z z') := fun z z' =>
    RestartRest.shell_annulus_mono hS.flow.1 δ N late sh ball t z z' (by linarith) hr0 hell0 hell1 ha hb hab ht hLag
  have hU : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hr0.le) (sq_nonneg _)
  have hvis : ∀ z z' : Phase, 0 ≤ shellVisit δ N late sh.r ball φ t z z' := by
    intro z z'
    unfold shellVisit
    refine add_nonneg (div_nonneg (shell_mass_nonneg δ N late sh.r) (Nat.cast_nonneg N))
      (mul_nonneg (inv_nonneg.2 hr0.le) (setIntegral_nonneg measurableSet_Icc fun u _ => ?_))
    split_ifs
    · exact add_nonneg hell0 (le_min zero_le_one (by linarith [hr0, norm_nonneg (relRefVel φ t u z z')]))
    · exact le_rfl
  have hcost_mono : ∀ z z' : Phase, MonotoneOn (shellTaylorCost δ N late sh ball φ t z z') (Ici 0) :=
    fun z z' => (RestartRest.shell_cost_mono_lower δ N late sh ball φ t z z' hU (hvis z z') (fun w => (hAnn z z').1 w)
      (hAnn z z').2).1
  refine ⟨fun z z' => ⟨?_, fun s => (hcb1 z z' (max s 0) (le_max_right _ _)).1⟩, ?_, ?_, ?_⟩
  · intro s s' hss
    unfold costClamp
    exact hcost_mono z z' (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max hss le_rfl)
  · intro z z' s hs
    unfold costClamp
    rw [max_eq_left hs]
    exact (hcb1 z z' s hs).2
  · intro z s
    unfold costClamp
    exact (hcb2 z (max s 0) (le_max_right _ _)).1
  · intro z s hs
    unfold costClamp
    rw [max_eq_left hs]
    exact (hcb2 z s hs).2

/-- (VB8) Measurability of the coefficient and of the VT5/VT6 vectors in `(Z, i)`, from the measurability of the
two-mark impulse (VB7): `Fin N` is countable, `coefficient` is a finite sum of clipped impulses. -/
theorem coefficient_measurable {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
    (himp : Measurable (fun p : Phase × Phase => impulseAtEnd δ σ N back f φ a b p.1 p.2)) :
    (∀ J : Finset (Fin N), Measurable (fun p : Config N × Fin N => coefficient δ σ back ell bound f φ a b p.1 J p.2)) ∧
    (∀ κ : Fin N → Bool, Measurable (fun p : Config N × Fin N => classCoef δ σ back ell bound f φ a b κ p.1 p.2)) ∧
    (∀ (K₀ : ℝ) (κ : Fin N → Bool), Measurable (fun p : Config N × Fin N => classWeight δ σ back ell bound f φ a b K₀ κ p.1 p.2)) := by
  have hclip : Measurable (fun A : Phase => clipImpulse ell bound A) := by
    unfold clipImpulse
    refine Measurable.ite ?_ ?_ ?_
    · exact measurableSet_le continuous_norm.measurable measurable_const
    · exact measurable_id.prodMk measurable_const
    · exact measurable_const.prodMk measurable_const
  have hcoef : ∀ J : Finset (Fin N),
      Measurable (fun p : Config N × Fin N => coefficient δ σ back ell bound f φ a b p.1 J p.2) := by
    intro J
    refine measurable_from_prod_countable_left (fun i => ?_)
    simp only [coefficient]
    refine Finset.measurable_sum _ (fun j _ => ?_)
    have hp : Measurable (fun x : Config N => ((x i, x j) : Phase × Phase)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have h := hclip.comp (himp.comp hp)
    exact h
  refine ⟨hcoef, ?_, ?_⟩
  · intro κ
    refine measurable_from_prod_countable_left (fun i => ?_)
    simp only [classCoef]
    by_cases hi : κ i = true
    · simp only [if_pos hi]
      have hc : Measurable (fun x : Config N => coefficient δ σ back ell bound f φ a b x (colourT κ) i) := by
        have hpair : Measurable (fun x : Config N => (x, i)) := measurable_id.prodMk measurable_const
        have h := (hcoef (colourT κ)).comp hpair
        exact h
      have h2 := measurable_fst.comp hc
      exact h2
    · simp only [if_neg hi]
      exact measurable_const
  · intro K₀ κ
    refine measurable_from_prod_countable_left (fun i => ?_)
    simp only [classWeight]
    by_cases hi : κ i = true
    · simp only [if_pos hi]
      have hc : Measurable (fun x : Config N => coefficient δ σ back ell bound f φ a b x (colourT κ) i) := by
        have hpair : Measurable (fun x : Config N => (x, i)) := measurable_id.prodMk measurable_const
        have h := (hcoef (colourT κ)).comp hpair
        exact h
      have hn : Measurable (fun x : Config N => ‖coefficient δ σ back ell bound f φ a b x (colourT κ) i‖) :=
        continuous_norm.measurable.comp hc
      exact (measurable_const.mul hn).div_const ell
    · simp only [if_neg hi]
      exact measurable_const

end RepulsiveChaos.VariationAssembly
