module

public import RieszChaos.ProofsB.SoftReverse.SdgBeta
public import RieszChaos.ProofsB.SoftReverse.SdgVolS
public import RieszChaos.ProofsB.SoftReverse.SdoDefs

/-! # The Volterra step for a given `SdyOps` (item (1) induction step)

For `s ≤ t` in the soft time interval, with the kernel `W = sdyW` and an abstract induction function `A`,
`∫_{z'} (O.P s t z z')² ≤ 3 ∫_{z'} (∫_s^t sdyB)² + 6 L² (t-s) ∫_s^t A(t-u) du`. Time is clamped to
`[0,T]` inside the abstract step lemma so that all integrands are globally continuous. -/

@[expose] public section

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

/-- Continuity of `(u,w,z') ↦ O.P (clamp u) t w z'` for `t` in the soft time interval. -/
lemma sdg_P_clamp_cont {C₁ d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (O : SdyOps C₁ d T μ W) (f : ℝ → ℝ) (hf : Continuous f) (hmem : ∀ u : ℝ, f u ∈ softTimeInterval T)
    (t : ℝ) (ht : t ∈ softTimeInterval T) :
    Continuous (fun p : ℝ × Phase × Phase => O.P (f p.1) t p.2.1 p.2.2) := by
  have hcont : Continuous (fun p : ℝ × Phase × Phase => ((f p.1, t), (p.2.1, p.2.2))) :=
    ((hf.comp continuous_fst).prodMk continuous_const).prodMk
      (continuous_fst.comp continuous_snd |>.prodMk (continuous_snd.comp continuous_snd))
  have hmem' : ∀ p : ℝ × Phase × Phase, ((f p.1, t), (p.2.1, p.2.2)) ∈
      (softTimeInterval T ×ˢ softTimeInterval T) ×ˢ (Set.univ : Set (Phase × Phase)) :=
    fun p => Set.mk_mem_prod (Set.mk_mem_prod (hmem p.1) ht) (Set.mem_univ _)
  have := O.P_cont.comp_continuous hcont hmem'
  exact this

set_option maxHeartbeats 800000 in
/-- The Volterra step for `O.P` with clamped kernels, in unclamped form. -/
theorem sdg_vol_O {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    {CW L : ℝ} (hCW0 : 0 ≤ CW) (hL0 : 0 ≤ L)
    (hCW : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |sdyW χ d g Φ u a b| ≤ CW / d ^ 2)
    (hLc : ∀ u ∈ softTimeInterval T, ∀ z' : Phase, ∫ w, |sdyW χ d g Φ u w z'| ∂(vlasovMeasure g 0) ≤ L)
    (hLr : ∀ u ∈ softTimeInterval T, ∀ w : Phase, ∫ z', |sdyW χ d g Φ u w z'| ∂(vlasovMeasure g 0) ≤ L)
    (A : ℝ → ℝ) (hA : Continuous A) (hA0 : ∀ σ, 0 ≤ σ → 0 ≤ A σ)
    (hIH : ∀ u ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, u ≤ t → ∀ w : Phase,
      ∫ z', (O.P u t w z') ^ 2 ∂(vlasovMeasure g 0) ≤ A (t - u))
    {s t : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T) (hst : s ≤ t) (z : Phase) :
    ∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0)
      ≤ 3 * ∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0)
        + 6 * L ^ 2 * (t - s) * ∫ u in s..t, A (t - u) := by
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hT : 0 < T := hD.T_pos
  have hd : 0 < d := hD.d_pos
  have hIcc : ∀ u ∈ uIcc s t, u ∈ softTimeInterval T := fun u hu => by
    rw [uIcc_of_le hst] at hu
    exact ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hcl : ∀ u ∈ uIcc s t, sdgClamp T u = u := fun u hu => sdgClamp_eq (hIcc u hu)
  have hWc := sdg_comp_W hD (sdgClamp T) (sdgClamp_cont T) (sdgClamp_mem hT)
  have hbc : Continuous (fun p : ℝ × Phase × Phase => sdyB χ d g Φ (sdgClamp T p.1) p.2.1 p.2.2) := by
    unfold sdyB
    exact Continuous.add hWc (sdg_comp_Wsw hD (sdgClamp T) (sdgClamp_cont T) (sdgClamp_mem hT))
  have hPc := sdg_P_clamp_cont O (sdgClamp T) (sdgClamp_cont T) (sdgClamp_mem hT) t ht
  have hPB : ∀ u w z, |O.P (sdgClamp T u) t w z| ≤ C₁ / d := fun u w z =>
    O.P_sup (sdgClamp T u) (sdgClamp_mem hT u) t ht w z
  have hWB : ∀ u w z, |sdyW χ d g Φ (sdgClamp T u) w z| ≤ CW / d ^ 2 := fun u w z =>
    hCW (sdgClamp T u) (sdgClamp_mem hT u) w z
  have hbB : ∀ u z z', |sdyB χ d g Φ (sdgClamp T u) z z'| ≤ 2 * (CW / d ^ 2) := fun u z z' => by
    unfold sdyB
    have h3 := abs_add_le (sdyW χ d g Φ (sdgClamp T u) z z') (sdyW χ d g Φ (sdgClamp T u) z' z)
    linarith [hCW (sdgClamp T u) (sdgClamp_mem hT u) z z', hCW (sdgClamp T u) (sdgClamp_mem hT u) z' z]
  have hLc' : ∀ u ∈ uIcc s t, ∀ z', ∫ w, |sdyW χ d g Φ (sdgClamp T u) w z'| ∂(vlasovMeasure g 0) ≤ L :=
    fun u hu z' => by
      rw [hcl u hu]
      exact hLc u (hIcc u hu) z'
  have hLr' : ∀ u ∈ uIcc s t, ∀ w, ∫ z', |sdyW χ d g Φ (sdgClamp T u) w z'| ∂(vlasovMeasure g 0) ≤ L :=
    fun u hu w => by
      rw [hcl u hu]
      exact hLr u (hIcc u hu) w
  have hIH' : ∀ u ∈ uIcc s t, ∀ w, ∫ z', (O.P (sdgClamp T u) t w z') ^ 2 ∂(vlasovMeasure g 0) ≤ A (t - u) :=
    fun u hu w => by
      rw [hcl u hu]
      exact hIH u (hIcc u hu) t ht (by rw [uIcc_of_le hst] at hu; exact hu.2) w
  have hvol : ∀ z₁ z₂, O.P s t z₁ z₂ = ∫ u in s..t,
      (sdyB χ d g Φ (sdgClamp T u) z₁ z₂
        - ∫ w, (sdyW χ d g Φ (sdgClamp T u) w z₁ * O.P (sdgClamp T u) t w z₂
            + O.P (sdgClamp T u) t z₁ w * sdyW χ d g Φ (sdgClamp T u) w z₂) ∂(vlasovMeasure g 0)) := by
    intro z₁ z₂
    rw [O.P_volterra s hs t ht z₁ z₂]
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [hcl u hu, sdyB]
  have key := sdg_volterra_step (μ := vlasovMeasure g 0) (Wf := fun u w z => sdyW χ d g Φ (sdgClamp T u) w z)
    (Pf := fun u w z => O.P (sdgClamp T u) t w z) (bf := fun u z z' => sdyB χ d g Φ (sdgClamp T u) z z')
    (Φ := A) hWc hPc hbc (BW := CW / d ^ 2) (BP := C₁ / d) (Bb := 2 * (CW / d ^ 2)) hWB hPB hbB hst hL0
    hLc' hLr' hA (fun σ hσ => hA0 σ (by rw [uIcc_of_le (sub_nonneg.2 hst)] at hσ; exact hσ.1))
    hIH' hvol z
  have hI : ∀ z' : Phase, (∫ u in s..t, sdyB χ d g Φ (sdgClamp T u) z z')
      = ∫ u in s..t, sdyB χ d g Φ u z z' := fun z' =>
    intervalIntegral.integral_congr (fun u hu => by
      simp only [hcl u hu])
  have hcongr : (∫ z', (∫ u in s..t, sdyB χ d g Φ (sdgClamp T u) z z') ^ 2 ∂(vlasovMeasure g 0))
      = ∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0) := by
    congr 1; funext z'; rw [hI z']
  rw [hcongr] at key
  exact key

end RieszChaos.ProofsB
