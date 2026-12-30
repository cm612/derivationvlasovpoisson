module

public import RieszChaos.ProofsB.SoftReverse.Sdvd3Core
public import RieszChaos.ProofsB.SoftReverse.Sdsb3Family

/-! # V1 `sdvd_dev`: the reversed remainder bound from `sdvd_pathwise` (prefix `sdvd_`, writer B)

Named inputs: `SdvSupStmt` (hSup) and `SdvMeasStmt` (joint measurability, as in `sdsb_small`).
Conclusion `SdvDevStmt` with `δ N = (2T)·(N^γ·K(1+ℓ)^4(N^{-1/2}d^{-3/2}+N^{-1}d^{-3}+N^{-1/2}))`,
`K = C'+2+C⁴`, `γ = min((1-3σ)/4, 1/80)`, `d = N^{-σ}`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- Measurability of `Z ↦ pathLogRatio S g fin u Z` for `fin = g 0`. -/
lemma sdvd_plr_meas {N : ℕ} {χ : ℝ → ℝ} {d : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (g : ℝ → Phase → ℝ) (u : ℝ)
    (hg0 : Measurable (g 0)) (hgu : Measurable (g u)) :
    Measurable (fun Z : Config N => pathLogRatio S g (g 0) u Z) := by
  unfold pathLogRatio
  refine Finset.measurable_sum _ fun i _ => Measurable.sub ?_ ?_
  · exact (hg0.comp (measurable_pi_apply i)).log
  · exact (hgu.comp ((measurable_pi_apply i).comp (hS.measurable u))).log

/-- Measurability of `Z₀ ↦ R̃(S t₀ Z₀)` from the joint measurability of its two integrands. -/
lemma sdvd_rem_meas {N : ℕ} {C₂ d t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h0 : 0 ≤ t₀) (S : ℝ → Config N → Config N)
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)))
    (hX : Measurable (fun p : ℝ × Config N => (softTimeInterval t₀).indicator (fun s =>
        sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
          (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (Ot.P s t₀)
          (sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) s (sdvdF (S t₀ p.2)))) p.1))
    (hSc : Measurable (fun p : ℝ × Config N => (softTimeInterval t₀).indicator (fun s =>
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          inner ℝ (velocityScore (sdyRevG t₀ g) s (sdvdRevFlow S s (sdvdF (S t₀ p.2)) i))
            (regularisedRieszField 2 χ d (sdyRevG t₀ g) s
              (position (sdvdRevFlow S s (sdvdF (S t₀ p.2)) i)))) p.1)) :
    Measurable (fun Z₀ : Config N => sdvdRem S Ot (S t₀ Z₀)) := by
  have hI : ∀ (F : ℝ × Config N → ℝ), Measurable F →
      Measurable (fun Z₀ : Config N => ∫ s in Ioc (0 : ℝ) t₀, F (s, Z₀)) := by
    intro F hF
    have hF2 : StronglyMeasurable (fun q : Config N × ℝ => F (q.2, q.1)) :=
      (hF.comp measurable_swap).stronglyMeasurable
    exact (hF2.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t₀))).measurable
  have hcongr : ∀ (F : ℝ → Config N → ℝ),
      Measurable (fun p : ℝ × Config N => (softTimeInterval t₀).indicator (fun s => F s p.2) p.1) →
      Measurable (fun Z₀ : Config N => ∫ s in Ioc (0 : ℝ) t₀, F s Z₀) := by
    intro F hF
    have e : (fun Z₀ : Config N => ∫ s in Ioc (0 : ℝ) t₀, F s Z₀)
        = fun Z₀ : Config N => ∫ s in Ioc (0 : ℝ) t₀,
          (softTimeInterval t₀).indicator (fun s => F s Z₀) s :=
      funext fun Z₀ => setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        (Set.indicator_of_mem (show s ∈ softTimeInterval t₀ from Ioc_subset_Icc_self hs)
          (fun s => F s Z₀)).symm
    rw [e]
    exact hI _ hF
  unfold sdvdRem
  simp only [intervalIntegral.integral_of_le h0]
  exact (hcongr (fun s Z₀ => sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
      (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (Ot.P s t₀)
      (sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) s (sdvdF (S t₀ Z₀)))) hX).neg.add
    (hcongr (fun s Z₀ => (N : ℝ)⁻¹ * ∑ i : Fin N,
      inner ℝ (velocityScore (sdyRevG t₀ g) s (sdvdRevFlow S s (sdvdF (S t₀ Z₀)) i))
        (regularisedRieszField 2 χ d (sdyRevG t₀ g) s
          (position (sdvdRevFlow S s (sdvdF (S t₀ Z₀)) i)))) hSc)

/-- Per-time bound for the reversed integrand at time `s ∈ [0,t₀]`, via `hSup` on the reversed data. -/
lemma sdvd_perS {N : ℕ} {C C₂ C' d t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d t₀ χ g Φ)
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure g 0) (sdyW χ d g Φ)) (hN : 2 ≤ N)
    (hsup : ∀ s ∈ softTimeInterval t₀, ∫⁻ ξ, (⨆ t : Icc s t₀, ENNReal.ofReal |sdeErr χ d g Φ
        (vlasovMeasure g 0) (sdyW χ d g Φ) s (Ot.P s t) ξ|) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
          ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2))
    (hK : ∀ s ∈ softTimeInterval t₀, Measurable (sdsb_k χ d g Φ Ot.P t₀ s (N := N)))
    (hC'0 : 0 ≤ C') {s : ℝ} (hs : s ∈ softTimeInterval t₀) :
    ∫⁻ y, sdsb_F' χ d g Φ Ot.P t₀ s y ∂(productLaw g s N)
      ≤ ENNReal.ofReal ((C' + 2 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 *
          ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
            + (N : ℝ) ^ (-1 / 2 : ℝ))) := by
  haveI : IsProbabilityMeasure (productLaw g s N) := isProbabilityMeasure_productLaw (hD.prob s hs)
  have hd0 : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg (one_le_one_div hd0 hd1)
  set P : ℝ := (1 + Real.log (1 / d)) ^ 4 with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
  set A' : ℝ := (N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ) with hA'
  have hA'0 : 0 ≤ A' := by
    rw [hA']
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hd0.le _))
      (mul_nonneg (inv_nonneg.2 hNpos.le) (Real.rpow_nonneg hd0.le _))
  set n : ℝ := (N : ℝ) ^ (-1 / 2 : ℝ) with hn
  have hn0 : 0 ≤ n := Real.rpow_nonneg hNpos.le _
  set a : ℝ := (C' + 1) * P * A' with ha
  have hapos : 0 < a := by
    have hA'pos : 0 < A' := by
      rw [hA']
      exact add_pos (mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hd0 _))
        (mul_pos (inv_pos.2 hNpos) (Real.rpow_pos_of_pos hd0 _))
    rw [ha]; exact mul_pos (mul_pos (by linarith) (by linarith)) hA'pos
  have hsupA : ∫⁻ ξ, (sdsb_k χ d g Φ Ot.P t₀ s ξ) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      ≤ ENNReal.ofReal (a ^ 2) := by
    refine (hsup s hs).trans (ENNReal.ofReal_le_ofReal ?_)
    apply pow_le_pow_left₀ (by positivity)
    rw [ha, hA', hP]
    have : 0 ≤ (1 + Real.log (1 / d)) ^ 4 * ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ)
        + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) := by
      rw [← hA', ← hP]; exact mul_nonneg (by linarith) hA'0
    nlinarith
  have hsup1 := sdsb_sup_int hD Ot hs (hK s hs) hapos hsupA
  have hsc1 := sdsb_sdsa_int hD hs hN
  have hπ := sdsb_pi_meas (N := N) hD hs
  have hf : Measurable (fun Y : Config N => sdsb_k χ d g Φ Ot.P t₀ s (fun i => Φ 0 s (Y i))) :=
    (hK s hs).comp hπ
  have hsplit : ∫⁻ y, sdsb_F' χ d g Φ Ot.P t₀ s y ∂(productLaw g s N)
      = ∫⁻ Y, sdsb_k χ d g Φ Ot.P t₀ s (fun i => Φ 0 s (Y i)) ∂(productLaw g s N)
        + ∫⁻ Y, ENNReal.ofReal |sdsa_F χ d g s N Y| ∂(productLaw g s N) := by
    unfold sdsb_F'
    exact lintegral_add_left hf _
  have hineq : a + (1 + C ^ 4) * n ≤ (C' + 2 + C ^ 4) * P * (A' + n) := by
    have e : (C' + 2 + C ^ 4) * P * (A' + n) - (a + (1 + C ^ 4) * n)
        = P * A' * (1 + C ^ 4) + n * ((C' + 2 + C ^ 4) * (P - 1) + (C' + 1)) := by
      rw [ha]; ring
    have h1 : 0 ≤ P * A' * (1 + C ^ 4) := by positivity
    have h2 : 0 ≤ n * ((C' + 2 + C ^ 4) * (P - 1) + (C' + 1)) := by
      apply mul_nonneg hn0
      have : 0 ≤ P - 1 := by linarith
      positivity
    linarith
  rw [hsplit]
  calc ∫⁻ Y, sdsb_k χ d g Φ Ot.P t₀ s (fun i => Φ 0 s (Y i)) ∂(productLaw g s N)
        + ∫⁻ Y, ENNReal.ofReal |sdsa_F χ d g s N Y| ∂(productLaw g s N)
      ≤ ENNReal.ofReal a + ENNReal.ofReal ((1 + C ^ 4) * n) := add_le_add hsup1 hsc1
    _ = ENNReal.ofReal (a + (1 + C ^ 4) * n) :=
        (ENNReal.ofReal_add (by linarith) (by positivity)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have e2 : (C' + 2 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ)) = (C' + 2 + C ^ 4) * P * (A' + n) := by
          rw [hP, hA', hn]
        rw [e2]
        exact hineq

end RieszChaos.ProofsB
