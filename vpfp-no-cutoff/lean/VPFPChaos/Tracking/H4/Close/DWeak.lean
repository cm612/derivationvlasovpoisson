module

public import VPFPChaos.Tracking.H4.Close.DGrad
public import VPFPChaos.Tracking.H4.Close.DNewton
public import VPFPChaos.Tracking.H2.Close.All

/-!
# The weak inequality of `trkH1WeakTime` for the regularised drift

The H2 weak inequality `trkH2_all` is rewritten in the H1 form. The killing term is absent
(`Wf = 0`), the density identities turn `hk` into `g`, and on the support of `g` the regularised drift
coincides with the k-marginal drift `trkH2_drift`.

Main declaration: `trkH4d_weakIneq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2
open VPFPChaos.Tracking.H1Time VPFPChaos.Tracking.S2 VPFPChaos.Dynkin

/-- Integral against a nonnegative measurable density, in the product form used by `trkH1WeakTime`. -/
lemma trkH4d_integral_withDensity {k : ℕ} (g : (Fin k → Phase) → ℝ) (hg : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (ψ : (Fin k → Phase) → ℝ) :
    ∫ z, ψ z ∂(volume.withDensity fun z => ENNReal.ofReal (g z)) = ∫ z, ψ z * g z := by
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top) ψ]
  congr 1
  ext z
  simp [smul_eq_mul, ENNReal.toReal_ofReal (hg0 z), mul_comm]

/-- On a configuration with pairwise distances above `N^{-4}`, the regularised drift equals the
k-marginal drift on `[0,T]`. -/
lemma trkH4d_drift_eq {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) {T : ℝ}
    {E : ℝ → Pos → Pos} {k : ℕ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) T) (z : Fin k → Phase)
    (hz : ∀ i j, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖) :
    trkH4c_driftR φ N T E k q z = trkH2_drift φ (trkH2_a N) N E k q z := by
  funext i
  unfold trkH4c_driftR trkH2_drift
  rw [trkS2_clamp_eq (hq.1.trans hq.2) hq]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  exact trkH4d_A_eq φ hφ N hN _ (hz i j (Finset.ne_of_mem_erase hj).symm).le

/-- **(E)** The weak inequality of `trkH1WeakTime` with killing term `0`, from `trkH2_all`
and the four identities of the densities. -/
theorem trkH4d_weakIneq {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {b M0 : ℝ} (hb : 0 < b) (hM0 : 0 < M0)
    {L0 : ℝ} (hL0 : 2 * b + 1 < L0) {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ} (hC₀ : 0 < C₀')
    (hRef : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hn1 : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ (N : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (mfun : ℝ → ℝ) (hB : trkH2_Backward ν t E u Gfun)
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH2_a N) ^ 2 ∨ α = -((trkH2_a N) ^ 2))
    (g S : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (𝒦 : Set (Fin k → Phase))
    (hgm : Measurable (fun p : ℝ × (Fin k → Phase) => g p.1 p.2))
    (hg0 : ∀ s z, 0 ≤ g s z)
    (hzero : ∀ s z, (z ∉ 𝒦 ∨ ∃ i j, i ≠ j ∧ ‖(z i).1 - (z j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)) → g s z = 0)
    (hkId : ∀ s ∈ Icc (0 : ℝ) t, trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
        = volume.withDensity (fun z => ENNReal.ofReal (g s z)))
    (hSId : ∀ s ∈ Icc (0 : ℝ) t, ∀ ψ : (Fin k → Phase) → ℝ, Continuous ψ → HasCompactSupport ψ →
        (∀ z, 0 ≤ ψ z) → ∫ z, S s z * ψ z
          = trkH2_absSourcePair φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t s ψ)
    (hJId : ∀ s ∈ Icc (0 : ℝ) t, ∀ i, ∀ Ψ : (Fin k → Phase) → Pos, Continuous Ψ →
        HasCompactSupport Ψ →
        ∫ z, inner ℝ (J s i z) (Ψ z)
          = trkH4c_fluxVec φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s i Ψ)
    (hFInt : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin k, ∀ Ψ : (Fin k → Phase) → Pos, Continuous Ψ →
        HasCompactSupport Ψ →
        Integrable (fun ω => trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
          inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
              + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
                  trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
            (Ψ (fun l : Fin k => Z ω s (Fin.castLE hk l)))) (sampleLaw n fIn W)) :
    trkH1WeakTime k ν t (trkH4c_driftR φ N T E k) (fun _ _ => 0) S J g := by
  intro ψ hψ hψc hψ0 s t' hs hst' ht'
  have htT : t ≤ T := ht.2
  have hsI : s ∈ Icc (0 : ℝ) t := ⟨hs, hst'.trans ht'⟩
  have ht'I : t' ∈ Icc (0 : ℝ) t := ⟨hs.trans hst', ht'⟩
  have hgs : ∀ q, Measurable (fun z => g q z) := fun q =>
    hgm.comp (measurable_const.prodMk measurable_id)
  have hH := trkH2_all T C0 m κ hT hm hκ φ hφ b M0 hb hM0 L0 hL0 N ν hN hrange fIn W E γ C₀' hC₀
    hRef n hn1 hn2 Z hZ t ht u Gfun mfun hB k hk α hα ψ hψ hψc hψ0 s t' hs hst' ht' htT
  have hL : ∫ z, ψ z * g t' z = ∫ z, ψ z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t t') := by
    rw [hkId t' ht'I, trkH4d_integral_withDensity (g t') (hgs t') (hg0 t') ψ]
  have hS : ∫ z, ψ z * g s z = ∫ z, ψ z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
    rw [hkId s hsI, trkH4d_integral_withDensity (g s) (hgs s) (hg0 s) ψ]
  have key : ∀ q ∈ Icc s t',
      (∫ z, (genK ν ψ z (trkH4c_driftR φ N T E k q z) - (fun _ _ => (0 : ℝ)) q z * ψ z) * g q z)
        + (∫ z, S q z * ψ z)
        + ∑ i : Fin k, ∫ z, inner ℝ (J q i z)
            (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
      = (∫ z, genK ν ψ z (trkH2_drift φ (trkH2_a N) N E k q z)
            ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q))
        + trkH2_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q ψ
        + trkH2_absSourcePair φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t q ψ := by
    intro q hq
    have hqI : q ∈ Icc (0 : ℝ) t := ⟨hs.trans hq.1, hq.2.trans ht'⟩
    have hqT : q ∈ Icc (0 : ℝ) T := ⟨hqI.1, hqI.2.trans htT⟩
    have hA1 : (∫ z, (genK ν ψ z (trkH4c_driftR φ N T E k q z) - (fun _ _ => (0 : ℝ)) q z * ψ z)
          * g q z)
        = ∫ z, genK ν ψ z (trkH2_drift φ (trkH2_a N) N E k q z)
            ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q) := by
      rw [hkId q hqI, trkH4d_integral_withDensity (g q) (hgs q) (hg0 q)
        (fun z => genK ν ψ z (trkH2_drift φ (trkH2_a N) N E k q z))]
      congr 1
      ext z
      by_cases hz0 : g q z = 0
      · simp [hz0]
      · have hmem : ¬ (z ∉ 𝒦 ∨ ∃ i j, i ≠ j ∧ ‖(z i).1 - (z j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)) :=
          fun h => hz0 (hzero q z h)
        push_neg at hmem
        have hdr := trkH4d_drift_eq (E := E) hφ hN hqT z (fun i j hij => lt_of_not_ge (fun h => by
          have := hmem.2 i j hij
          exact absurd h (not_le.2 this)))
        simp only [hdr]
        ring
    have hA2 : (∫ z, S q z * ψ z) = trkH2_absSourcePair φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t q ψ :=
      hSId q hqI ψ hψ.continuous hψc hψ0
    have hA3 : ∑ i : Fin k, ∫ z, inner ℝ (J q i z)
            (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
        = trkH2_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q ψ := by
      have h1 : ∀ i : Fin k, ∫ z, inner ℝ (J q i z)
            (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
          = trkH4c_fluxVec φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q i
              (fun z => gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) :=
        fun i => hJId q hqI i _ (trkH4d_gradTest i ψ hψ hψc).1 (trkH4d_gradTest i ψ hψ hψc).2
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      unfold trkH4c_fluxVec trkH2_fluxPair
      rw [← integral_finsetSum _ (fun i _ => hFInt q hqI i _ (trkH4d_gradTest i ψ hψ hψc).1
        (trkH4d_gradTest i ψ hψ hψc).2)]
      congr 1
      ext ω
      rw [Finset.mul_sum]
    rw [hA1, hA2, hA3]
    ring
  have hint : ∫ q in s..t', (∫ z, (genK ν ψ z (trkH4c_driftR φ N T E k q z)
        - (fun _ _ => (0 : ℝ)) q z * ψ z) * g q z)
        + (∫ z, S q z * ψ z)
        + ∑ i : Fin k, ∫ z, inner ℝ (J q i z)
            (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
      = ∫ q in s..t', ((∫ z, genK ν ψ z (trkH2_drift φ (trkH2_a N) N E k q z)
            ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q))
        + trkH2_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q ψ
        + trkH2_absSourcePair φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t q ψ) :=
    intervalIntegral.integral_congr fun q hq => by
      rw [uIcc_of_le hst'] at hq
      exact key q hq
  rw [hL, hS]
  linarith [hH, hint]

end VPFPChaos.Tracking.H4.Close
