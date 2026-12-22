module

public import CoulombCutoff.Long.S5Paths.PathsBootstrapGeomAux
public import CoulombCutoff.Long.S5Paths.PathsBootstrapImpulseAux
public import CoulombCutoff.Long.S5Paths.PartnerTailAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The nonnegative integrand measuring the near force impulse from one particle. -/
noncomputable def pathsBootstrapAbsNear {N : ℕ} (χ : ℝ → ℝ) (Kε : Pos → Pos) (b : ℝ)
    (Z : Config N) (i j : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ‖Kε ((Z i).1 - (Z j).1) - farKernelLong χ Kε b ((Z i).1 - (Z j).1)‖

open Classical in
/-- All near interactions external to the small group. Those outside the original
component are bounded by the supplied impulse; those inside it are few and fast. -/
theorem pathsBootstrap_exterior_impulse {N m : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip E a t ts b C₀ R : ℝ} (hΛ : 0 ≤ Λ) (hL : 1 ≤ Lip)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : ∀ s ∈ Set.Icc a t, ∀ j,
      phaseDist (pd.Φ s Z₀ j) (pd.φ s 0 (Z₀ j)) ≤ E)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ ts) (hts : ts ≤ pd.T)
    (hK : IsCutoffKernel ω (cutoffScale pd.β N) C₀ pd.Kε)
    (hN : 0 < N) (hb : 0 < b) (hbη : b ≤ etaScale pd.β N) (hηE : etaScale pd.β N ≤ E)
    (hR : 128 * Lip * E ≤ R) (i : Fin N)
    (hcap : ((initialGraph Z₀ R).connectedComponentMk i).supp.ncard ≤ m)
    (hout : (∫ s in (0 : ℝ)..ts, ∑ k ∈ Finset.univ.filter (fun k => ¬ (initialGraph Z₀ R).Reachable i k),
      pathsBootstrapAbsNear pd.χ pd.Kε b (pd.Φ s Z₀) i k) ≤ etaScale pd.β N) :
    let A := (Set.toFinite ((initialGraph Z₀ (128 * Lip * E)).connectedComponentMk i).supp).toFinset
    (∫ s in a..t, ∑ k ∈ Finset.univ \ A, pathsBootstrapAbsNear pd.χ pd.Kε b (pd.Φ s Z₀) i k) ≤
      (1 + (m : ℝ) * ((⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|))) *
        etaScale pd.β N := by
  classical
  dsimp only
  let η := etaScale pd.β N
  let ρ := 128 * Lip * E
  let A := (Set.toFinite ((initialGraph Z₀ ρ).connectedComponentMk i).supp).toFinset
  let D := Finset.univ.filter (fun k => ¬ (initialGraph Z₀ R).Reachable i k)
  let I := (Finset.univ \ A) \ D
  let F (k : Fin N) (s : ℝ) := pathsBootstrapAbsNear pd.χ pd.Kε b (pd.Φ s Z₀) i k
  let K := (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hη : 0 < η := by dsimp [η, etaScale, cutoffScale]; positivity
  have hE : 0 < E := hη.trans_le hηE
  have hL0 : 0 ≤ Lip := by linarith
  have hD : D ⊆ Finset.univ \ A := by
    intro k hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun ha => ?_⟩
    have hm : k ∈ ((initialGraph Z₀ ρ).connectedComponentMk i).supp := by simpa [A] using ha
    have hr := ((SimpleGraph.ConnectedComponent.exact
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hm)).symm).mono
        (pathsBootstrap_graph_mono Z₀ hR)
    exact (Finset.mem_filter.mp hk).2 hr
  have hI : ((I.card : ℝ)) ≤ m := by
    let B := ((initialGraph Z₀ R).connectedComponentMk i).supp
    have hs : (↑I : Set (Fin N)) ⊆ B := by
      intro k hk
      have hh := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hk)).2
      have hr : (initialGraph Z₀ R).Reachable i k := by
        by_contra hn
        exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
        (SimpleGraph.ConnectedComponent.sound hr.symm)
    have hh := Set.ncard_le_ncard hs (Set.toFinite B)
    rw [Set.ncard_coe_finset] at hh
    exact_mod_cast hh.trans hcap
  have hc (j : Fin N) : Continuous (fun s => pd.Φ s Z₀ j) :=
    continuous_iff_continuousAt.2 (fun s => (hasDerivAt_pi.mp (hΦ.deriv Z₀ s) j).continuousAt)
  let X (k : Fin N) (s : ℝ) := (pd.Φ s Z₀ i).1 - (pd.Φ s Z₀ k).1
  have hx (k : Fin N) : Continuous (X k) := (continuous_fst.comp (hc i)).sub (continuous_fst.comp (hc k))
  have hf (k : Fin N) : Continuous (F k) := by
    have hcK := hK.continuous.comp (hx k)
    have hcχ := hχ.contDiff.continuous.comp
      (((continuous_const.mul (hx k).norm).div_const b) : Continuous (fun r => 2 * ‖X k r‖ / b))
    unfold F pathsBootstrapAbsNear farKernelLong
    exact continuous_const.mul (hcK.sub (hcK.sub (hcχ.smul hcK))).norm
  have hFn (k : Fin N) (s : ℝ) : 0 ≤ F k s := by dsimp [F, pathsBootstrapAbsNear]; positivity
  have hFD : (∫ s in a..t, ∑ k ∈ D, F k s) ≤ η := by
    have hh : Continuous (fun s => ∑ k ∈ D, F k s) :=
      continuous_finsetSum _ (fun k _ => hf k)
    exact (intervalIntegral.integral_mono_interval ha hat ht (Filter.Eventually.of_forall (fun s =>
      Finset.sum_nonneg (fun k _ => hFn k s))) (hh.intervalIntegrable _ _)).trans hout
  have hFi (k : Fin N) (hk : k ∈ I) : (∫ s in a..t, F k s) ≤ K * η := by
    have hka : k ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2
    have hnr : ¬ (initialGraph Z₀ ρ).Reachable i k := fun hr =>
      hka (by
        have hm : k ∈ ((initialGraph Z₀ ρ).connectedComponentMk i).supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 (SimpleGraph.ConnectedComponent.sound hr.symm)
        simpa [A] using hm)
    have hdist := farImpulse_outside_distance Z₀ ρ i k hnr
    have hbE := hbη.trans hηE
    have hsep : 4 * Lip * (2 * E + b) ≤ phaseDist (Z₀ i) (Z₀ k) := by
      refine le_trans (mul_le_mul_of_nonneg_left (show 2 * E + b ≤ 32 * E by linarith) (by positivity)) ?_
      calc 4 * Lip * (32 * E) = ρ := by dsimp [ρ]; ring
           _ ≤ _ := hdist.le
    let U := 32 * E
    let Q : Set ℝ := {s | ‖X k s‖ ≤ b}
    have hU : 0 < U := by dsimp [U]; positivity
    have hQ : MeasurableSet Q := measurableSet_le (hx k).norm.measurable measurable_const
    have hηpos : 0 < cutoffScale pd.β N := Real.rpow_pos_of_pos hn _
    have hh := pathsBootstrap_local_pair_impulse pd Z₀ hsol hω hφ hΦ hχ hΛ hL0 hE.le hLip hfield
      hstop (Set.Icc_subset_Icc ha (ht.trans hts)) hat hK hηpos hb hU hN
      (show 16 * (E + η) ≤ U by dsimp [U]; linarith only [hηE]) hbη i k Q
      (fun s hs hq => by
        have hcomp : ∀ s u r z, pd.φ s u (pd.φ u r z) = pd.φ s r z :=
          IsVlasovCharacteristic.comp hω hsol hφ
        have hh := farImpulse_contact_from_marks hL hLip hcomp hφ.self
          ⟨le_rfl, ha.trans (hat.trans (ht.trans hts))⟩
          ⟨ha.trans hs.1, hs.2.trans (ht.trans hts)⟩ hE.le hb.le
          (hstop s hs i) (hstop s hs k) (show ‖X k s‖ ≤ b from hq) hsep
        refine ⟨hq, ?_⟩
        refine le_trans ?_ hh.1
        apply (le_div_iff₀ (by positivity : 0 < 4 * Lip)).2
        calc _ = ρ := by dsimp [U, ρ]; ring
             _ ≤ _ := hdist.le)
      (partner_intervalIntegrable_indicator (hf k) hQ a t)
    have hEq : (∫ s in a..t, F k s) = ∫ s in a..t, Q.indicator (F k) s := by
      apply intervalIntegral.integral_congr
      intro s _
      by_cases h : s ∈ Q
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        have hzero := (partnerNearForce_bounds hχ (Kε := pd.Kε) hb (X k s)).2
          (le_of_lt (lt_of_not_ge h))
        simp [F, pathsBootstrapAbsNear, X, hzero]
    rw [hEq]
    have hηsq : η ^ 2 = ((N : ℝ) * cutoffScale pd.β N)⁻¹ := partner_eta_sq hN
    have hnorm : (⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) *
        (16 * max 1 |C₀| / ((N : ℝ) * cutoffScale pd.β N * U)) = K * (η^2 / U) := by
      rw [hηsq]
      dsimp [K]
      field_simp [hn.ne', hηpos.ne', hU.ne'] <;> ring
    rw [hnorm] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [div_le_iff₀ hU]
    have hηU : η ≤ U := by dsimp [U]; linarith [hηE]
    simpa [pow_two] using mul_le_mul_of_nonneg_left hηU hη.le
  change (∫ s in a..t, ∑ k ∈ Finset.univ \ A, F k s) ≤ (1 + (m : ℝ) * K) * η
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hf k).intervalIntegrable _ _)]
  rw [← Finset.sum_sdiff (f := fun k => ∫ s in a..t, F k s) hD]
  have hD' : (∑ k ∈ D, ∫ s in a..t, F k s) ≤ η := by
    rw [← intervalIntegral.integral_finsetSum (fun k _ => (hf k).intervalIntegrable _ _)]
    exact hFD
  calc
    _ ≤ (∑ _k ∈ I, K * η) + η := add_le_add (Finset.sum_le_sum hFi) hD'
    _ = (I.card : ℝ) * (K * η) + η := by simp
    _ ≤ (m : ℝ) * (K * η) + η := add_le_add (mul_le_mul_of_nonneg_right hI (by positivity)) le_rfl
    _ = _ := by ring

end CoulombCutoff
