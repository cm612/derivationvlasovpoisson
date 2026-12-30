module

public import RieszChaos.ProofsB.IndGErr
public import RieszChaos.ProofsB.IndFShell
public import RieszChaos.ProofsB.IndFTail5
public import RieszChaos.ProofsB.IndFBase
public import RieszChaos.ProofsB.IndBShell

@[expose] public section

/-!
# IndG final theorem (`indg_micro_subcritical_short`)

The conclusion of `lemma_micro_subcritical` for `α < shortProofThreshold`, from the
hypothesis `hInd` (the `IndTarget` bound). The observable is the dyadic shell sum
`indgP`, with `R0`, `C`, `Λ`, and the exponents taken from the one-shell lemma
`indf_shell`, and `g = (1/(1+d) + γ)/2`.
-/

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

theorem indgP_neg {T α : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {Λ : ℝ → ℝ} {ξ η g R0 : ℝ} {N : ℕ} {R : ℝ} (h : ¬ (2 ≤ N ∧ 0 < R ∧ R ≤ R0)) :
    indgP T α χ f Φ Λ ξ η g R0 N R = fun _ _ => (0 : ℝ) := by
  unfold indgP
  rw [if_neg h]

/-- **Short-proof subcritical micro lemma.** The conclusion of `lemma_micro_subcritical`
for `α < shortProofThreshold`, given the `IndTarget` bound `hInd`. -/
theorem indg_micro_subcritical_short {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα' : α < shortProofThreshold)
    (hbase : BaseProfile α T f) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (hInd : ∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1 / 2 →
      ∀ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame α T f Φ → IndTarget α T d χ f Φ) :
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  have hα'' : α < 9 - Real.sqrt 51 := hα'
  have hs7 : (7 : ℝ) < Real.sqrt 51 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 51 by norm_num), Real.sqrt_nonneg 51]
  have hα2 : α ≤ 2 := by linarith
  have hαR : IsRieszExponent α := ⟨hα1, by linarith⟩
  obtain ⟨d, ξ, γ, δ, c, hd0, hdα, hd3, hξ0, hξ2, hγ1, hγ2, hξγ, hδ, hc, hexp⟩ :=
    indf_exponents hα''
  obtain ⟨Φ, hframe⟩ := exists_vlasovFrame hbase hαR
  have hT := hInd d hd0 hdα hd3 Φ hframe
  obtain ⟨Λ, hΛc, hΛ1, hΛb, hΛd⟩ := indb_exists_truncation
  have hγpos : 0 < γ := lt_trans (div_pos one_pos (by linarith)) hγ1
  have h1d : 0 < 1 - d := by linarith
  have h1d' : 0 < 1 + d := by linarith
  have hinv : 1 - d < 1 / γ := by
    have h := (lt_div_iff₀ h1d).mp hγ2
    rw [lt_div_iff₀ hγpos]
    linarith [mul_comm γ (1 - d)]
  obtain ⟨η, hη, hηξ, hηγ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ξ / 2 + d ∧ η ≤ 1 / γ - 1 + d :=
    ⟨min (ξ / 2 + d) (1 / γ - 1 + d), lt_min (by linarith) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨l, hl, hηl⟩ : ∃ l : ℕ, 1 ≤ l ∧ 3 ≤ η * l := by
    refine ⟨⌈3 / η⌉₊, ?_, ?_⟩
    · have h3 : (0 : ℝ) < 3 / η := div_pos (by norm_num) hη
      have := Nat.ceil_pos.mpr h3
      omega
    · have h := Nat.le_ceil (3 / η)
      rw [div_le_iff₀ hη] at h
      linarith [mul_comm η (⌈3 / η⌉₊ : ℝ)]
  obtain ⟨R0, hR0, hR01, C, hC, hsh⟩ := indf_shell hα1 hα2 hd0 hdα hd3 hχ hbase hframe hT hξ0
    hξ2 hγ2 hγ1 hξγ hδ hc hexp hΛc hΛ1 hΛb hΛd hη hηξ hηγ hl hηl
  have hshell : IndGShell α T χ f Φ Λ ξ η d c γ R0 C := hsh
  -- the parameter g between 1/(1+d) and γ
  obtain ⟨g, hg, hgγ, hγg⟩ : ∃ g : ℝ, 0 < g ∧ g < γ ∧ 1 / (1 + d) < g :=
    ⟨(1 / (1 + d) + γ) / 2, by positivity, by linarith, by linarith⟩
  obtain ⟨K, hK0, hKt⟩ := indf_tail hαR hbase hframe hχ
  have hy : 0 < g * (3 - α) - 1 := by
    have h1 : 1 < g * (1 + d) := by
      have := (div_lt_iff₀ h1d').mp hγg
      linarith
    have h2 : g * (1 + d) ≤ g * (3 - α) := mul_le_mul_of_nonneg_left (by linarith) hg.le
    linarith
  have hE := indg_tendsto_E (c := c) (K := K) hg.le hc hK0 hy
  -- the constants
  have hA0 : 0 < (1 - 1 / (2 : ℝ) ^ (η / 2))⁻¹ := indg_geomConst_pos (by positivity)
  have hB0 : 0 < (1 - 1 / (2 : ℝ) ^ (d - ξ / 2))⁻¹ := indg_geomConst_pos (by linarith)
  have hD0 : 0 < (1 - 1 / (2 : ℝ))⁻¹ := by norm_num
  have hSSCk : ∀ N : ℕ, ∀ R : ℝ, 2 ≤ N → 0 < R → R ≤ R0 → ∀ k < indgIdx g N R,
      SmoothSymmetricCorrection T (S N) (indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k)) := by
    intro N R hN hR hRR k hk
    obtain ⟨h0, h1, h2⟩ := indg_radii hN hR hRR hgγ hk
    exact (hshell N hN (S N) (hS N) _ h0 h1 h2 0 ⟨le_rfl, hbase.hT.le⟩).2.1
  have hMIk : ∀ N : ℕ, ∀ R s : ℝ, 2 ≤ N → 0 < R → R ≤ R0 → ∀ k < indgIdx g N R,
      s ∈ Set.Icc (0 : ℝ) T →
      MicroIntegrable T f (S N) (indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k))
        (shellSymmetrisedKernel α χ (R / 2 ^ k) f) s := by
    intro N R s hN hR hRR k hk hs
    obtain ⟨h0, h1, h2⟩ := indg_radii hN hR hRR hgγ hk
    exact (hshell N hN (S N) (hS N) _ h0 h1 h2 s hs).2.2.1
  -- the constant of the final bound
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = 2 * (1 - 1 / (2 : ℝ) ^ (η / 2))⁻¹ +
      C * (1 - 1 / (2 : ℝ) ^ (d - ξ / 2))⁻¹ + C * (1 - 1 / (2 : ℝ))⁻¹ + (C + 1) := ⟨_, rfl⟩
  have ha : 0 < min (η / 2) (min (d - ξ / 2) 1) :=
    lt_min (by linarith) (lt_min (by linarith) one_pos)
  -- the uniform bound for large N
  have hsupR : ∀ R : ℝ, 0 < R → R ≤ R0 → ∀ᶠ N : ℕ in atTop,
      microSubcriticalSupremum α T f χ S (fun N R => indgP T α χ f Φ Λ ξ η g R0 N R) N R ≤
        ENNReal.ofReal (Cp * R ^ (min (η / 2) (min (d - ξ / 2) 1))) := by
    intro R hR hRR
    have hEev := hE.eventually
      (Iio_mem_nhds (Real.rpow_pos_of_pos hR (min (η / 2) (min (d - ξ / 2) 1))))
    filter_upwards [hEev, eventually_ge_atTop 2] with N hEN hN2
    unfold microSubcriticalSupremum
    apply sSup_le
    rintro _ ⟨s, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    have hb := indg_error_bound hbase hαR hχ hN2 (hS N) hshell hKt hK0 hC hα2 hdα hd0 hξ0 hξ2
      hη hc hg hgγ hR01 hR hRR s.2
    have hEle : (C + 1) * ((1 + 2 * g * Real.log N) * (N : ℝ) ^ (-c) +
        K * (N : ℝ) ^ (-(g * (3 - α) - 1))) ≤
        (C + 1) * R ^ (min (η / 2) (min (d - ξ / 2) 1)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (Set.mem_Iio.mp hEN)) (by linarith)
    rw [hCp]
    linarith [hb, hEle]
  refine ⟨fun N R => indgP T α χ f Φ Λ ξ η g R0 N R, ?_, ?_, ?_⟩
  · intro N R hR
    by_cases h : 2 ≤ N ∧ 0 < R ∧ R ≤ R0
    · obtain ⟨hN, hR', hRR⟩ := h
      show SmoothSymmetricCorrection T (S N) (indgP T α χ f Φ Λ ξ η g R0 N R)
      rw [indgP_pos ⟨hN, hR', hRR⟩]
      exact indg_ssc_sum (indgIdx g N R)
        (fun k => indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k))
        (fun k hk => hSSCk N R hN hR' hRR k hk)
    · show SmoothSymmetricCorrection T (S N) (indgP T α χ f Φ Λ ξ η g R0 N R)
      rw [indgP_neg h]
      exact zero_smoothSymmetricCorrection T (S N)
  · intro N R s hR hs
    have hs' : s ∈ profileTimeInterval T :=
      Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
    show MicroIntegrable T f (S N) (indgP T α χ f Φ Λ ξ η g R0 N R) _ s
    by_cases h : 2 ≤ N ∧ 0 < R ∧ R ≤ R0
    · obtain ⟨hN, hR', hRR⟩ := h
      rw [indgP_pos ⟨hN, hR', hRR⟩]
      have hq := (hKt (R / 2 ^ indgIdx g N R) (div_pos hR' (by positivity)) s hs' N).1
      have hM := indg_micro_sum (T := T) (s := s) (f := f) (S := S N) (indgIdx g N R)
        (fun k => indgShell (N := N) T α χ f Φ Λ ξ η (R / 2 ^ k))
        (fun k => shellSymmetrisedKernel α χ (R / 2 ^ k) f)
        (fun r z z' => bKernel (linearisedKernel α f) r z z' -
          bKernel (regularisedLinearisedKernel α χ (R / 2 ^ indgIdx g N R) f) r z z') hs'
        (indg_ae_collisionFree hbase hs' N)
        (fun k hk => (hSSCk N R hN hR' hRR k hk).transport)
        (fun k hk => hMIk N R s hN hR' hRR k hk hs)
        hq
      refine indg_microIntegrable_congr ?_ hM
      intro z z'
      exact (indg_tel_kernel hbase hαR hχ hR' (indgIdx g N R) hs' z z').symm
    · rw [indgP_neg h]
      have hq := (hKt R hR s hs' N).1
      refine ⟨by simp, ?_⟩
      simpa [particleTransportDerivative, derivWithin_const] using hq
  · have hc0 : Tendsto (fun R : ℝ => R ^ (min (η / 2) (min (d - ξ / 2) 1))) (𝓝 0) (𝓝 0) := by
      have := (Real.continuous_rpow_const ha.le).tendsto (0 : ℝ)
      rwa [Real.zero_rpow ha.ne'] at this
    have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (Cp * R ^ (min (η / 2) (min (d - ξ / 2) 1))))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := hc0.const_mul Cp
      rw [mul_zero] at h0
      have h1 : Tendsto (fun R : ℝ => Cp * R ^ (min (η / 2) (min (d - ξ / 2) 1))) (𝓝[>] 0)
          (𝓝 0) := h0.mono_left nhdsWithin_le_nhds
      have h2 := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_zero] at h2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun R => zero_le
    · filter_upwards [Ioo_mem_nhdsGT hR0] with R hR
      exact Filter.limsup_le_of_le (by isBoundedDefault) (hsupR R hR.1 hR.2.le)

end RieszChaos.ProofsB
