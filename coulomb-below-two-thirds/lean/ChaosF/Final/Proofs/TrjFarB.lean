module

public import ChaosF.Final.Proofs.TrjFarB0
public import ChaosF.Final.Proofs.TrjFarG
public import ChaosF.Final.Proofs.TrjFarD
public import ChaosF.Final.Proofs.TrjFarE
public import ChaosF.Final.Proofs.TrjFarF
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `F3` (fixed-time centred estimate), helper file B: the two inputs of the centred estimate (prefix `trf_`)

Definitions and proved lemmas are in `TrjFarB0`. Here the two remaining theorems, both proved:

* `trf_mean_field` (proved from `TrjFarG`): `‖m(x) - E(x)‖ ≤ C D` (ball integral of `‖z‖⁻²` and bounded density).
* `trf_key`: the probabilistic core, the centred sums `∑_i ‖∑_{j≠i} Φ(Z_i,Z_j)‖ ≤ C N D` with confidence
  `a + 1`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- **Mean field.** The cutoff mean and the self-field differ by `C D` uniformly in `x`, `N ≥ 1`, `t ∈ [0,T]`.
Proof plan: `E - m = ∫ (K - K_D)(x - y) ρ(y) dy`, with `(K - K_D)(z) = 0` for `‖z‖ ≥ D` and
`‖(K - K_D)(z)‖ ≤ D⁻² + ‖z‖⁻²` (`trf_near`); `ρ` is bounded (density bound of `BaseData`) and
`∫_{‖z‖<D} (D⁻² + ‖z‖⁻²) dz ≤ C D` in `ℝ³`. -/
theorem trf_mean_field (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ChaosF.Phase → ℝ,
    BaseData T pad Cf cf f → ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T, ∀ x : ChaosF.Pos,
      ‖trfM f t N x - ChaosF.E f t x‖ ≤ C * trfD N :=
  trf_mean_field_proof T pad Cf cf

/-- **Probabilistic core** (fixed time, centred part). With confidence `a + 1` and constant `C₀`, for all large `N`
and all `t ∈ [0,T]` there is a good set of configurations on which `∑_i ‖∑_{j≠i} Φ(Z_i,Z_j)‖ ≤ C N D`.
Plan: (b) rows and sub-sums by Bernstein (`bernstein_signed_vector`); (c) `trf_colour_identity`
(proved in TrjFarA) reduces to targets `c = true`, sources `c = false`; (d) the degenerate sum of
`G(z',z'') = ∫⟪Φ(z,z'),Φ(z,z'')⟫ dμ(z)` by `pcCg_glz` (indexed kernel); (e) Chernoff for the targets
given the sources; (f) `price_union_colours` and `price_colour_average` over the colourings. -/
theorem trf_key (T pad Cf cf a : ℝ) (ha : 0 < a) : ∃ C₀ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → ChaosF.Phase → ℝ, BaseData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (ChaosF.Config N), ChaosF.SampleGood (a + 1) C₀ (ChaosF.productLaw f t N) G ∧
        ∀ Z ∈ G, ∑ i : Fin N, ‖∑ j ∈ univ.erase i, trfPhi f t N (Z i) (Z j)‖ ≤ C * N * trfD N := by
  obtain ⟨Ck, hCk, hker⟩ := trf_ker T pad Cf cf
  obtain ⟨N₁, hbd⟩ := trf_bundle a Ck ha hCk
  refine ⟨1, 8 * Real.sqrt (trfKb a Ck) + 8, by positivity, N₁, fun f hf N hN hN2 t ht => ?_⟩
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hbd N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht' : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  obtain ⟨hprob, hprodeq⟩ := ChaosF.Tba.tba_markLaw_facts hf.toDensData t ht'
  haveI := hprob
  have hK := hker f hf N hN2 t ht
  have hβ : 0 < 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have := Real.rpow_pos_of_pos hNpos (-(1 / 3 : ℝ)); linarith
  have hv : 0 ≤ Ck * (N : ℝ) ^ (-(5 / 3 : ℝ)) := mul_nonneg hCk.le (Real.rpow_nonneg hNpos.le _)
  have hB : 0 < Ck * (N : ℝ) ^ (-(5 / 3 : ℝ)) := mul_pos hCk (Real.rpow_pos_of_pos hNpos _)
  have hM : 0 < Ck * (N : ℝ) ^ (-(2 : ℝ)) := mul_pos hCk (Real.rpow_pos_of_pos hNpos _)
  have hcol : ∀ c : Fin N → Bool, ∃ Bad : Set (Fin N → ChaosF.Phase), MeasurableSet Bad ∧
      (Measure.pi fun _ : Fin N => ChaosF.markLaw f t) Bad
        ≤ ENNReal.ofReal ((6 * (N : ℝ) + 2) * Real.exp (-((a + 4) * ChaosF.likelihoodScale N))) ∧
      ∀ Z ∉ Bad, ∑ i ∈ univ.filter (fun i => c i = true),
        ‖trfW (trfPhi f t N) (univ.filter (fun j => c j = false)) Z (Z i)‖
          ≤ 2 * (N * Real.sqrt (N * (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ)))
            + 2 * trfThr N (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ))) (Ck * (N : ℝ) ^ (-(2 : ℝ)))
              ((a + 4) * ChaosF.likelihoodScale N))) + (a + 4) * ChaosF.likelihoodScale N := by
    intro c
    have hdisj : Disjoint (univ.filter (fun j => c j = false)) (univ.filter (fun i => c i = true)) := by
      rw [Finset.disjoint_filter]
      intro j _ hj
      simp [hj]
    exact trf_one_colour (ChaosF.markLaw f t) hβ hv hB hM hK _ _ hdisj _ hb1 hb2
  choose Bad hBm hBp hBg using hcol
  have hpε : (0 : ℝ) < Real.exp (-ChaosF.likelihoodScale N) := Real.exp_pos _
  have hp0 : (0 : ℝ) ≤ (6 * (N : ℝ) + 2) * Real.exp (-((a + 4) * ChaosF.likelihoodScale N)) := by
    positivity
  obtain ⟨G, hGm, hGp, hGgood⟩ := price_union_colours (Measure.pi fun _ : Fin N => ChaosF.markLaw f t) N 0
    (fun c _ => Bad c) (fun c _ => hBm c)
    ((6 * (N : ℝ) + 2) * Real.exp (-((a + 4) * ChaosF.likelihoodScale N)))
    (Real.exp (-ChaosF.likelihoodScale N)) hp0 hpε (fun c S _ => hBp c)
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · rw [hprodeq N]
    refine hGp.trans (ENNReal.ofReal_le_ofReal ?_)
    have hinv : (Real.exp (-ChaosF.likelihoodScale N))⁻¹ = Real.exp (ChaosF.likelihoodScale N) := by
      rw [← Real.exp_neg, neg_neg]
    simp only [pow_zero, one_mul, neg_mul]
    rw [div_eq_mul_inv, hinv]
    exact hb6
  · intro Z hZ
    have hcount := hGgood Z hZ
    set Gc := univ.filter (fun c : Fin N → Bool => Z ∈ Bad c) with hGc
    have hGcard : (Gc.card : ℝ) ≤ Real.exp (-ChaosF.likelihoodScale N) * 2 ^ N := by
      have heq : (univ.filter fun c : Fin N → Bool => ∃ S : Finset (Fin N), S.card ≤ 0 ∧ Z ∈ Bad c) = Gc := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hGc]
        constructor
        · rintro ⟨S, _, h⟩
          exact h
        · intro h
          exact ⟨∅, by simp, h⟩
      rw [heq] at hcount
      exact hcount.le
    have hs0 : 0 ≤ (a + 4) * ChaosF.likelihoodScale N := by linarith
    have hLnn : 0 ≤ 2 * (N * Real.sqrt (N * (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ)))
            + 2 * trfThr N (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ))) (Ck * (N : ℝ) ^ (-(2 : ℝ)))
              ((a + 4) * ChaosF.likelihoodScale N))) + (a + 4) * ChaosF.likelihoodScale N := by
      have : (0 : ℝ) ≤ N := by positivity
      have := Real.sqrt_nonneg (N * (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ)))
            + 2 * trfThr N (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ))) (Ck * (N : ℝ) ^ (-(2 : ℝ)))
              ((a + 4) * ChaosF.likelihoodScale N))
      positivity
    have hPnn : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 3 : ℝ)))) := by positivity
    have havg := trf_avg (fun i j => trfPhi f t N (Z i) (Z j))
      (fun c => ∑ i ∈ univ.filter (fun i => c i = true),
        ‖trfW (trfPhi f t N) (univ.filter (fun j => c j = false)) Z (Z i)‖)
      (fun c => rfl) Gc _ _ _ hLnn hPnn hpε hGcard
      (fun c hc => hBg c Z (fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
      (fun c => trf_row_le (fun i j => trfPhi f t N (Z i) (Z j)) hβ.le
        (fun i j => hK.cap (Z i) (Z j)) _ _)
    have hND : (N : ℝ) * trfD N = (N : ℝ) ^ (2 / 3 : ℝ) := by
      have h := Real.rpow_add hNpos 1 (-(1 / 3 : ℝ))
      rw [Real.rpow_one] at h
      unfold trfD
      rw [show (2 / 3 : ℝ) = 1 + -(1 / 3) by norm_num, h]
    have hLb := hb3
    rw [show 2 * (N : ℝ) * Real.sqrt ((N : ℝ) * (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ)))
      + 2 * trfThr N (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ))) (Ck * (N : ℝ) ^ (-(2 : ℝ)))
        ((a + 4) * ChaosF.likelihoodScale N)) = 2 * ((N : ℝ) * Real.sqrt ((N : ℝ) * (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ)))
      + 2 * trfThr N (Ck * (N : ℝ) ^ (-(5 / 3 : ℝ))) (Ck * (N : ℝ) ^ (-(2 : ℝ)))
        ((a + 4) * ChaosF.likelihoodScale N))) by ring] at hLb
    have hεP : Real.exp (-ChaosF.likelihoodScale N) * ((N : ℝ) * ((N : ℝ) * (2 * (N : ℝ) ^ (-(1 / 3 : ℝ)))))
        ≤ (N : ℝ) ^ (2 / 3 : ℝ) := le_trans hb5 hb7
    rw [show (8 * Real.sqrt (trfKb a Ck) + 8) * (N : ℝ) * trfD N
      = (8 * Real.sqrt (trfKb a Ck) + 8) * ((N : ℝ) * trfD N) by ring, hND]
    refine havg.trans ?_
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    nlinarith [hLb, hb4, hεP, h4]

end ChaosF.Proofs
