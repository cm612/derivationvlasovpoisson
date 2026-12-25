module

public import ChaosF.Section3.Proofs.RbStmts
public import ChaosF.Section3.Proofs.RbInit
public import ChaosF.Section3.Proofs.RegOccupation2
public import ChaosF.Section9.Proofs.WeightedSampling

/-! # Part F, Section 3: one list of visit tests for one dyadic speed (prefix `rch_`)

`rch_list`: from the weighted tubes (`rch_WeightedStmt`, hypothesis `hW`), a family of labels `J`, each
receiving a shell impulse at least `A` on its own interval `[t₁ j, t₂ j]`, is hit by a list of visit tests
whose number is `C L^m k (charge/ε) P^{T_r} / (A min(1,U))`.  The list is the greedy choice of
`S9.weighted_sampling_proof` applied to the weighted sets of the labels of `J`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

/-- **One list for one dyadic speed** (`rch_list`). -/
theorem rch_list (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C K' : ℝ, 0 < C ∧ 0 < K' ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g : ℝ),
      IsLevel N g → cStar ≤ g → ∀ l : ℕ, (2 : ℝ) ^ l * (Uc N r g / 2) ≤ (N : ℝ) ^ 5 →
      ∀ A : ℝ, 0 < A → ∀ (J : Finset (Fin N)) (t₁ t₂ : Fin N → ℝ),
      (∀ j ∈ J, D.kind j = .primary ∧ 0 ≤ t₁ j ∧ t₁ j ≤ t₂ j ∧ t₂ j ≤ t ∧ t₂ j ≤ H.entry D j ∧
        A ≤ H.shellImpulse D ((2 : ℝ) ^ l * (Uc N r g / 2)) (t₁ j) (t₂ j) j) →
      ∃ Lst : Finset VisitTest,
        (Lst.card : ℝ) ≤ C * logScale N ^ m * (D.k * (charge N / D.ε) * sc (Tr r g * eP) N /
          (A * min 1 ((2 : ℝ) ^ l * (Uc N r g / 2)))) ∧
        (∀ τ ∈ Lst, (∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ τ.path = fun u => (z.1 + u • z.2, z.2)) ∧
          0 ≤ τ.start ∧ τ.start + τ.len ≤ 3 * sc eH N ∧
          τ.len = thetaR N r g / max 1 ((2 : ℝ) ^ l * (Uc N r g / 2)) ∧
          τ.B = K' * (thetaR N r g * sc eW N / Jr N r g) ∧ τ.U = (2 : ℝ) ^ l * (Uc N r g / 2)) ∧
        ∀ j ∈ J, ∃ τ ∈ Lst, ∃ u ∈ Icc (t₁ j) (t₂ j), τ.Hit D.φ D.t₀ K' u (D.γ 0 j) := by
  classical
  obtain ⟨mW, hWs⟩ := hW
  obtain ⟨Cws, hCws, hws⟩ := S9.weighted_sampling_proof 1
  refine ⟨mW + 1, fun K CR hK hCR => ?_⟩
  obtain ⟨CW, K', hCW, hK', N₀, hWN⟩ := hWs K CR hK hCR
  refine ⟨2 * Cws * CW, K', mul_pos (mul_pos (by norm_num) hCws) hCW, hK', N₀,
    fun f N hN hN2 D hζD hR H hH n t hP r g hg hcg l hU A hA J t₁ t₂ hJ => ?_⟩
  obtain ⟨n', τ, ω, hτω, hsum, hsh⟩ := hWN f N hN hN2 D hζD hR H hH n t hP r g hg hcg l hU
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 : 1 ≤ logScale N := ro_logScale_ge hN2
  have hLpos : 0 < logScale N := by linarith
  have hω0 : ∀ e, 0 ≤ ω e := fun e => (hτω e).1
  set U : ℝ := (2 : ℝ) ^ l * (Uc N r g / 2) with hUdef
  have hUc : 0 < Uc N r g := rch_sc_pos N hN2 _
  have hUpos : 0 < U := mul_pos (pow_pos two_pos l) (half_pos hUc)
  have hmin : 0 < min 1 U := lt_min one_pos hUpos
  set X : ℝ := D.k * (charge N / D.ε) * sc (Tr r g * eP) N / min 1 U with hXdef
  set Ω : ℝ := CW * logScale N ^ mW * X with hΩdef
  have hCL : 0 < CW * logScale N ^ mW := mul_pos hCW (pow_pos hLpos mW)
  have hΩ0 : 0 ≤ Ω := le_trans (Finset.sum_nonneg fun e _ => hω0 e) hsum
  have hX0 : 0 ≤ X := (mul_nonneg_iff_of_pos_left hCL).1 hΩ0
  have hTgt : D.k * (charge N / D.ε) * sc (Tr r g * eP) N / (A * min 1 U) = X / A := by
    rw [hXdef]; ring
  have hRHS : (2 * Cws * CW) * logScale N ^ (mW + 1) * (X / A) =
      Cws * (2 * (logScale N * Ω / A)) := by
    rw [hΩdef]; ring
  -- monotonicity of the power of N in the bound on the paths
  have hpow : ∀ z : Phase, ‖z‖ ≤ (N : ℝ) ^ mW → ‖z‖ ≤ (N : ℝ) ^ (mW + 1) := fun z hz =>
    le_trans hz (pow_le_pow_right₀ hN1 (Nat.le_succ mW))
  rcases J.eq_empty_or_nonempty with hJe | ⟨j₀, hj₀⟩
  · -- empty family: the empty list
    refine ⟨∅, ?_, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.cast_zero, hTgt]
      have hA' : 0 ≤ X / A := div_nonneg hX0 hA.le
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hLpos.le _)) hA'
    · intro τ hτ; simp at hτ
    · intro j hj; simp [hJe] at hj
  · set 𝒯 : Finset (Finset (Fin n')) := J.image (fun j => Finset.univ.filter
      (fun e => ∃ u ∈ Icc (t₁ j) (t₂ j), (τ e).Hit D.φ D.t₀ K' u (D.γ 0 j))) with h𝒯
    have hJA : ∀ j ∈ J, A ≤ ∑ e ∈ Finset.univ.filter
        (fun e => ∃ u ∈ Icc (t₁ j) (t₂ j), (τ e).Hit D.φ D.t₀ K' u (D.γ 0 j)), ω e := by
      intro j hj
      obtain ⟨hp, h0, h12, h2t, h2e, hAj⟩ := hJ j hj
      exact hAj.trans (hsh j hp (t₁ j) ⟨h0, h12.trans h2t⟩ (t₂ j) ⟨h12, h2t⟩ h2e)
    have hAΩ : A ≤ Ω := by
      have h1 := hJA j₀ hj₀
      have h2 : ∑ e ∈ Finset.univ.filter
          (fun e => ∃ u ∈ Icc (t₁ j₀) (t₂ j₀), (τ e).Hit D.φ D.t₀ K' u (D.γ 0 j₀)), ω e ≤ ∑ e, ω e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hω0 e)
      linarith
    have hcardN : (𝒯.card : ℝ) ≤ (N : ℝ) ^ 1 := by
      have h1 : 𝒯.card ≤ J.card := Finset.card_image_le
      have h2 : J.card ≤ N := by simpa using Finset.card_le_univ J
      rw [pow_one]; exact_mod_cast h1.trans h2
    have hS : ∀ S ∈ 𝒯, A ≤ ∑ e ∈ S, ω e := by
      intro S hS
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hS
      exact hJA j hj
    obtain ⟨Lst', hLc, hcov⟩ := hws N hN2 (Fin n') ω Ω A hω0 hsum hA 𝒯 hcardN hS
    refine ⟨Lst'.image τ, ?_, ?_, ?_⟩
    · rw [hTgt]
      have hc : ((Lst'.image τ).card : ℝ) ≤ Lst'.card := by exact_mod_cast Finset.card_image_le
      have hY : 1 ≤ logScale N * Ω / A := by
        have h1 : 1 ≤ Ω / A := (one_le_div hA).2 hAΩ
        have h2 : logScale N * Ω / A = logScale N * (Ω / A) := by ring
        rw [h2]; nlinarith
      calc ((Lst'.image τ).card : ℝ) ≤ Cws * (logScale N * Ω / A + 1) := hc.trans hLc
        _ ≤ Cws * (2 * (logScale N * Ω / A)) := mul_le_mul_of_nonneg_left (by linarith) hCws.le
        _ = (2 * Cws * CW) * logScale N ^ (mW + 1) * (X / A) := hRHS.symm
    · intro τ' hτ'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hτ'
      obtain ⟨⟨z, hz, hpath⟩, h1, h2, h3, h4, h5⟩ := (hτω e).2
      exact ⟨⟨z, hpow z hz, hpath⟩, h1, h2, h3, h4, h5⟩
    · intro j hj
      obtain ⟨e, heS, heL⟩ := hcov _ (Finset.mem_image_of_mem _ hj)
      obtain ⟨u, hu, hh⟩ := (Finset.mem_filter.1 heS).2
      exact ⟨τ e, Finset.mem_image_of_mem τ heL, u, hu, hh⟩
