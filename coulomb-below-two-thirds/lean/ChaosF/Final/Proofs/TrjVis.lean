module

public import ChaosF.Final.Proofs.TrjVisit
public import ChaosF.Section4.Proofs.PartitionLengths

/-! # Part F, `trj_small`: the visit family as a `Tested` family (brief item (3)(e); prefix `trj_`)

`trj_visit_tested`: `trj_visits` (one start time per inner step, `Z (startOf j)` in a set of
probability `1 - e^{-a p}`) packaged as `Tested`, with the polynomially many start times
`startOf (innerLen) j`, `j < nSteps (innerLen) T`, as the test times. The conclusion is stated for
the steps `[startOf j, endOf te j]` of the observation time `te`; it follows from the visit property
on the canonical step `[startOf j, min ((j+1) l) T]`, which contains them. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

theorem trj_visit_tested (T pad Cf cf a : ℝ) (ha : 0 < a) (hT : 0 < T) :
    ∃ Cv : ℝ, 0 < Cv ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a 2 fun Z te => ∀ j < nSteps (innerLen T N) te, ∀ α : ℕ, E.ε N * 2 ^ α ≤ scH N →
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Cv * ((N : ℝ) ^ 2 * scH N * (E.ε N * 2 ^ α) ^ 2 + likelihoodScale N) ∧
          ∀ i i' : Fin N, i ≠ i' →
            (∃ u ∈ Icc (startOf (innerLen T N) j) (endOf (innerLen T N) te j),
              ‖(E.φ u (startOf (innerLen T N) j) (Z (startOf (innerLen T N) j) i)).1 -
                (E.φ u (startOf (innerLen T N) j) (Z (startOf (innerLen T N) j) i')).1‖ ≤ 2 * (E.ε N * 2 ^ α)) →
            i ∈ O ∨ i' ∈ O := by
  obtain ⟨Cv, hCv, N₁, hvis⟩ := trj_visits T pad Cf cf a ha
  obtain ⟨N₂, hN₂⟩ := partition_lengths_proof T hT
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (2 * T + 1)
  refine ⟨Cv, hCv, max (max N₁ N₂) N₃, fun E hE hET N hN hN2 => ?_⟩
  obtain ⟨-, -, -, -, -, hlen, -, -, -⟩ := hN₂ N (by omega)
  have hN3 : 2 * T + 1 ≤ (N : ℝ) := by
    have : (N₃ : ℝ) ≤ N := by exact_mod_cast (le_trans (le_max_right _ _) hN)
    linarith [hN₃]
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  have hlpos : 0 < innerLen T N := lt_of_lt_of_le (by unfold scH powScale; positivity) hlen.1
  -- `N^{-1} ≤ scH N`, hence `1 ≤ N * scH N`
  have hscH1 : (N : ℝ) ^ (-1 : ℝ) ≤ scH N := by
    unfold scH powScale
    apply Real.rpow_le_rpow_of_exponent_le hx1
    unfold eta; norm_num
  have hNs : 1 ≤ (N : ℝ) * scH N := by
    have h1 : (N : ℝ) ^ (-1 : ℝ) * N = 1 := by
      rw [Real.rpow_neg_one]; field_simp
    nlinarith [hscH1]
  have hl2 : 1 ≤ 2 * (N : ℝ) * innerLen T N := by nlinarith [hlen.1]
  -- the number of inner steps before `T`
  have hjl : ∀ j : ℕ, j < nSteps (innerLen T N) T → (j : ℝ) * innerLen T N < T := by
    intro j hj
    have h := (Nat.lt_ceil).1 hj
    unfold nSteps at hj
    rw [lt_div_iff₀ hlpos] at h
    exact h
  have hjte : ∀ (te : ℝ) (j : ℕ), j < nSteps (innerLen T N) te → (j : ℝ) * innerLen T N < te := by
    intro te j hj
    have h := (Nat.lt_ceil).1 hj
    rw [lt_div_iff₀ hlpos] at h
    exact h
  have hnle : ∀ te : ℝ, te ≤ T → nSteps (innerLen T N) te ≤ nSteps (innerLen T N) T := by
    intro te hte
    unfold nSteps
    exact Nat.ceil_mono (by gcongr)
  have hMcard : ((nSteps (innerLen T N) T : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : ((nSteps (innerLen T N) T : ℕ) : ℝ) < T / innerLen T N + 1 := by
      unfold nSteps
      exact Nat.ceil_lt_add_one (div_nonneg hT.le hlpos.le)
    have h2 : T / innerLen T N ≤ 2 * (N : ℝ) * T := by
      rw [div_le_iff₀ hlpos]
      nlinarith
    nlinarith
  -- the family of the visit sets, one for each inner step
  have hG : ∀ j : ℕ, ∃ G : Set (Config N), j < nSteps (innerLen T N) T →
      SampleGood a 1 (productLaw E.f (startOf (innerLen T N) j) N) G ∧
      ∀ W ∈ G, ∀ α : ℕ, E.ε N * 2 ^ α ≤ scH N →
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Cv * ((N : ℝ) ^ 2 * scH N * (E.ε N * 2 ^ α) ^ 2 + likelihoodScale N) ∧
          ∀ i i' : Fin N, i ≠ i' →
            (∃ u ∈ Icc (startOf (innerLen T N) j) (min (((j : ℝ) + 1) * innerLen T N) T),
              ‖(E.φ u (startOf (innerLen T N) j) (W i)).1 - (E.φ u (startOf (innerLen T N) j) (W i')).1‖ ≤
                2 * (E.ε N * 2 ^ α)) → i ∈ O ∨ i' ∈ O := by
    intro j
    by_cases hj : j < nSteps (innerLen T N) T
    · have hjT := hjl j hj
      have hI : (ChaosF.Step.mk (startOf (innerLen T N) j) (min (((j : ℝ) + 1) * innerLen T N) T)
          (scH N) (scd N) ∅ 0 : ChaosF.Step N).InTime T := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold startOf; exact mul_nonneg (Nat.cast_nonneg j) hlpos.le
        · unfold startOf
          exact le_min (mul_le_mul_of_nonneg_right (by linarith) hlpos.le) hjT.le
        · exact min_le_right _ _
        · unfold startOf
          have := min_le_left (((j : ℝ) + 1) * innerLen T N) T
          nlinarith [hlen.2]
      obtain ⟨G, hGs, hGW⟩ := hvis E hE hET N (by omega) hN2 _ rfl hI false
      exact ⟨G, fun _ => ⟨hGs, hGW⟩⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose G hG using hG
  have hfl : ∀ j : ℕ, ⌊startOf (innerLen T N) j / innerLen T N⌋₊ = j := by
    intro j
    unfold startOf
    rw [mul_div_cancel_right₀ _ hlpos.ne']
    exact Nat.floor_natCast j
  refine ⟨(Finset.range (nSteps (innerLen T N) T)).image (fun j => startOf (innerLen T N) j),
    fun s => G ⌊s / innerLen T N⌋₊, ?_, ?_, ?_⟩
  · have h1 := Finset.card_image_le (s := Finset.range (nSteps (innerLen T N) T))
      (f := fun j => startOf (innerLen T N) j)
    rw [Finset.card_range] at h1
    have h2 : (((Finset.range (nSteps (innerLen T N) T)).image
        (fun j => startOf (innerLen T N) j)).card : ℝ) ≤ ((nSteps (innerLen T N) T : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : ((nSteps (innerLen T N) T : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := hMcard
    exact h2.trans h3
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
    have hjT := hjl j (Finset.mem_range.1 hj)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold startOf; exact mul_nonneg (Nat.cast_nonneg j) hlpos.le
    · rw [hET]; exact hjT.le
    · show SampleGood a 1 (productLaw E.f (startOf (innerLen T N) j) N)
        (G ⌊startOf (innerLen T N) j / innerLen T N⌋₊)
      rw [hfl j]
      exact (hG j (Finset.mem_range.1 hj)).1
  · intro te hte Z _ hpass j hj α hα
    have hteT : te ≤ T := by
      obtain ⟨k, hk⟩ := hte
      have h1 : te ≤ E.T := by rw [hk]; exact min_le_left _ _
      rw [hET] at h1
      exact h1
    have hjT : j < nSteps (innerLen T N) T := lt_of_lt_of_le hj (hnle te hteT)
    have hmem : startOf (innerLen T N) j ∈ (Finset.range (nSteps (innerLen T N) T)).image
        (fun j => startOf (innerLen T N) j) :=
      Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjT, rfl⟩
    have hle : startOf (innerLen T N) j ≤ te := (hjte te j hj).le
    have hZ0 := hpass _ hmem hle
    have hZ : Z (startOf (innerLen T N) j) ∈ G j := by
      have h' : Z (startOf (innerLen T N) j) ∈
          G ⌊startOf (innerLen T N) j / innerLen T N⌋₊ := hZ0
      rw [hfl j] at h'
      exact h'
    obtain ⟨O, hO, hOP⟩ := (hG j hjT).2 (Z (startOf (innerLen T N) j)) hZ α hα
    refine ⟨O, hO, fun i i' hne hp => hOP i i' hne ?_⟩
    obtain ⟨u, hu, hd⟩ := hp
    refine ⟨u, ⟨hu.1, hu.2.trans ?_⟩, hd⟩
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans hteT)

end ChaosF.Proofs
