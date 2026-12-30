module

public import RieszChaos.ProofsB.InfoGram.ShortBlocks

/-! # Increasing observation counts and increasing active dyadic scales -/

@[expose] public section
namespace RieszChaos

/-- Choose the observations and their active scales jointly, so no block
of the smooth datum is assigned two different amplitudes. -/
theorem infoGram_short_block_subsequence (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (hu : ShortScaleUnbounded t) (ε D T : ℝ) (hε : 0 < ε)
    (hε' : ε ≤ (1:ℝ)/10000) (hD : 0 ≤ D) (hT : 0 < T) :
    ∃ s j : ℕ → ℕ, StrictMono s ∧ StrictMono j ∧ ∀ k : ℕ, 2 ≤ s k ∧
      let m := (2^(j k):ℕ)
      t (s k) ∈ fixedTimeInterval T ∧ (m:ℝ) ≤ (s k:ℝ)^((1:ℝ)/10000) ∧
      (s k:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-(D+(k:ℝ)+1)) ∧
      ((Real.log m)^2)⁻¹ ≤ t (s k) ∧ ((k:ℝ)+1)^2 ≤ t (s k)*Real.log m := by
  let step (k : ℕ) (q : ℕ × ℕ) := infoGram_short_block_next t ht hu ε D T hε hε' hD hT k q.2 (q.1+1)
  let pair (k : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
    (Classical.choose (step k q),Classical.choose (Classical.choose_spec (step k q)))
  have hpair (k : ℕ) (q : ℕ × ℕ) := Classical.choose_spec (Classical.choose_spec (step k q))
  let xs : ℕ → ℕ × ℕ := fun k => Nat.rec (pair 0 (0,0)) (fun r prev => pair (r+1) prev) k
  refine ⟨fun k=> (xs k).1,fun k=> (xs k).2,?_ ,?_ ,?_⟩
  · exact strictMono_nat_of_lt_succ fun k => (hpair (k+1) (xs k)).1
  · exact strictMono_nat_of_lt_succ fun k => (hpair (k+1) (xs k)).2.1
  · intro k
    cases k with
    | zero => exact (hpair 0 (0,0)).2.2
    | succ n => exact (hpair (n+1) (xs n)).2.2

end RieszChaos
