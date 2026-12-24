module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Blocks.Bumps.FamilyCount

/-! # Part BE, force split (BS10) and the signed integral split (BS14). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- Pair-sum reindexing: over a finset `B`, the sum over ordered pairs `i ≠ j` of `F i j` is the sum over
`i < j` of `F i j + F j i`. -/
theorem sum_offdiag_pairs {ι : Type*} [LinearOrder ι] (B : Finset ι) (F : ι → ι → ℝ) :
    ∑ i ∈ B, ∑ j ∈ B.filter (fun j => j ≠ i), F i j =
      ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), (F i j + F j i) := by
  simp only [Finset.sum_filter]
  have h1 : ∀ i ∈ B, ∑ j ∈ B, (if j ≠ i then F i j else 0) =
      ∑ j ∈ B, (if i < j then F i j else 0) + ∑ j ∈ B, (if j < i then F i j else 0) := by
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.2 h.le]
  have h2 : ∑ i ∈ B, ∑ j ∈ B, (if j < i then F i j else 0) =
      ∑ i ∈ B, ∑ j ∈ B, (if i < j then F j i else 0) := by
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i hi => by rw [h1 i hi]), Finset.sum_add_distrib, h2,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- (BS10) Force split (pure algebra). -/
theorem force_split (δ σ : ℝ) (Z : Config N) (B : Finset (Fin N)) (A : Fin N → Pos) :
    ∑ i ∈ B, inner ℝ (force δ σ Z i) (A i) =
      ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j),
        inner ℝ (charge N • coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1)) (A i - A j) +
      ∑ i ∈ B, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ B),
        charge N • coreForce (coreRadius δ N) σ ((Z i).1-(Z l).1)) (A i) := by
  set K := coreForce (coreRadius δ N) σ with hK
  set F : Fin N → Fin N → ℝ := fun i j => inner ℝ (charge N • K ((Z i).1-(Z j).1)) (A i) with hF
  have hodd : ∀ i j, F j i = -inner ℝ (charge N • K ((Z i).1-(Z j).1)) (A j) := by
    intro i j
    rw [hF]
    simp only
    rw [← neg_sub (Z i).1 (Z j).1, hK, coreForce_odd, smul_neg, inner_neg_left]
  have hpair : ∀ i j, inner ℝ (charge N • K ((Z i).1-(Z j).1)) (A i - A j) = F i j + F j i := by
    intro i j
    rw [hodd i j, inner_sub_right]
    simp only [hF]; ring
  have hforce : ∀ i ∈ B, inner ℝ (force δ σ Z i) (A i) =
      ∑ j ∈ B.filter (fun j => j ≠ i), F i j + ∑ l ∈ Finset.univ.filter (fun l => l ∉ B), F i l := by
    intro i hi
    have hf : force δ σ Z i = ∑ j ∈ Finset.univ.erase i, charge N • K ((Z i).1-(Z j).1) := by
      simp only [force, CoulombCutoff.particleForce, charge, hK, Finset.smul_sum]
    rw [hf, sum_inner, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => j ∈ B)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact and_comm
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h3; exact ⟨trivial, h3.2⟩
      · intro h3; exact ⟨fun e => h3.2 (e ▸ hi), h3.2⟩
  rw [Finset.sum_congr rfl hforce, Finset.sum_add_distrib, sum_offdiag_pairs B F]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; rw [hpair]
  · apply Finset.sum_congr rfl; intro i _; rw [sum_inner]

/-- (BS14) The signed term and the split of the score-free integral. -/
theorem integral_split (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (A : ℝ → Phase → Pos)
    (hint1 : IntegrableOn (fun u => ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i) (A u (blockPath b u i))) (Icc 0 t))
    (hint2 : IntegrableOn (fun u => ∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1)) (A u (blockPath b u i))) (Icc 0 t))
    (hint3 : IntegrableOn (fun u => ∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
        inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (A u (blockPath b u i) - A u (blockPath b u j))) (Icc 0 t)) :
    ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i) (A u (blockPath b u i)) =
      blockSigned b es t A +
      ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1)) (A u (blockPath b u i)) := by
  have hpt : ∀ u ∈ Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i) (A u (blockPath b u i)) =
      (∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
        inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (A u (blockPath b u i) - A u (blockPath b u j))) +
      ∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1)) (A u (blockPath b u i)) :=
    fun u _ => force_split b.δ b.σ (blockPath b u) (blockActive b es u) (fun i => A u (blockPath b u i))
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_add hint3 hint2]
  rfl

end RepulsiveChaos.BlockTestSplit
