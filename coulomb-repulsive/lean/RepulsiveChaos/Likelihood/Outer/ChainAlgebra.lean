module

public import RepulsiveChaos.Likelihood.Outer.Defs

/-! A05: finite-index chain rule assembly. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The sum of the off-diagonal force rows is exactly the force discrepancy. -/
theorem outer_forceRow_sum {N : ℕ} (hN : 2 ≤ N) (δ σ : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (i : Fin N) :
    (∑ k ∈ Finset.univ.filter (fun k => k ≠ i), forceRow δ σ f t Z i k) =
      force δ σ Z i - E f t (Z i).1 := by
  classical
  have hfilter : Finset.univ.filter (fun k : Fin N => k ≠ i) = Finset.univ.erase i := by
    ext k
    simp
  rw [hfilter]
  have hne : ∀ k ∈ Finset.univ.erase i, i ≠ k := fun k hk =>
    Ne.symm (Finset.mem_erase.mp hk).1
  have hq : (∑ k ∈ Finset.univ.erase i, forceRow δ σ f t Z i k) =
      ∑ k ∈ Finset.univ.erase i, (charge N • coreForce (coreRadius δ N) σ ((Z i).1-(Z k).1) -
        ((N:ℝ)-1)⁻¹ • E f t (Z i).1) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [forceRow,hne k hk]
  rw [hq,Finset.sum_sub_distrib,← Finset.smul_sum,Finset.sum_const]
  have hn : (N:ℝ)-1 ≠ 0 := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcount : ((Finset.univ.erase i).card : ℝ) = (N:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega)]
    norm_num
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hcount,mul_inv_cancel₀ hn,one_smul]
  rfl

/-- An arbitrary ordered pair kernel is the sum of the two orientations of
the upper triangular pair sum. No symmetry hypothesis is needed. -/
theorem outer_ordered_sum {N : ℕ} (H : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), H i j) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (H i j + H j i) := by
  classical
  have hsplit (i : Fin N) : Finset.univ.filter (fun j : Fin N => j ≠ i) =
      Finset.Ioi i ∪ Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_Ioi,Finset.mem_Iio]
    exact ⟨fun h => (lt_or_gt_of_ne h).elim Or.inr Or.inl,
      fun h => h.elim (fun h => Ne.symm h.ne) (fun h => h.ne)⟩
  have hdis (i : Fin N) : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)
  have hswap : (∑ i, ∑ j ∈ Finset.Iio i, H i j) = ∑ i, ∑ j ∈ Finset.Ioi i, H j i := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j)]
    intro i j; simp
  have hfil (i : Fin N) : Finset.univ.filter (fun j : Fin N => i < j) = Finset.Ioi i := by
    ext j; simp
  simp_rw [hsplit,Finset.sum_union (hdis _),Finset.sum_add_distrib,hswap,hfil]

/-- The two actual-path corrections in each unordered pair give the full
ordered triple force expression. -/
theorem outer_chain_correction {N : ℕ} (hN : 2 ≤ N) (χ : ℝ → ℝ)
    (δ σ : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (Z : Config N) :
    let G := middleGrad χ δ σ N f φ t
    let Δ := fun i : Fin N => force δ σ Z i - E f t (Z i).1
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (inner ℝ (G (Z i) (Z j)) (Δ i) + inner ℝ (G (Z j) (Z i)) (Δ j))) =
      tripleForceError χ δ σ f φ t Z := by
  dsimp only
  rw [← outer_ordered_sum]
  unfold tripleForceError
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← inner_sum]
  rw [outer_forceRow_sum hN]

/-- From the ordered-pair differential identity to the frozen full chain
rule, using only finite sums. -/
theorem outer_actual_chain_assemble {N : ℕ} (hN : 2 ≤ N) (χ : ℝ → ℝ)
    (δ σ t : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (Z : Config N)
    (hderiv : ∀ i j : Fin N, i < j →
      let K := middleForce χ δ σ N
      let z := particleFlow δ σ t Z
      let G := middleGrad χ δ σ N f φ t
      let Δ := fun i : Fin N => force δ σ z i - E f t (z i).1
      HasDerivAt (fun u => primitiveP f φ K N (avgTau δ N) u
        (particleFlow δ σ u Z i) (particleFlow δ σ u Z j))
        (-charge N*centredScore f K t (z i) (z j) +
          primitiveB f φ K N (avgTau δ N) t (z i) (z j) +
          (inner ℝ (G (z i) (z j)) (Δ i) + inner ℝ (G (z j) (z i)) (Δ j))) t) :
    let K := middleForce χ δ σ N
    let Zt := particleFlow δ σ t Z
    HasDerivAt (fun u => pairSum Finset.univ
        (primitiveP f φ K N (avgTau δ N) u) (particleFlow δ σ u Z))
      (-scoreSum f K t Zt +
        pairSum Finset.univ (primitiveB f φ K N (avgTau δ N) t) Zt +
        tripleForceError χ δ σ f φ t Zt) t := by
  dsimp only
  let K := middleForce χ δ σ N
  let z := particleFlow δ σ t Z
  let G := middleGrad χ δ σ N f φ t
  let Δ := fun i : Fin N => force δ σ z i - E f t (z i).1
  let Q := fun i j : Fin N => -charge N*centredScore f K t (z i) (z j) +
          primitiveB f φ K N (avgTau δ N) t (z i) (z j) +
          (inner ℝ (G (z i) (z j)) (Δ i) + inner ℝ (G (z j) (z i)) (Δ j))
  have h : HasDerivAt (fun u => ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i<j),
      primitiveP f φ K N (avgTau δ N) u (particleFlow δ σ u Z i) (particleFlow δ σ u Z j))
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i<j), Q i j) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    exact hderiv i j (Finset.mem_filter.mp hj).2
  convert h using 1
  · rfl
  · unfold Q
    simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    have hc := outer_chain_correction hN χ δ σ f φ t z
    dsimp only at hc
    simp only [Finset.sum_add_distrib] at hc
    change (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i<j), inner ℝ (G (z i) (z j)) (Δ i)) +
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i<j), inner ℝ (G (z j) (z i)) (Δ j)) =
        tripleForceError χ δ σ f φ t z at hc
    rw [← hc]
    unfold scoreSum pairSum
    dsimp only [K,z,G,Δ]
    ring

end RepulsiveChaos
