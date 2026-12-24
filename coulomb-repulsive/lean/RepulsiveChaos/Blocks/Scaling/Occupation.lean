module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Blocks.Entries.Extend
public import RepulsiveChaos.Stress.Rest.Growing.Defs

@[expose] public section
namespace RepulsiveChaos

open Set

lemma rs_core_nonneg (δ : ℝ) (N : ℕ) : 0 ≤ coreRadius δ N := by
  unfold coreRadius
  exact Real.rpow_nonneg (Nat.cast_nonneg N) _

lemma rs_bump_nonneg (δ : ℝ) (N : ℕ) : 0 ≤ bumpW δ N := by
  unfold bumpW
  exact Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- (RS6) Selected set and growing list: given the active-set function of a valid trace, a final set `F ⊇ blockActive b es u` (`u ≤ t`) of cardinality `n ≤ k` and an embedding `e : Fin n ≃ F`,
`m u := univ.filter (fun i => cast (e i) ∈ blockActive b es (core u/W))` is a `GrowingList p` (monotone by `blockActive_monotone_measurable`; measurability of `{u | i ∈ m u}` is a preimage of an up-set under `u ↦ core u/W`). -/
theorem growing_list_of_trace {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : PrefixTrace b es) (p : StressParams) (hp : p.N = N) (n : ℕ)
    (emb : Fin n → Fin p.N) :
    GrowingList p (fun u => Finset.univ.filter (fun i : Fin n => Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*u/bumpW b.δ N))) := by
  obtain ⟨hmeas, hmono⟩ := blockActive_monotone_measurable b es hes
  have hc : 0 ≤ coreRadius b.δ N := rs_core_nonneg b.δ N
  have hW : 0 ≤ bumpW b.δ N := rs_bump_nonneg b.δ N
  constructor
  · intro s t _ _ hst i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    apply hmono _ _ _ hi
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst hc) hW
  · intro i
    have hφ : Measurable (fun t : ℝ => coreRadius b.δ N*t/bumpW b.δ N) :=
      (measurable_id.const_mul _).div_const _
    have hset : {t : ℝ | t ∈ Icc 0 p.T ∧ i ∈ (Finset.univ.filter (fun i : Fin n =>
        Fin.cast hp (emb i) ∈ blockActive b es (coreRadius b.δ N*t/bumpW b.δ N)))}
        = Icc 0 p.T ∩ (fun t : ℝ => coreRadius b.δ N*t/bumpW b.δ N) ⁻¹' {u | Fin.cast hp (emb i) ∈ blockActive b es u} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff, mem_preimage, mem_setOf_eq]
    rw [hset]
    exact measurableSet_Icc.inter ((hmeas _).preimage hφ)

/-- (RS7) Exterior occupation: `ExteriorOccupation p a full Cocc` follows from `RegularOccupation b es t Cocc` since `labels outside the final set ⊆ labels outside blockActive u` for `u ≤ t`
(`localCountM full.paths 1 τ (embed i) - localCountM a 1 τ i` is the sum over `j ∉ range embed` of `(1+‖x_ij‖/core)⁻³` at the scaled time `τ`; the summand is nonnegative so the sum over the smaller index set is bounded by the sum over `j ∉ blockActive b es u`, with `x = x_i(u)`). -/
theorem exterior_occupation_of_regular {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t Cocc : ℝ) (hocc : RegularOccupation b es t Cocc)
    (F : Finset (Fin N)) (hF : ∀ u ∈ Icc 0 t, blockActive b es u ⊆ F) (u : ℝ) (hu : u ∈ Icc 0 t) (i : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j => j ∉ F ∧ j ≠ i),
      (1+‖(blockPath b u i).1-(blockPath b u j).1‖/coreRadius b.δ N)⁻¹^3) ≤ Cocc*(logScale N)^4 := by
  have hc : 0 ≤ coreRadius b.δ N := rs_core_nonneg b.δ N
  have hnn : ∀ j : Fin N, 0 ≤ (1+‖(blockPath b u i).1-(blockPath b u j).1‖/coreRadius b.δ N)⁻¹^3 := by
    intro j
    apply pow_nonneg
    apply inv_nonneg.mpr
    have := div_nonneg (norm_nonneg ((blockPath b u i).1-(blockPath b u j).1)) hc
    linarith
  have hsub : Finset.univ.filter (fun j => j ∉ F ∧ j ≠ i) ⊆
      Finset.univ.filter (fun j => j ∉ blockActive b es u) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun hA => hj.1 (hF u hu hA)
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j))
    (hocc u hu ((blockPath b u i).1))

end RepulsiveChaos
