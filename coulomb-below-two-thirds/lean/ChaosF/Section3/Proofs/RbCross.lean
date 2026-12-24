module

public import ChaosF.Section3.MixedDefs
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: a counting lemma and the first crossing times of `reach_bound` (prefix `rch_`)

`rch_count`: a set of labels which is covered by pairwise disjoint groups of size at most `m₀`, where every
group has a member of weight at least `D`, has at most `m₀ Σ w / D` labels.  It is used for the medium and
the primary labels of `reach_bound`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Finset

variable {N : ℕ}

/-- The counting lemma: `|S| · D ≤ m₀ · Σ_j w j` when `S` is covered by disjoint groups of size at most `m₀`
each containing a label of weight at least `D ≥ 0`, and `w ≥ 0`. -/
theorem rch_count (G : Finset (Finset (Fin N))) (m₀ : ℕ) (hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hcard : ∀ g ∈ G, g.card ≤ m₀) (S : Finset (Fin N)) (hS : ∀ j ∈ S, ∃ g ∈ G, j ∈ g)
    (w : Fin N → ℝ) (hw0 : ∀ j, 0 ≤ w j) (D : ℝ) (hD : 0 ≤ D) (hw : ∀ g ∈ G, ∃ j ∈ g, D ≤ w j) :
    (S.card : ℝ) * D ≤ m₀ * ∑ j, w j := by
  classical
  -- the groups meeting `S` cover it, so `|S| ≤ m₀ |G|`
  have hSsub : S ⊆ G.biUnion id := by
    intro j hj
    obtain ⟨g, hg, hjg⟩ := hS j hj
    exact mem_biUnion.2 ⟨g, hg, hjg⟩
  have hcardS : (S.card : ℝ) ≤ m₀ * (G.card : ℝ) := by
    have h1 : S.card ≤ (G.biUnion id).card := card_le_card hSsub
    have h2 : (G.biUnion id).card ≤ ∑ g ∈ G, g.card := card_biUnion_le
    have h3 : ∑ g ∈ G, g.card ≤ ∑ _g ∈ G, m₀ := sum_le_sum fun g hg => hcard g hg
    simp only [sum_const, smul_eq_mul, mul_comm] at h3
    exact_mod_cast (h1.trans (h2.trans h3))
  -- one chosen label per group, and the chosen labels are distinct
  choose f hf using fun g : {x // x ∈ G} => hw g.1 g.2
  have hinj : Function.Injective f := by
    intro g g' heq
    by_contra hne
    have hne' : g.1 ≠ g'.1 := fun h => hne (Subtype.ext h)
    have hdis : Disjoint g.1 g'.1 := hdisj g.2 g'.2 hne'
    have hm' : f g ∈ g'.1 := by rw [heq]; exact (hf g').1
    exact Finset.disjoint_left.1 hdis (hf g).1 hm'
  have hsum1 : (G.card : ℝ) * D ≤ ∑ j ∈ (univ : Finset {x // x ∈ G}).image f, w j := by
    rw [sum_image (fun a _ b _ h => hinj h)]
    have : ∑ _g : {x // x ∈ G}, D ≤ ∑ g : {x // x ∈ G}, w (f g) :=
      sum_le_sum fun g _ => (hf g).2
    simpa [sum_const, nsmul_eq_mul, mul_comm, Fintype.card_coe] using this
  have hsum2 : ∑ j ∈ (univ : Finset {x // x ∈ G}).image f, w j ≤ ∑ j, w j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hw0 j
  have hm : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  calc (S.card : ℝ) * D ≤ (m₀ * (G.card : ℝ)) * D := mul_le_mul_of_nonneg_right hcardS hD
    _ = m₀ * ((G.card : ℝ) * D) := by ring
    _ ≤ m₀ * ∑ j ∈ (univ : Finset {x // x ∈ G}).image f, w j := mul_le_mul_of_nonneg_left hsum1 hm
    _ ≤ m₀ * ∑ j, w j := mul_le_mul_of_nonneg_left hsum2 hm

section Crossing

variable {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- `𝒜_j` is the finite maximum of `A` over the group of `j`. -/
lemma rch_Amax_eq (D : Block N) (H : Entries N) (j : Fin N) (v : ℝ) :
    H.Amax D v j = (D.grp j).sup' ⟨j, grp_self D j⟩ (fun i => H.A D v i) :=
  (Finset.sup'_eq_csSup_image _ _ _).symm

/-- `v ↦ 𝒜_j(v)` is continuous on `[0, t_f]`. -/
lemma rch_Amax_contOn (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) :
    ContinuousOn (fun v => H.Amax D v j) (Icc 0 D.tf) := by
  have h : (fun v => H.Amax D v j) = fun v => (D.grp j).sup' ⟨j, grp_self D j⟩ (fun i => H.A D v i) :=
    funext fun v => rch_Amax_eq D H j v
  rw [h]
  exact ContinuousOn.finset_sup'_apply _ fun i _ => A_contOn D hD hN H hrange i

/-- The first crossing time of the level `x₀` by `𝒜_j` on `[0, t]`, and `t + 1` if there is none. -/
noncomputable def rch_cr (D : Block N) (H : Entries N) (t x₀ : ℝ) (j : Fin N) : ℝ := by
  classical
  exact if ∃ v ∈ Icc 0 t, x₀ ≤ H.Amax D v j then sInf {v | v ∈ Icc 0 t ∧ x₀ ≤ H.Amax D v j} else t + 1

/-- At the crossing time, `𝒜_j` has reached the level, when the level is reached on `[0, t]`. -/
lemma rch_cr_spec (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (t x₀ : ℝ) (ht : 0 ≤ t) (htf : t ≤ D.tf) (j : Fin N)
    (hx : ∃ v ∈ Icc 0 t, x₀ ≤ H.Amax D v j) :
    rch_cr D H t x₀ j ∈ Icc 0 t ∧ x₀ ≤ H.Amax D (rch_cr D H t x₀ j) j := by
  have hsub : Icc 0 t ⊆ Icc 0 D.tf := Icc_subset_Icc le_rfl htf
  have hc : IsClosed ({v | v ∈ Icc 0 t ∧ x₀ ≤ H.Amax D v j}) := by
    have e : {v | v ∈ Icc 0 t ∧ x₀ ≤ H.Amax D v j} = Icc 0 t ∩ (fun v => H.Amax D v j) ⁻¹' Ici x₀ := by
      ext v; simp [and_comm]
    rw [e]
    exact ((rch_Amax_contOn D hD hN H hrange j).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨v₀, hv₀, hv₀'⟩ := hx
  have hne : ({v | v ∈ Icc 0 t ∧ x₀ ≤ H.Amax D v j}).Nonempty := ⟨v₀, hv₀, hv₀'⟩
  have hmem := hc.csInf_mem hne ⟨0, fun v hv => hv.1.1⟩
  have hdef : rch_cr D H t x₀ j = sInf {v | v ∈ Icc 0 t ∧ x₀ ≤ H.Amax D v j} := by
    unfold rch_cr
    rw [if_pos ⟨v₀, hv₀, hv₀'⟩]
  rw [hdef]
  exact hmem

/-- Before the crossing time, `𝒜_j` is below the level. -/
lemma rch_cr_below (D : Block N) (H : Entries N) (t x₀ : ℝ) (j : Fin N) {v : ℝ} (hv : v ∈ Icc 0 t)
    (hlt : v < rch_cr D H t x₀ j) : H.Amax D v j < x₀ := by
  by_contra hge
  push_neg at hge
  have hex : ∃ v ∈ Icc 0 t, x₀ ≤ H.Amax D v j := ⟨v, hv, hge⟩
  have hdef : rch_cr D H t x₀ j = sInf {v | v ∈ Icc 0 t ∧ x₀ ≤ H.Amax D v j} := by
    unfold rch_cr
    rw [if_pos hex]
  have hbdd : BddBelow {v | v ∈ Icc 0 t ∧ x₀ ≤ H.Amax D v j} := ⟨0, fun w hw => hw.1.1⟩
  have hle : rch_cr D H t x₀ j ≤ v := by
    rw [hdef]
    exact csInf_le hbdd ⟨hv, hge⟩
  exact absurd hlt (not_lt.2 hle)

/-- The position error of a primary label before its entry, from the shift bound: with `𝒜_j ≤ D_x`,
`‖γ_u j − γ̄_u j‖ ≤ 5 Hs (d₀ + D_x)`. -/
lemma rch_shift {C c : ℝ} {m : ℕ} (D : Block N) (hD : D.Physical T pad f) (H : Entries N)
    (hR : H.RegularBounds D f C c m) (u : ℝ) (hu : u ∈ Icc 0 D.tf) (j : Fin N) (hje : u ≤ H.entry D j)
    (hkind : D.kind j = .primary) (x : ℝ) (hA : H.Amax D u j ≤ sc (eD x) N) :
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 5 * sc eH N * (sc ed0 N + sc (eD x) N) := by
  have hns : D.kind j ≠ .secondary := by rw [hkind]; decide
  have h1 := hR.shift u hu j hje hns
  have hd : D.δ₀ j = sc ed0 N := by simp [Block.δ₀, hkind]
  rw [hd] at h1
  have hpos : (0 : ℝ) ≤ 5 * sc eH N := by
    unfold sc
    positivity
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hpos)

end Crossing

end ChaosF.Proofs
