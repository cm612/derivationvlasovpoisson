module

public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: closedness of the velocity, encounter and impulse causes (FILE 3, part 1)

On `[0, tf]`, with `tf < pad` (so that `t₀ + u` lies in the padded window of the reference flow), the reference
velocity `u ↦ bar u j` is continuous; the sets `{u | VelRule}`, `{u | EncRule B}`, `{u | ImpRule}` are closed. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open scoped ENNReal

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma phys_vel (D : Block N) (hD : D.Physical T pad f) (i : Fin N) :
    ContinuousOn (fun u => (D.γ u i).2) (Icc 0 D.tf) :=
  fun t ht => (hD.system.velocity i (Finset.mem_univ _) t ht).continuousWithinAt

lemma bar_contOn (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (j : Fin N) :
    ContinuousOn (fun u => D.bar u j) (Icc 0 D.tf) := by
  have htf : 0 ≤ D.tf := hD.range.1
  have hpos : 0 < pad := lt_of_le_of_lt htf hpad
  have hJ := hD.flow.joint_continuous
  have hc : ContinuousOn (fun u : ℝ => (D.t₀ + u, (D.t₀, D.γ 0 j))) (Icc 0 D.tf) :=
    (continuousOn_const.add continuousOn_id).prodMk (continuousOn_const.prodMk continuousOn_const)
  have hmaps : MapsTo (fun u : ℝ => (D.t₀ + u, (D.t₀, D.γ 0 j))) (Icc 0 D.tf)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase))) := by
    intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    simp only [paddedWindow, mem_prod, mem_Ioo, mem_univ, and_true]
    exact ⟨⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩,
      ⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩⟩
  exact hJ.comp hc hmaps

lemma closed_vel (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (j : Fin N) :
    IsClosed (Icc 0 D.tf ∩ {u | Entries.VelRule D u j}) := by
  have hg : ContinuousOn (fun u => ‖(D.γ u j).2 - (D.bar u j).2‖) (Icc 0 D.tf) :=
    ((phys_vel D hD j).sub (continuous_snd.comp_continuousOn (bar_contOn D hD hpad j))).norm
  exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

lemma closed_w (D : Block N) (hD : D.Physical T pad f) (i j : Fin N) (c : ℝ) :
    IsClosed (Icc 0 D.tf ∩ {u | D.w u i j ≤ c}) := by
  have hf : ContinuousOn (fun u => D.w u i j) (Icc 0 D.tf) :=
    ((phys_vel D hD i).sub (phys_vel D hD j)).norm
  exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

lemma closed_enc (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (B : Finset (Fin N)) (j : Fin N) :
    IsClosed (Icc 0 D.tf ∩ {u | Entries.EncRule D B u j}) := by
  have hset : Icc 0 D.tf ∩ {u | Entries.EncRule D B u j} =
      ⋃ i ∈ (B : Set (Fin N)), ((Icc 0 D.tf ∩ {u | D.r u i j ≤ 10 * sc ehe N}) ∩
        (Icc 0 D.tf ∩ {u | D.w u i j ≤ sc eWr N})) := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, exists_prop, Finset.mem_coe, Entries.EncRule]
    constructor
    · rintro ⟨hu, i, hi, h1, h2⟩
      exact ⟨i, hi, ⟨⟨hu, h1⟩, ⟨hu, h2⟩⟩⟩
    · rintro ⟨i, hi, ⟨⟨hu, h1⟩, ⟨_, h2⟩⟩⟩
      exact ⟨hu, i, hi, h1, h2⟩
  rw [hset]
  exact Set.Finite.isClosed_biUnion (Finset.finite_toSet B) fun i _ =>
    ((closed_r D hD hN i j _).inter (closed_w D hD i j _))

/-- A finite intersection form of the bound on `𝒜_j`: `𝒜_j(u) ≤ g(u)` iff all members of the group are `≤ g(u)`. -/
lemma closed_amax_le (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 D.tf)) :
    IsClosed (Icc 0 D.tf ∩ {u | H.Amax D u j ≤ g u}) := by
  have hne : (D.grp j).Nonempty := ⟨j, grp_self D j⟩
  have hset : Icc 0 D.tf ∩ {u | H.Amax D u j ≤ g u} =
      ⋂ k ∈ (D.grp j : Set (Fin N)), (Icc 0 D.tf ∩ {u | H.A D u k ≤ g u}) := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, Finset.mem_coe]
    constructor
    · rintro ⟨hu, hc⟩ k hk
      unfold Entries.Amax at hc
      exact ⟨hu, (sSup_finset_le_iff (D.grp j) hne (fun i => H.A D u i) (g u)).1 hc k hk⟩
    · intro h
      have hu := (h j (grp_self D j)).1
      refine ⟨hu, ?_⟩
      unfold Entries.Amax
      exact (sSup_finset_le_iff (D.grp j) hne (fun i => H.A D u i) (g u)).2
        (fun k hk => (h k hk).2)
  rw [hset]
  refine isClosed_biInter fun k _ => ?_
  have hA := (A_contOn D hD hN H hrange k).sub hg
  have e : Icc 0 D.tf ∩ {u | H.A D u k ≤ g u} = Icc 0 D.tf ∩ (fun u => H.A D u k - g u) ⁻¹' Iic 0 := by
    ext u
    simp [sub_nonpos]
  rw [e]
  exact hA.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

lemma closed_imp (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) :
    IsClosed (Icc 0 D.tf ∩ {u | H.ImpRule D u j}) := by
  by_cases hk : D.kind j = .secondary
  · have hset : Icc 0 D.tf ∩ {u | H.ImpRule D u j} = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, Entries.ImpRule]
      intro _ h
      exact absurd hk h
    rw [hset]
    exact isClosed_empty
  · have hset : Icc 0 D.tf ∩ {u | H.ImpRule D u j} =
        (Icc 0 D.tf ∩ {u | sc (eD (D.g₀ j)) N ≤ H.Amax D u j}) ∪
          (Icc 0 D.tf ∩ {u | H.Amax D u j ≤ H.Cimp D u j - D.δ₀ j}) := by
      ext u
      simp only [mem_inter_iff, mem_setOf_eq, mem_union, Entries.ImpRule]
      constructor
      · rintro ⟨hu, _, h | h⟩
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, by linarith⟩
      · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
        · exact ⟨hu, hk, Or.inl h⟩
        · exact ⟨hu, hk, Or.inr (by linarith)⟩
    rw [hset]
    exact (closed_amax D hD hN H hrange j _).union
      (closed_amax_le D hD hN H hrange j (fun u => H.Cimp D u j - D.δ₀ j)
        ((Cimp_contOn D hD hN H hrange j).sub continuousOn_const))

end ChaosF.Proofs
