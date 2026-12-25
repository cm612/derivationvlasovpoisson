module

public import ChaosF.Section7.Proofs.MktTupDeg
public import ChaosF.Section7.Proofs.ArrTubeData
public import ChaosF.Section4.Proofs.PointwiseOmissions

/-! # Incidence degree of repeated-source tuples -/

@[expose] public section
namespace ChaosF.Proofs

open Finset S6 S7 Classical

private theorem arr_rep_degree_backward {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (R : ι → ι → Prop) [DecidableRel R] (d : ℕ)
    (hs : ∀ i j, R i j → R j i) (h : ∀ i, (mkt_nf R S i).card ≤ d) :
    ∀ i, (mkt_nb R S i).card ≤ d := by
  intro i
  apply (Finset.card_le_card (t := mkt_nf R S i) ?_).trans (h i)
  intro j hj
  obtain ⟨hjS,hji⟩ := mkt_mem_nb.mp hj
  exact mkt_mem_nf.mpr ⟨hjS, hs _ _ hji⟩

theorem arr_rep_degree {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S₀ S : Finset (Fin N)) (κ A B z : ℝ) (hz : z ∈ Set.Icc (F.E.ε N) (scRho N))
    (hd : arr_TubeData F L b Z κ A S)
    (hB : ∀ i ∈ S₀, (((S₀.erase i).filter fun k => L.I.near F.E b (Z i) (Z k)).card:ℝ) ≤ B)
    (U : Finset (Fin 3 → Fin N))
    (hu : ∀ e ∈ U, (∀ i, e i ∈ S) ∧
      Fine F L b Z (ypos F L b Z) κ z (Set.Icc L.I.b L.T') (e 0) (e 1) ∧
      S7.Ne F L b Z S₀ (e 0) (e 2)) (v : Fin N) :
    (U.filter fun e => ∃ i, e i = v).card ≤ 3*(⌈A⌉₊+⌈B⌉₊)^2 := by
  classical
  obtain ⟨S', hSS, hC⟩ := hd.coarse
  let R₁ (i j : Fin N) := i ∈ S ∧ j ∈ S ∧ (F.cgraph (L.I.from' b) Z 20).Adj i j
  let R₂ := S7.Ne F L b Z S₀
  let R₃ := fun (_ _ : Fin N) => False
  let d := ⌈A⌉₊ + ⌈B⌉₊
  have h₁ (i : Fin N) : (mkt_nf R₁ S i).card ≤ d := by
    by_cases hi : i ∈ S
    · have hsub : mkt_nf R₁ S i ⊆ F.ccomp (L.I.from' b) Z 20 i := by
        intro j hj
        obtain ⟨_, _, _, hadj⟩ := mkt_mem_nf.mp hj
        exact mem_filter.mpr ⟨mem_univ _, hadj.reachable⟩
      exact (card_le_card hsub).trans ((Nat.le_floor (hC.comp i (hSS hi))).trans
        ((Nat.floor_le_ceil A).trans (Nat.le_add_right _ _)))
    · have he : mkt_nf R₁ S i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (mkt_mem_nf.mp hj).2.1
      simp [he]
  have h₂ (i : Fin N) : (mkt_nf R₂ S i).card ≤ d := by
    by_cases hi : i ∈ S₀
    · have hsub : mkt_nf R₂ S i ⊆ (S₀.erase i).filter (fun k => L.I.near F.E b (Z i) (Z k)) := by
        intro j hj
        obtain ⟨_, _, hjS, hij, hnear⟩ := mkt_mem_nf.mp hj
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm, hjS⟩, hnear⟩
      exact (card_le_card hsub).trans ((Nat.le_floor (hB i hi)).trans
        ((Nat.floor_le_ceil B).trans (Nat.le_add_left _ _)))
    · have he : mkt_nf R₂ S i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (mkt_mem_nf.mp hj).2.1
      simp [he]
  have hsym₁ : ∀ i j, R₁ i j → R₁ j i :=
    fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  have hsym₂ : ∀ i j, R₂ i j → R₂ j i := by
    intro i j h
    exact ⟨h.2.1,h.1,h.2.2.1.symm,(pointwise_near_symm L.I F.E b _ _).mp h.2.2.2⟩
  have hdeg : MktBd S R₁ R₂ R₃ d :=
    ⟨h₁, arr_rep_degree_backward S R₁ d hsym₁ h₁,
      h₂, arr_rep_degree_backward S R₂ d hsym₂ h₂,
      fun _ => by simp [mkt_nf, R₃], fun _ => by simp [mkt_nb, R₃]⟩
  apply mkt_tuple_degree3 hdeg 0 (Or.inl rfl) U ?_ v
  intro e he
  obtain ⟨hS, hf, hn⟩ := hu e he
  exact ⟨hS, ⟨hS 0, hS 1, hd.adj _ (hS 0) _ (hS 1) z hz hf⟩, hn⟩

end ChaosF.Proofs
