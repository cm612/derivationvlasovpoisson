module


public import ChaosF.Section7.Proofs.MkrMat2
public import ChaosF.Section7.Proofs.MkrMat3

public import ChaosF.Section6.PredNodes

public import ChaosF.Section6.Proofs.CoarseLaw

public import ChaosF.Section6.Proofs.CoarseScales

public import ChaosF.Section7.Proofs.SignedCoverScale

public import ChaosF.Section7.Proofs.MkrTree6
public import ChaosF.Section7.Proofs.MkrMat5

/-! # Marker matchings, the probabilistic conclusion (J4-I, part 3)

`mkr_probability` from the three-label count (`mkr_count_proof`, MkrMat4) and from the abstract
six-label lemma (J4-II, MkrTree6.lean), which is taken here as the hypothesis `MkrSixStmt`. -/

@[expose] public section

namespace ChaosF.S7

open Set MeasureTheory S6 ChaosF.Proofs Classical

variable {N : ℕ}

/-- The representative of a coarse class (chosen once for the class). -/
noncomputable def mkrRepOf (G : SimpleGraph (Fin N)) (q : G.ConnectedComponent) : Fin N :=
  Classical.choose (Quot.exists_rep q)

/-- The component representative of a label. -/
noncomputable def mkrRep (G : SimpleGraph (Fin N)) (l : Fin N) : Fin N :=
  mkrRepOf G (G.connectedComponentMk l)

theorem mkrRep_comp (G : SimpleGraph (Fin N)) (l : Fin N) :
    G.connectedComponentMk (mkrRep G l) = G.connectedComponentMk l :=
  Classical.choose_spec (Quot.exists_rep (G.connectedComponentMk l))

theorem mkrRep_eq_iff (G : SimpleGraph (Fin N)) (l m : Fin N) :
    mkrRep G l = mkrRep G m ↔ G.Reachable l m := by
  constructor
  · intro h
    have h1 := SimpleGraph.ConnectedComponent.eq.mp (mkrRep_comp G l)
    have h2 := SimpleGraph.ConnectedComponent.eq.mp (mkrRep_comp G m)
    rw [h] at h1
    exact h1.symm.trans h2
  · intro h
    have hc : G.connectedComponentMk l = G.connectedComponentMk m :=
      SimpleGraph.ConnectedComponent.eq.mpr h
    unfold mkrRep
    rw [hc]

/-- The window of the witness kernel: the launch window of the encounter. -/
def mkrWinE (F : Pred) (s h' : ℝ) : Set ℝ := Icc (max F.α (s - 4 * h')) (min F.θ (s + 4 * h'))

theorem mkr_cw_nonneg (F : Pred) (s : ℝ) (Zh : Config N) (J : Set ℝ) (i k : Fin N) :
    0 ≤ F.Cw s Zh J i k := by
  unfold Pred.Cw
  apply mul_nonneg
  · unfold charge scTau powScale
    positivity
  · apply integral_nonneg
    intro u
    refine div_nonneg ?_ (sq_nonneg _)
    unfold Pred.Xi
    split_ifs <;> norm_num

theorem mkr_gz_nonneg (j : ℝ) (N : ℕ) : 0 ≤ gz j N := by
  unfold gz; positivity

theorem mkr_gz_four_ge (N : ℕ) (hN : 1 ≤ N) : 1 ≤ gz 4 N := by
  unfold gz
  exact Real.one_le_rpow (by exact_mod_cast hN) (by unfold eta; norm_num)

theorem mkr_scRf_nonneg (N : ℕ) : 0 ≤ scRf N := by
  unfold scRf powScale; positivity

theorem mkr_triple_nonneg (F : Pred) (s : ℝ) (Zh : Config N) (i k : Fin N) :
    0 ≤ F.bplus s Zh i k + F.crow s Zh i k + F.drow s Zh i k := by
  have hb : 0 ≤ F.bplus s Zh i k := by
    unfold Pred.bplus
    exact le_min zero_le_one (mul_nonneg (mkr_gz_nonneg _ _) (mkr_bw_nonneg F s Zh _ i k))
  have hc : 0 ≤ F.crow s Zh i k := by
    unfold Pred.crow
    apply le_min zero_le_one
    apply mul_nonneg (mkr_gz_nonneg _ _)
    positivity
  have hd : 0 ≤ F.drow s Zh i k := by
    unfold Pred.drow
    apply le_min zero_le_one
    exact div_nonneg (mul_nonneg (mkr_gz_nonneg _ _) (mkr_cw_nonneg F s Zh _ i k))
      (mkr_scRf_nonneg N)
  linarith

theorem mkr_minBw_le (F : Pred) (s : ℝ) (Zh : Config N) (hN : 1 ≤ N) (i k : Fin N) :
    min 1 (F.Bw s Zh (Icc F.α F.θ) i k) ≤ F.bplus s Zh i k + F.crow s Zh i k + F.drow s Zh i k := by
  have hc : 0 ≤ F.crow s Zh i k := by
    unfold Pred.crow
    apply le_min zero_le_one
    apply mul_nonneg (mkr_gz_nonneg _ _)
    positivity
  have hd : 0 ≤ F.drow s Zh i k := by
    unfold Pred.drow
    apply le_min zero_le_one
    exact div_nonneg (mul_nonneg (mkr_gz_nonneg _ _) (mkr_cw_nonneg F s Zh _ i k))
      (mkr_scRf_nonneg N)
  have h1 : min 1 (F.Bw s Zh (Icc F.α F.θ) i k) ≤ F.bplus s Zh i k := by
    unfold Pred.bplus
    exact min_le_min le_rfl (le_mul_of_one_le_left (mkr_bw_nonneg F s Zh _ i k) (mkr_gz_four_ge N hN))
  linarith

/-- The endpoints of a list of pairs lie in the list. -/
theorem mkr_endpoint_mem {P : Finset (Fin N × Fin N)} {S : Finset (Fin N)}
    (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S) {i : Fin N}
    (hi : i ∈ P.image Prod.fst ∪ P.image Prod.snd) : i ∈ S := by
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact (hP p hp).1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact (hP p hp).2

theorem mkrWinE_mem (F : Pred) (s h' t : ℝ) (ht : t ∈ Icc F.α F.θ) (hts : |t - s| ≤ 4 * h') :
    t ∈ mkrWinE F s h' :=
  ⟨max_le ht.1 (by linarith [(abs_le.mp hts).1]), le_min ht.2 (by linarith [(abs_le.mp hts).2])⟩

/-- Hypothesis (a) of the six-label lemma for one contributing pair. -/
theorem mkr_six_a (F : Pred) (N : ℕ) (s A h' t₁ t₂ Λ : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hA : 7 ≤ A) (hJ : Icc t₁ t₂ ⊆ Icc F.α F.θ) (hS : F.Coarse s Zh A Λ S)
    (p : Fin N × Fin N) (hp : p ∈ mkr_pairs F s A h' t₁ t₂ Zh S) :
    p.1 ≠ p.2 ∧ mkr_wit F s h' Zh p.1 p.2 ≠ p.1 ∧ mkr_wit F s h' Zh p.1 p.2 ≠ p.2 ∧
      mkrRep (F.cgraph s Zh A) p.1 = mkrRep (F.cgraph s Zh A) p.2 ∧
      mkrRep (F.cgraph s Zh A) (mkr_wit F s h' Zh p.1 p.2) = mkrRep (F.cgraph s Zh A) p.1 ∧
      mkrKern F N s (Icc F.α F.θ) ((A + 1) * scRf N) (Zh p.1) (Zh p.2) = 1 ∧
      (mkrKern F N s (mkrWinE F s h') (7 * scRf N) (Zh p.1) (Zh (mkr_wit F s h' Zh p.1 p.2)) = 1 ∨
        mkrKern F N s (mkrWinE F s h') (7 * scRf N) (Zh p.2) (Zh (mkr_wit F s h' Zh p.1 p.2)) = 1) := by
  obtain ⟨⟨h1, h2⟩, hlt, hcand, k, hk1, hk2, henc⟩ := mem_mkr_pairs.mp hp
  obtain ⟨hw1, hw2, hwenc⟩ := mkr_wit_spec ⟨k, hk1, hk2, henc⟩
  have hadj : (F.cgraph s Zh A).Adj p.1 p.2 := mkr_cgraph_adj hJ hcand
  have hreach := hadj.reachable
  have hsp1 := hS.speed p.1 h1
  have hsp2 := hS.speed p.2 h2
  have hR := mkr_scRf_nonneg (N := N)
  have hwr : (F.cgraph s Zh A).Reachable (mkr_wit F s h' Zh p.1 p.2) p.1 := by
    rcases hwenc with h | h
    · exact (mkr_enc_adj hA (Ne.symm hw1) h).reachable.symm
    · exact ((mkr_enc_adj hA (Ne.symm hw2) h).reachable.symm).trans hreach.symm
  refine ⟨hlt.ne, hw1, hw2, (mkrRep_eq_iff _ _ _).mpr hreach, (mkrRep_eq_iff _ _ _).mpr hwr,
    ?_, ?_⟩
  · unfold mkrKern
    obtain ⟨t, ht, hn⟩ := hcand.2.2
    refine if_pos ?_
    exact ⟨hsp1, hsp2, t, hJ ht, le_trans hn (mul_le_mul_of_nonneg_right (by linarith) hR)⟩
  · rcases hwenc with h | h
    · left
      have hadj' := mkr_enc_adj hA (Ne.symm hw1) h
      obtain ⟨t, ht, hts, hn⟩ := h
      unfold mkrKern
      refine if_pos ?_
      exact ⟨hsp1, hS.speed _ (hS.closed p.1 h1 _ hadj'), t, mkrWinE_mem F s h' t ht hts, hn⟩
    · right
      have hadj' := mkr_enc_adj hA (Ne.symm hw2) h
      obtain ⟨t, ht, hts, hn⟩ := h
      unfold mkrKern
      refine if_pos ?_
      exact ⟨hsp2, hS.speed _ (hS.closed p.2 h2 _ hadj'), t, mkrWinE_mem F s h' t ht hts, hn⟩

/-- Hypothesis (b) of the six-label lemma: the class of a pair has at most `Λ` labels. -/
theorem mkr_six_card (F : Pred) (s A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hS : F.Coarse s Zh A Λ S) (p : Fin N × Fin N) (hp : p.1 ∈ S) :
    ((Finset.univ.filter fun l => mkrRep (F.cgraph s Zh A) l =
      mkrRep (F.cgraph s Zh A) p.1)).card ≤ Λ := by
  have hsub : (Finset.univ.filter fun l => mkrRep (F.cgraph s Zh A) l =
      mkrRep (F.cgraph s Zh A) p.1) ⊆ F.ccomp s Zh A p.1 := by
    intro l hl
    rw [Finset.mem_filter] at hl
    unfold Pred.ccomp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ((mkrRep_eq_iff _ _ _).mp hl.2).symm⟩
  have hc : ((Finset.univ.filter fun l => mkrRep (F.cgraph s Zh A) l =
      mkrRep (F.cgraph s Zh A) p.1).card : ℝ) ≤ ((F.ccomp s Zh A p.1).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have := hS.comp p.1 hp
  have hle : ((Finset.univ.filter fun l => mkrRep (F.cgraph s Zh A) l =
      mkrRep (F.cgraph s Zh A) p.1).card : ℝ) ≤ Λ := hc.trans this
  exact_mod_cast hle

/-- Hypotheses (c) of the six-label lemma: row and column sums of `b = min 1 Bw`. -/
theorem mkr_six_rows (F : Pred) (s A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hN : 1 ≤ N) (hS : F.Coarse s Zh A Λ S) (P : Finset (Fin N × Fin N))
    (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S) :
    (∀ i ∈ P.image Prod.fst ∪ P.image Prod.snd,
        ∑ l ∈ Finset.univ.erase i, min 1 (F.Bw s Zh (Icc F.α F.θ) i l) ≤ Λ) ∧
    (∀ l, ∑ i ∈ (P.image Prod.fst ∪ P.image Prod.snd).erase l,
        min 1 (F.Bw s Zh (Icc F.α F.θ) i l) ≤ Λ) := by
  constructor
  · intro i hi
    have hiS := mkr_endpoint_mem hP hi
    exact (Finset.sum_le_sum fun l _ => mkr_minBw_le F s Zh hN i l).trans (hS.rows i hiS)
  · intro l
    have hsub : (P.image Prod.fst ∪ P.image Prod.snd).erase l ⊆ S.erase l := by
      intro i hi
      rw [Finset.mem_erase] at hi ⊢
      exact ⟨hi.1, mkr_endpoint_mem hP hi.2⟩
    calc ∑ i ∈ (P.image Prod.fst ∪ P.image Prod.snd).erase l, min 1 (F.Bw s Zh (Icc F.α F.θ) i l)
        ≤ ∑ i ∈ (P.image Prod.fst ∪ P.image Prod.snd).erase l,
            (F.bplus s Zh i l + F.crow s Zh i l + F.drow s Zh i l) :=
          Finset.sum_le_sum fun i _ => mkr_minBw_le F s Zh hN i l
      _ ≤ ∑ i ∈ S.erase l, (F.bplus s Zh i l + F.crow s Zh i l + F.drow s Zh i l) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mkr_triple_nonneg F s Zh i l)
      _ ≤ Λ := hS.cols l

theorem mkr_sum_convert (F : Pred) (s A : ℝ) (Zh : Config N) (P : Finset (Fin N × Fin N)) :
    ∑ p ∈ P, ∑ q ∈ P.filter (fun q => mkrRep (F.cgraph s Zh A) q.1 ≠ mkrRep (F.cgraph s Zh A) p.1),
        ∑ l ∈ ({q.1, q.2} : Finset (Fin N)),
          (min 1 (F.Bw s Zh (Icc F.α F.θ) p.1 l) + min 1 (F.Bw s Zh (Icc F.α F.θ) p.2 l))
      = ∑ p ∈ P, ∑ q ∈ P.filter (mkr_sep F s A Zh p), mkr_bpair F s Zh p q := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have hfilt : P.filter (fun q => mkrRep (F.cgraph s Zh A) q.1 ≠ mkrRep (F.cgraph s Zh A) p.1)
      = P.filter (mkr_sep F s A Zh p) := by
    refine Finset.filter_congr fun q _ => ?_
    show _ ↔ ¬ (F.cgraph s Zh A).Reachable p.1 q.1
    rw [ne_eq, mkrRep_eq_iff]
    exact ⟨fun h hr => h hr.symm, fun h hr => h hr.symm⟩
  rw [hfilt]
  rfl

theorem mkr_sum_convert2 (F : Pred) (s A : ℝ) (Zh : Config N) (P : Finset (Fin N × Fin N))
    (hne : ∀ q ∈ P, q.1 ≠ q.2) :
    ∑ p ∈ P, ∑ q ∈ P.filter (fun q => mkrRep (F.cgraph s Zh A) q.1 ≠ mkrRep (F.cgraph s Zh A) p.1),
        (min 1 (F.Bw s Zh (Icc F.α F.θ) p.1 q.1) + min 1 (F.Bw s Zh (Icc F.α F.θ) p.2 q.1) +
          (min 1 (F.Bw s Zh (Icc F.α F.θ) p.1 q.2) + min 1 (F.Bw s Zh (Icc F.α F.θ) p.2 q.2)))
      = ∑ p ∈ P, ∑ q ∈ P.filter (mkr_sep F s A Zh p), mkr_bpair F s Zh p q := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have hfilt : P.filter (fun q => mkrRep (F.cgraph s Zh A) q.1 ≠ mkrRep (F.cgraph s Zh A) p.1)
      = P.filter (mkr_sep F s A Zh p) := by
    refine Finset.filter_congr fun q _ => ?_
    show _ ↔ ¬ (F.cgraph s Zh A).Reachable p.1 q.1
    rw [ne_eq, mkrRep_eq_iff]
    exact ⟨fun h hr => h hr.symm, fun h hr => h hr.symm⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun q hq => ?_
  unfold mkr_bpair
  rw [Finset.sum_pair (hne q (Finset.mem_filter.mp hq).1)]

theorem mkr_rows_filter (F : Pred) (s A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hN : 1 ≤ N) (hS : F.Coarse s Zh A Λ S) (P : Finset (Fin N × Fin N))
    (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S) (i : Fin N) (hi : i ∈ mkr6End P) :
    ∑ l ∈ Finset.univ.filter (fun l => mkrRep (F.cgraph s Zh A) l ≠ mkrRep (F.cgraph s Zh A) i),
      min 1 (F.Bw s Zh (Icc F.α F.θ) i l) ≤ Λ := by
  have h := (mkr_six_rows F s A Λ Zh S hN hS P hP).1 i hi
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun l _ _ => le_min zero_le_one (mkr_bw_nonneg F s Zh _ i l))) h
  intro l hl
  rw [Finset.mem_filter] at hl
  rw [Finset.mem_erase]
  exact ⟨fun h' => hl.2 (by rw [h']), Finset.mem_univ _⟩

theorem mkr_cols_filter (F : Pred) (s A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hN : 1 ≤ N) (hS : F.Coarse s Zh A Λ S) (P : Finset (Fin N × Fin N))
    (hP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S) (l : Fin N) :
    ∑ i ∈ (mkr6End P).filter (fun i => mkrRep (F.cgraph s Zh A) i ≠ mkrRep (F.cgraph s Zh A) l),
      min 1 (F.Bw s Zh (Icc F.α F.θ) i l) ≤ Λ := by
  have h := (mkr_six_rows F s A Λ Zh S hN hS P hP).2 l
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun i _ _ => le_min zero_le_one (mkr_bw_nonneg F s Zh _ i l))) h
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_erase]
  exact ⟨fun h' => hi.2 (by rw [h']), hi.1⟩

end ChaosF.S7
