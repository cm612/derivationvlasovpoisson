module

public import ChaosF.Section9.Proofs.LngCPartImpulse

/-! # Impulse on each of the four partner rows -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries sc live)
open S9 Set Classical

variable {N : ℕ} {D : Block N} {H : Entries N} {P : Pm} {a b M v ρ : ℝ}

private lemma lngC_part_sources (A : lngC_PartBase P D) (hr : lngC_PartRow a b M v ρ)
    (i : Fin N) (G : Finset ℝ) (good : lngC_PartGood D G a b M i)
    (x : ℝ) (hx : x ∈ G) (hxv : x ∈ Icc 0 v)
    (t : ℝ) (ht : t ≤ D.tf) (V : ℝ → Finset (Fin N))
    (hV : ∀ u∈Icc 0 t, ∀ j∈V u, lngC_PartPair D H a b v u i j)
    (F : Finset (Fin N)) (hF : ∀ j∈F, ∃ u∈Icc 0 t, j∈V u ∧ D.w u i j ≤ sc (-x+2*lngC_part_δ) N) :
    (F.card:ℝ) ≤ 3*sc (M-x-100*lngC_part_δ) N := by
  let S := lngC_part_set D a b x i
  let J := (lngC_part_set D a (-xDm) x i).filter (Sec D)
  let K := (lngC_part_set D a (-xf) x i).filter (Strong D)
  have hsub : F ⊆ S ∪ J ∪ K := by
    intro j hj
    obtain ⟨u,hu,hj',hw⟩ := hF j hj
    obtain ⟨ho,_,hi,hsrc,hr',_⟩ := hV u hu j hj'
    have hmem {e : ℝ} (h : lngC_PartTrack D j u e) : j ∈ lngC_part_set D a e x i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,u,⟨hu.1,hu.2.trans ht⟩,hi,h,hr',hw⟩
    rcases hsrc with hh | ⟨hs,hh⟩ | ⟨hs,hh⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmem hh))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem hh,hs⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem hh,hs⟩)
  have hcard : (F.card:ℝ) ≤ (S.card:ℝ)+J.card+K.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  obtain ⟨hj,hk⟩ := lngC_part_secondary A hr hxv i
  have hle : sc (M-x-500*lngC_part_δ) N ≤ sc (M-x-100*lngC_part_δ) N :=
    dps_sc_mono (le_trans (by decide) A.n) (by linarith only [lngC_part_δ_pos])
  exact hcard.trans ((add_le_add (add_le_add (good x hx) (hj.trans hle)) (hk.trans hle)).trans_eq
    (by ring))

theorem lngC_part_estimate (G : Finset ℝ) (hG : ∀ x∈G, x ∈ Icc 0 v)
    (hg : ∀ y ∈ Icc 0 v, ∃ x ∈ G, y ≤ x ∧ x ≤ y+lngC_part_δ) (hr : lngC_PartRow a b M v ρ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {T pad : ℝ} {f : ℝ → Phase → ℝ} {P : Pm} (D : Block N),
      lngC_PartBase P D → Physical D T pad f → ∀ H : Entries N, IsHistory D H →
      lngC_PartMotion D H → ∀ i, lngC_PartGood D G a b M i → lngC_PartEstimate D H a b M v i := by
  obtain ⟨n₀,hsum⟩ := lngC_part_sum G
  refine ⟨n₀,?_⟩
  intro N hN T pad f P D A hD H hH hv i good y hy t ht hti V hV
  let X (x : ℝ) := sc (-x-2*lngC_part_δ) N
  let F (x : ℝ) := Finset.univ.filter fun j => ∃ u∈Icc 0 t, j∈V u ∧
      X x ≤ D.w u i j ∧ D.w u i j ≤ sc (-x+2*lngC_part_δ) N
  have hcard (x : ℝ) (hx : x ∈ G) : ((F x).card:ℝ) ≤ 3*sc (M-x-100*lngC_part_δ) N := by
    refine lngC_part_sources A hr i G good x hx (hG _ hx) t ht.2 V hV _ ?_
    intro j hj
    obtain ⟨u,hu,hj',_,hw⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨u,hu,hj',hw⟩
  have hmin (x : ℝ) (hx : x∈G) : sc (xr-2*lngC_part_δ) N / 8 ≤ X x / 8 :=
    div_le_div_of_nonneg_right (dps_sc_mono (le_trans (by decide) A.n)
      (by linarith only [(hG x hx).2,hr.speed.2.1])) (by norm_num)
  refine le_trans ?_ (hsum N hN A.n D hD.beta M y hy F hcard)
  refine lngC_part_integral A.n D hD i t ht V (entry D H)
    (lngA_entry_nonneg D hD.range.1 H hH.range) G F X (fun x _ => dps_sc_pos A.n _) ?_ ?_ ?_ ?_
  · intro u hu j hj
    obtain ⟨_,he,_,_,_,hlo,hhi⟩ := hV u hu j hj
    obtain ⟨x,hx,h₁,h₂⟩ := lngA_part_speed A.n v hr.speed.1 G hg _ hlo hhi
    exact ⟨he,x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,hj,h₁,h₂⟩⟩
  · intro x hx u hu
    exact (hv u ⟨hu.1,hu.2.trans ht.2⟩ i (hu.2.trans hti)).trans (hmin x hx)
  · intro x hx j _ u hu
    exact (hv u ⟨hu.1,(le_min_iff.mp hu.2).1.trans ht.2⟩ j
      (le_min_iff.mp hu.2).2).trans (hmin x hx)
  · intro x hx j hj
    obtain ⟨u,hu,hj',hw,_⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨u,⟨hu.1,le_min hu.2 (hV u hu j hj').2.1⟩,hw⟩

end ChaosF.Proofs
