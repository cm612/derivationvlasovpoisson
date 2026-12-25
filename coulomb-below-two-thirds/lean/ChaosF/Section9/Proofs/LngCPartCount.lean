module

public import ChaosF.Section9.Proofs.LngCPartSlice
public import ChaosF.Section9.Proofs.LngCSlabs

/-! # Union of the short-interval bounds -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (sc Block live)
open S9 Set Classical

lemma lngC_part_slab {a u t : ℝ} (ha : 0 < a) (hu : u ∈ Icc 0 t) :
    ∃ n ∈ Finset.range (lngC_slabCount t a), u ∈ Icc (n*a) (n*a+a) := by
  let n := ⌊u / a⌋₊
  have hn : n ≤ ⌊t / a⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hu.2 ha.le)
  have h₁ := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hu.1 ha.le))
  have h₂ := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (u/a))
  rw [add_mul,one_mul] at h₂
  exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn),h₁,h₂.le⟩

lemma lngC_part_cover {α : Type} [DecidableEq α] (F : Finset α) (p : α → ℝ → Prop)
    (t A l R : ℝ) (hA : 0 < A) (hl : 0 < l) (hlA : l ≤ A)
    (hh : ∀ j ∈ F, ∃ u ∈ Icc t (t+2*A), p j u)
    (h : ∀ s ≥ t, ∀ G ⊆ F, (∀ j∈G, ∃ u∈Icc s (s+l), p j u) → (G.card:ℝ) ≤ R) :
    (F.card:ℝ) ≤ 4*(A/l)*R := by
  let L := Finset.range (lngC_slabCount (2*A) l)
  let E (n : ℕ) := F.filter (fun j => ∃ u ∈ Icc (t+n*l) (t+n*l+l), p j u)
  have hsub : F ⊆ L.biUnion E := by
    intro j hj
    obtain ⟨u, hu, hp⟩ := hh j hj
    obtain ⟨n,hn,hun⟩ := lngC_part_slab hl
      (show u-t ∈ Icc 0 (2*A) from ⟨sub_nonneg.mpr hu.1,by linarith only [hu.2]⟩)
    exact Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_filter.mpr ⟨hj,u,
      ⟨by linarith only [hun.1], by linarith only [hun.2]⟩,hp⟩⟩
  have hb := (lngC_slab_bounds hl hlA (by positivity) (le_refl (2*A))).2
  have hR : 0 ≤ R := le_trans (Nat.cast_nonneg _) (h t le_rfl ∅ (Finset.empty_subset _) (by simp))
  calc
    _ ≤ ∑ n ∈ L, ((E n).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ L, R := Finset.sum_le_sum fun n _ =>
      h _ (le_add_of_nonneg_right (by positivity : 0 ≤ (n:ℝ)*l))
        (E n) (Finset.filter_subset _ _) (fun j hj => (Finset.mem_filter.mp hj).2)
    _ = (lngC_slabCount (2*A) l : ℝ) * R := by simp [L]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (by rw [mul_div_assoc]; gcongr; norm_num)) hR

theorem lngC_part_count {N : ℕ} (hN : 2 ≤ N) (h8 : 8 ≤ sc lngC_part_δ N)
    {P : Pm} (hm : 4 ≤ P.m) (hP : 0 ≤ P.Lc N)
    (hL : P.Lc N ≤ sc lngC_part_δ N)
    {D : Block N} (hf : lngC_PartFlow D) (htf : D.tf ≤ 2*sc xT N)
    (t : ℝ) (ht : 0 ≤ t) (Er : Finset (Fin N)) (Q : Fin N → Prop) (g : ℝ)
    (hc : TubeCounts P D.φ (D.t₀+t) (D.γ t) Er Q (sc g N))
    (a b x r q w : ℝ) (ha : lngC_part_δ ≤ a) (hr : r ∈ Icc 0 1)
    (hxa : x ≤ a) (hxb : x ≤ b) (hx : x ∈ Icc 0 1) (hw : x+r ≤ w)
    (hwa : w ≤ a+r) (hwb : w ≤ b+q) (hcore : xb ≤ xT-w)
    (d M : ℝ) (hd : d ≤ r) (h₁ : r-d+x+eta ≤ M) (h₂ : 1+3*xT-2*w-d+g-3*x+eta ≤ M)
    (s : ℝ) (hs : t ≤ s) (i : Fin N) (F : Finset (Fin N)) (hF : F ⊆ live Er Q)
    (hh : ∀ j ∈ F, ∃ u ∈ Icc s (s+2*sc (xT-d) N), u-t ≤ 2*sc (xT-q) N ∧
        lngC_PartTouch D a b x i j u) :
    (F.card:ℝ) ≤ sc (M-x-500*lngC_part_δ) N := by
  have hub := lngC_part_num hN P hP hL h8 r d w x M g h₁ h₂
  have he : sc (r-d) N = sc (xT-d) N / sc (xT-r) N := by
    rw [lngC_part_div hN]
    congr 1
    ring
  rw [he] at hub
  refine le_trans ?_ hub
  refine lngC_part_cover F (fun j u => u-t ≤ 2*sc (xT-q) N ∧ lngC_PartTouch D a b x i j u)
    s _ _ _ (dps_sc_pos hN _) (dps_sc_pos hN _)
    (dps_sc_mono (by omega) (by linarith only [hd])) hh ?_
  intro v hv G hG hhit
  exact lngC_part_slice hN h8 hm hP hf htf t ht Er Q g hc a b x r q w ha hr hxa hxb hx hw hwa hwb
    hcore v (hs.trans hv) i G (hG.trans hF) hhit

end ChaosF.Proofs
