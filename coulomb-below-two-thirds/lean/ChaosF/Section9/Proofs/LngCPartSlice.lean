module

public import ChaosF.Section9.Proofs.LngCPartTube

/-! # Counting encounters in one time interval from a tube test -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (sc Block tubeCount live ref)
open S9 Set Classical

variable {N : ℕ}

lemma lngC_part_poly (hN : 2 ≤ N) {P : Pm} (hm : 4 ≤ P.m)
    {e : ℝ} (he : e ∈ Icc (-4:ℝ) 4) :
    (N:ℝ)^(-(P.m:ℝ)) ≤ sc e N ∧ sc e N ≤ (N:ℝ)^P.m := by
  have hm' : (4:ℝ) ≤ P.m := by exact_mod_cast hm
  rw [← dps_sc_nat N P.m]
  exact ⟨dps_sc_mono (by omega) (by linarith [he.1]), dps_sc_mono (by omega) (by linarith [he.2])⟩

theorem lngC_part_slice (hN : 2 ≤ N) (h8 : 8 ≤ sc lngC_part_δ N)
    {P : Pm} (hm : 4 ≤ P.m) (hP : 0 ≤ P.Lc N)
    {D : Block N} (hf : lngC_PartFlow D) (htf : D.tf ≤ 2*sc xT N)
    (t : ℝ) (ht : 0 ≤ t) (Er : Finset (Fin N)) (Q : Fin N → Prop) (g : ℝ)
    (hc : TubeCounts P D.φ (D.t₀+t) (D.γ t) Er Q (sc g N))
    (a b x r q w : ℝ) (ha : lngC_part_δ ≤ a) (hr : r ∈ Icc 0 1)
    (hxa : x ≤ a) (hxb : x ≤ b) (hx : x ∈ Icc 0 1) (hw : x+r ≤ w)
    (hwa : w ≤ a+r) (hwb : w ≤ b+q) (hcore : xb ≤ xT-w)
    (s : ℝ) (hs : t ≤ s) (i : Fin N) (F : Finset (Fin N)) (hF : F ⊆ live Er Q)
    (hh : ∀ j ∈ F, ∃ u ∈ Icc s (s+sc (xT-r) N), u-t ≤ 2*sc (xT-q) N ∧
        lngC_PartTouch D a b x i j u) :
    let l := sc (xT-r) N
    let y := sc (xT-w+4*lngC_part_δ) N
    let U := sc (-x+4*lngC_part_δ) N
    (F.card:ℝ) ≤ P.Lc N * (1 + sc g N * (N * l * y^2 * (U * min 1 (U^3)))) := by
  intro l y U
  have hl : 0 < l := dps_sc_pos hN _
  have hU : 0 < U := dps_sc_pos hN _
  have hg := dps_sc_pos hN g
  by_cases hne : F.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨j,hj⟩ := hne
  obtain ⟨v,hv,_,h⟩ := hh j hj
  have hs0 : s ∈ Icc 0 D.tf := ⟨ht.trans hs,hv.1.trans h.1.2⟩
  obtain ⟨z,hz,hpath⟩ := hf.mark i s a hs0 ha (lngC_part_track_mono h.2.1 hv.1) t ⟨ht,hs⟩
  have hz' := hz.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) hm)
  have hlT : l ≤ sc xT N := dps_sc_mono (by omega) (by linarith only [hr.1])
  have hy : y ≤ l * U := by
    unfold y l U
    rw [lngC_part_mul hN]
    exact dps_sc_mono (by omega) (by linarith only [hw])
  have hpoly : ∀ e ∈ ({l,y,U} : Set ℝ), (N:ℝ)^(-(P.m:ℝ)) ≤ e ∧ e ≤ (N:ℝ)^P.m := by
    intro e he
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
    have hcore' := hcore
    norm_num [xb,xT,eta] at hcore'
    rcases he with rfl|rfl|rfl <;> apply lngC_part_poly hN hm <;>
      norm_num [mem_Icc,xT,lngC_part_δ,eta] <;> constructor <;>
      linarith only [hr.1,hr.2,hx.1,hx.2,hw,hcore']
  refine le_trans ?_ (hc z hz' (s-t) l y U (sub_nonneg.mpr hs)
    (by linarith only [hs0.2,htf,ht,hlT]) hy hpoly)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨u,hu,hut,hhit⟩ := hh j hj
  have hsu : s ∈ Icc 0 u := ⟨hs0.1,hu.1⟩
  have htu : t ∈ Icc 0 u := ⟨ht,hs.trans hu.1⟩
  have hus : u-s ≤ 2*sc (xT-r) N := by change u-s ≤ 2*l; linarith only [hu.2,hl]
  have he := lngC_part_tube hN h8 hf hhit hsu htu hus hut hwa hwb hcore hxa hxb
  refine Finset.mem_filter.mpr ⟨hF hj, u-t, ⟨sub_le_sub_right hu.1 _, ?_⟩, ?_⟩
  · change u-t ≤ s-t+sc (xT-r) N
    linarith only [hu.2]
  · rw [hpath u ⟨hu.1,hhit.1.2⟩]
    unfold ref
    rw [show D.t₀+t+(u-t) = D.t₀+u by ring]
    exact ⟨he.1,he.2.trans (le_mul_of_one_le_left hU.le (by norm_num))⟩

end ChaosF.Proofs
