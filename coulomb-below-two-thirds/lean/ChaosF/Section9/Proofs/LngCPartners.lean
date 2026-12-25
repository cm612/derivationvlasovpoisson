module

public import ChaosF.Section9.Proofs.LngCPartFamily
public import ChaosF.Section9.Proofs.LngCPartLevel
public import ChaosF.Section9.Proofs.LngAPartFlow

/-! # The simultaneous regular partner estimates (L10274–10525) -/

@[expose] public section
namespace ChaosF.Proofs

open S3 (Block Entries sc live eH)
open S9 Set Classical

noncomputable def lngC_part_index_level (x : ℝ) : lngC_PartIndex :=
  ⟨lngC_part_a x, lngC_part_b x, 261/1000+x, -xVp x, false⟩

noncomputable def lngC_part_index_dagger : lngC_PartIndex :=
  ⟨-xDd, -xD, 261/1000+xDd, -xVd, false⟩

noncomputable def lngC_part_index_full (s : Bool) : lngC_PartIndex :=
  ⟨if s then -xf else -xD, -xD, 261/1000+eH, -xr, s⟩

noncomputable def lngC_part_menu (B : Finset ℝ) : Finset lngC_PartIndex :=
  insert lngC_part_index_dagger (insert (lngC_part_index_full true)
    (insert (lngC_part_index_full false) (B.image lngC_part_index_level)))

lemma lngC_part_menu_valid (B : Finset ℝ) (hb : ∀ y∈B, y∈Icc xe xD) :
    ∀ r∈lngC_part_menu B, lngC_PartValid r := by
  intro r hr
  simp only [lngC_part_menu, Finset.mem_insert, Finset.mem_image] at hr
  rcases hr with rfl|rfl|rfl|⟨x,hx,rfl⟩
  · exact lngC_part_dagger
  · exact lngC_part_sec
  · exact lngC_part_full
  · exact lngC_part_first x (hb x hx)

theorem lngC_partners (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
        ((live D.O fun i => (¬ Sec D i ∧ ∃ x, IsLvl N x ∧ (N : ℝ) ^ (-c) * sc x N < partI D H (stopD D H) (sc (xVp x) N / logScale N) (min D.tf (att D H (sc x N) i)) i) ∨
          (¬ Sec D i ∧ (N : ℝ) ^ (-c) * sc xDd N < partI D H (fun _ => D.tf + 1) (sc xVd N / logScale N) (min D.tf (att D H (sc xDd N) i)) i) ∨
          (N : ℝ) ^ (-c) * sc eH N < crossP D H D.tf i).card : ℝ) ≤ θ * D.k := by
  have hd := lngC_part_δ_pos
  obtain ⟨B,hB,hgrid⟩ := lngC_part_grid xe xD lngC_part_δ hd
  obtain ⟨Z,hZ,hfam⟩ := lngC_part_family _ (lngC_part_menu_valid B hB)
  obtain ⟨m,κ,hκ,hregular⟩ := lngC_part_regular ζ hζ T pad Cf cf
  refine ⟨max 4 m,min κ lngC_part_δ,lt_min hκ hd,Z,hZ,?_⟩
  intro P hP
  refine ⟨lngC_part_δ,hd,?_⟩
  intro θ hθ
  by_cases hp : 0 < pad
  swap
  · exact ⟨0,fun f N _ _ D _ hD => (hp hD.data.pad_pos).elim⟩
  have hP' : P.Big m κ ∅ :=
    ⟨(le_max_right _ _).trans hP.m, ⟨hP.κ.1,hP.κ.2.trans (min_le_left _ _)⟩,
      ⟨Finset.empty_subset _,hP.𝒵.2⟩, hP.pos⟩
  obtain ⟨n₁,h₁⟩ := hregular P hP'
  obtain ⟨n₂,h₂⟩ := hfam P hP.κ.1 hP.pos.1 hP.𝒵.1 θ hθ
  obtain ⟨n₃,h₃⟩ := lngA_part_flow P T pad Cf cf hp hP.pos.1
  obtain ⟨n₄,h₄⟩ := rf_polylog 1 (lngC_part_δ/2) 1 (by positivity)
  refine ⟨max n₁ (max n₂ (max n₃ n₄)),?_⟩
  intro f N hN hN2 D hζD hD H hH
  have R := h₁ f N (by omega) hN2 D hζD hD H hH
  obtain ⟨hf,hlc,hsmall,h8⟩ := h₃ N (by omega) hN2 D hD
  have A : lngC_PartBase P D :=
    ⟨hN2,(le_max_left _ _).trans hP.m,⟨hP.κ.1,hP.κ.2.trans (min_le_right _ _)⟩,
      hP.pos.1,hD.physical.range,hD.launch,hD.slabs,hD.lists.two,hf,hlc,hsmall,h8⟩
  have hL : 0 < logScale N := zero_lt_one.trans_le (rf_one_le_log hN2)
  have hlog : logScale N ≤ sc (lngC_part_δ/2) N := by
    simpa only [pow_one,one_mul,sc] using h₄ N (by omega)
  refine le_trans ?_ (h₂ N (by omega) D A hD.physical hD.k_low H hH R.motion)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ho,hbad⟩ := lngC_part_live.mp hi
  refine lngC_part_live.mpr ⟨ho,?_⟩
  intro hpass
  rcases hbad with ⟨hs,x,hx,hcost⟩|⟨hs,hcost⟩|hcost
  · obtain ⟨y,hy,hxy,hyx⟩ := hgrid x hx.1
    obtain ⟨ha,hb,hu⟩ := lngA_part_level hN2 hL hlog x y hx.1 (hB y hy) hxy hyx
    have he := hpass (lngC_part_index_level y)
      (by simp [lngC_part_menu, Finset.mem_image_of_mem lngC_part_index_level hy])
    apply hcost.not_ge
    exact lngC_part_level hN2 hD.physical.range.1 hH R i ho hs x (lngC_part_a y) (lngC_part_b y)
      (261/1000+y) (-xVp y) _ hx.1 ha (by linarith only [hyx]) (by rw [neg_neg]; exact hu)
      _ (Or.inr ⟨hb,rfl⟩) (he (by simp [lngC_part_index_level]))
  · have he := hpass lngC_part_index_dagger (by simp [lngC_part_menu])
    have hu : sc (xVd-lngC_part_δ) N ≤ sc xVd N / logScale N := by
      apply (le_div_iff₀ hL).mpr
      rw [mul_comm]
      exact lngC_part_absorb hN2 hlog (by linarith)
    apply hcost.not_ge
    exact lngC_part_level hN2 hD.physical.range.1 hH R i ho hs xDd (-xDd) (-xD)
      (261/1000+xDd) (-xVd) _ (by norm_num [mem_Icc,xDd,xe,xD,eta]) le_rfl
      (by linarith) (by rw [neg_neg]; exact hu) _ (Or.inl rfl)
      (he (by simp [lngC_part_index_dagger]))
  · apply hcost.not_ge
    apply lngA_part_cross hN2 D hD.physical H hH R i ho
    by_cases hs : Sec D i
    · rw [ite_eq_left hs]
      exact hpass (lngC_part_index_full true) (by simp [lngC_part_menu]) (fun _ => hs)
    · rw [ite_eq_right hs]
      exact hpass (lngC_part_index_full false) (by simp [lngC_part_menu])
        (by simp [lngC_part_index_full])

end ChaosF.Proofs
