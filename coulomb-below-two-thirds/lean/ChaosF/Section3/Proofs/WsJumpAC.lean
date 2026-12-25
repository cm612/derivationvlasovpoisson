module

public import ChaosF.Section3.Proofs.WsJump3

/-! # Part F, `sel:signed`: the interpolated kernel is Lipschitz, hence `AC` (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical
variable {n : ℕ}
def ws_LipOn {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) (C : ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ‖g x - g y‖ ≤ C * |x - y|
theorem ws_lip_closure {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b C : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hL : ws_LipOn g C (Ioo a b)) : ws_LipOn g C (Icc a b) := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ => ‖g q.1 - g q.2‖ - C * |q.1 - q.2|)
      (Icc a b ×ˢ Icc a b) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ((hg.comp continuousOn_fst (fun q (hq : q ∈ Icc a b ×ˢ Icc a b) => (mem_prod.mp hq).1)).sub
        (hg.comp continuousOn_snd (fun q (hq : q ∈ Icc a b ×ˢ Icc a b) => (mem_prod.mp hq).2))).norm
    · exact continuousOn_const.mul ((continuous_fst.sub continuous_snd).abs.continuousOn)
  have hsub : Ioo a b ×ˢ Ioo a b ⊆ Icc a b ×ˢ Icc a b :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcl : closure (Ioo a b ×ˢ Ioo a b) = Icc a b ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
  intro x hx y hy
  have hp : (x, y) ∈ closure (Ioo a b ×ˢ Ioo a b) := by rw [hcl]; exact ⟨hx, hy⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hle : ∀ q ∈ Ioo a b ×ˢ Ioo a b, ‖g q.1 - g q.2‖ - C * |q.1 - q.2| ≤ 0 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have := hL u hu v hv
    dsimp only
    linarith
  have hT : Tendsto (fun q : ℝ × ℝ => ‖g q.1 - g q.2‖ - C * |q.1 - q.2|)
      (𝓝[Ioo a b ×ˢ Ioo a b] (x, y)) (𝓝 (‖g (x, y).1 - g (x, y).2‖ - C * |(x, y).1 - (x, y).2|)) :=
    ((hcont (x, y) ⟨hx, hy⟩).mono hsub : ContinuousWithinAt _ _ _)
  have key := le_of_tendsto hT (eventually_of_mem self_mem_nhdsWithin hle)
  dsimp only at key
  linarith
theorem ws_lip_glue_aux {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b c C : ℝ}
    (h1 : ws_LipOn g C (Icc a b)) (h2 : ws_LipOn g C (Icc b c)) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc b c) : ‖g x - g y‖ ≤ C * |x - y| := by
  have hxb : x ≤ b := hx.2
  have hby : b ≤ y := hy.1
  have hab : a ≤ b := hx.1.trans hxb
  have hbc : b ≤ c := hby.trans hy.2
  have e1 := h1 x hx b ⟨hab, le_rfl⟩
  have e2 := h2 b ⟨le_rfl, hbc⟩ y hy
  have t1 : |x - b| = b - x := by rw [abs_of_nonpos (by linarith)]; ring
  have t2 : |b - y| = y - b := by rw [abs_of_nonpos (by linarith)]; ring
  have t3 : |x - y| = y - x := by rw [abs_of_nonpos (by linarith)]; ring
  have tri : ‖g x - g y‖ ≤ ‖g x - g b‖ + ‖g b - g y‖ := by
    calc ‖g x - g y‖ = ‖(g x - g b) + (g b - g y)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [t1] at e1
  rw [t2] at e2
  rw [t3]
  have hsum : C * (y - x) = C * (b - x) + C * (y - b) := by ring
  linarith
theorem ws_lip_glue {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b c C : ℝ}
    (h1 : ws_LipOn g C (Icc a b)) (h2 : ws_LipOn g C (Icc b c)) : ws_LipOn g C (Icc a c) := by
  intro x hx y hy
  rcases le_total x b with hxb | hxb <;> rcases le_total y b with hyb | hyb
  · exact h1 x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
  · exact ws_lip_glue_aux h1 h2 ⟨hx.1, hxb⟩ ⟨hyb, hy.2⟩
  · have := ws_lip_glue_aux h1 h2 ⟨hy.1, hyb⟩ ⟨hxb, hx.2⟩
    rw [norm_sub_rev, abs_sub_comm]
    exact this
  · exact h2 x ⟨hxb, hx.2⟩ y ⟨hyb, hy.2⟩
theorem ws_lip_fin {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {T C : ℝ} (S : Finset ℝ)
    (H : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T → Disjoint (Ioo x y) (S : Set ℝ) → ws_LipOn g C (Icc x y)) :
    ∀ N : ℕ, ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T → (S.filter (fun s => s ∈ Ioo x y)).card ≤ N →
      ws_LipOn g C (Icc x y) := by
  intro N
  induction N with
  | zero =>
    intro x y hx hxy hyT hc
    refine H x y hx hxy hyT ?_
    rw [Set.disjoint_left]
    intro s hs hsS
    have hmem : s ∈ S.filter (fun s => s ∈ Ioo x y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hsS, hs⟩
    have := Finset.card_pos.mpr ⟨s, hmem⟩
    omega
  | succ N ih =>
    intro x y hx hxy hyT hc
    by_cases hex : ∃ s ∈ S, s ∈ Ioo x y
    · obtain ⟨s, hsS, hs⟩ := hex
      have hsub1 : insert s (S.filter (fun u => u ∈ Ioo x s)) ⊆
          S.filter (fun u => u ∈ Ioo x y) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with h | h
        · rw [h]; exact Finset.mem_filter.mpr ⟨hsS, hs⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨h1, h2.1, h2.2.trans hs.2⟩
      have hn1 : s ∉ S.filter (fun u => u ∈ Ioo x s) :=
        fun h => lt_irrefl s (Finset.mem_filter.mp h).2.2
      have hc1 := Finset.card_le_card hsub1
      rw [Finset.card_insert_of_notMem hn1] at hc1
      have hsub2 : insert s (S.filter (fun u => u ∈ Ioo s y)) ⊆
          S.filter (fun u => u ∈ Ioo x y) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with h | h
        · rw [h]; exact Finset.mem_filter.mpr ⟨hsS, hs⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨h1, hs.1.trans h2.1, h2.2⟩
      have hn2 : s ∉ S.filter (fun u => u ∈ Ioo s y) :=
        fun h => lt_irrefl s (Finset.mem_filter.mp h).2.1
      have hc2 := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem hn2] at hc2
      exact ws_lip_glue (ih x s hx hs.1 (by linarith [hs.2]) (by omega))
        (ih s y (by linarith [hs.1]) hs.2 hyT (by omega))
    · push_neg at hex
      refine H x y hx hxy hyT ?_
      rw [Set.disjoint_left]
      intro s hs hsS
      exact hex s (Finset.mem_coe.mp hsS) hs

/-! ## Pieces: endpoints and one-sided limits -/
theorem ws_cons_gapR {T : ℝ} {J : Finset ℝ} {x : ℝ} :
    ∀ u ∈ ws_nodes T J, u ∉ Ioo x (ws_gapR T J x) :=
  fun u hu hu2 => not_lt.mpr (ws_gapR_le' hu hu2.1) hu2.2
theorem ws_cons_gapL {T : ℝ} {J : Finset ℝ} {y : ℝ} :
    ∀ u ∈ ws_nodes T J, u ∉ Ioo (ws_gapL T J y) y :=
  fun u hu hu2 => not_lt.mpr (ws_le_gapL' hu hu2.2) hu2.1
theorem ws_RS_rf {T : ℝ} {J : Finset ℝ} {δ : ℝ} (hsm : ws_small T J δ) {x y s : ℝ}
    (hx : x ∈ ws_nodes T J) (hcons : ∀ u ∈ ws_nodes T J, u ∉ Ioo x y) (hs : s ∈ Ioo x y)
    (hxJ : x ∈ J → x + δ ≤ s) : ∀ τ ∈ J, s ∉ Ico τ (τ + δ) := by
  intro τ hτ hsτ
  have hτn : τ ∈ ws_nodes T J := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hτ)
  have hτx : τ ≤ x := by
    by_contra h
    push_neg at h
    exact hcons τ hτn ⟨h, lt_of_le_of_lt hsτ.1 hs.2⟩
  rcases eq_or_lt_of_le hτx with h | h
  · have := hxJ (by rw [← h]; exact hτ)
    linarith [hsτ.2]
  · have h1 := ws_gapR_le' (T := T) (J := J) (t := τ) hx h
    have h2 := hsm τ hτ
    linarith [hsτ.2, hs.1]
theorem ws_RS_gap {p : StressParams} {J : Finset ℝ} {K : ℝ → ℝ → Fin n → ℝ → ws_Op} {δ : ℝ}
    (j : Fin n) {x y t : ℝ} (hx : x ∈ ws_nodes p.T J) (hy : y ∈ ws_nodes p.T J) (hx0 : 0 ≤ x)
    (hyT : y ≤ p.T) (hxy : x < y) (hd : ∀ s ∈ ws_nodes p.T J, s ∉ Ioo x y) (ht : t ∈ Ioo x y)
    (hrf : ∀ τ ∈ J, t ∉ Ico τ (τ + δ)) : ws_RS p.T J K δ j t = K x y j t := by
  rw [ws_RS_off (p := p) j hrf]
  obtain ⟨h1, h2⟩ := ws_gap_eq hx hy hx0 hyT hxy hd ht
  rw [h1, h2]
theorem ws_exists_c {T : ℝ} {J : Finset ℝ} {δ x y : ℝ} (hδ : 0 < δ) (hsm : ws_small T J δ)
    (hy : y ∈ ws_nodes T J) (hxy : x < y) :
    ∃ c : ℝ, x < c ∧ c < y ∧ (x ∈ J → x + δ ≤ c) := by
  by_cases hxJ : x ∈ J
  · have h1 := hsm x hxJ
    have h2 := ws_gapR_le' (T := T) (J := J) (t := x) hy hxy
    exact ⟨x + δ, by linarith, by linarith, fun _ => le_rfl⟩
  · exact ⟨(x + y) / 2, by linarith, by linarith, fun h => absurd h hxJ⟩
theorem ws_K_cont {p : StressParams} {J : Finset ℝ} {M : Fin n → ℝ → ws_Op}
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {x y : ℝ} (j : Fin n)
    (hx0 : 0 ≤ x) (hxy : x < y) (hyT : y ≤ p.T) (hd : Disjoint (Ioo x y) (J : Set ℝ)) :
    ContinuousOn (K x y j) (Icc x y) :=
  fun t ht => ((hK x y hx0 hxy hyT hd j).1 t ht).continuousWithinAt
theorem ws_cont_of_sides {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {t : ℝ}
    (hL : ContinuousWithinAt g (Iio t) t) (hR : ContinuousWithinAt g (Ioi t) t) :
    ContinuousAt g t := by
  rw [continuousAt_iff_continuous_left_right]
  exact ⟨continuousWithinAt_Iio_iff_Iic.mp hL, continuousWithinAt_Ioi_iff_Ici.mp hR⟩
theorem ws_tend_left {E : Type*} [NormedAddCommGroup E] {g F : ℝ → E} {c t : ℝ} (hc : c < t)
    (hF : ContinuousOn F (Icc c t)) (heq : ∀ s ∈ Ioo c t, g s = F s) (hval : g t = F t) :
    ContinuousWithinAt g (Iio t) t := by
  have hmem : Icc c t ∈ 𝓝[<] t := mem_of_superset (Ioo_mem_nhdsLT hc) Ioo_subset_Icc_self
  have h1 : Tendsto F (𝓝[<] t) (𝓝 (F t)) :=
    ((hF t ⟨hc.le, le_rfl⟩).mono_of_mem_nhdsWithin hmem : ContinuousWithinAt _ _ _)
  show Tendsto g (𝓝[<] t) (𝓝 (g t))
  rw [hval]
  exact Tendsto.congr' (by filter_upwards [Ioo_mem_nhdsLT hc] with s hs using (heq s hs).symm) h1
theorem ws_tend_right {E : Type*} [NormedAddCommGroup E] {g F : ℝ → E} {t c : ℝ} (hc : t < c)
    (hF : ContinuousOn F (Icc t c)) (heq : ∀ s ∈ Ioo t c, g s = F s) (hval : g t = F t) :
    ContinuousWithinAt g (Ioi t) t := by
  have hmem : Icc t c ∈ 𝓝[>] t := mem_of_superset (Ioo_mem_nhdsGT hc) Ioo_subset_Icc_self
  have h1 : Tendsto F (𝓝[>] t) (𝓝 (F t)) :=
    ((hF t ⟨le_rfl, hc.le⟩).mono_of_mem_nhdsWithin hmem : ContinuousWithinAt _ _ _)
  show Tendsto g (𝓝[>] t) (𝓝 (g t))
  rw [hval]
  exact Tendsto.congr' (by filter_upwards [Ioo_mem_nhdsGT hc] with s hs using (heq s hs).symm) h1
theorem ws_RS'_off {p : StressParams} {J : Finset ℝ} {K : ℝ → ℝ → Fin n → ℝ → ws_Op}
    {K' : ℝ → ℝ → Fin n → ℝ → ws_Op} {δ : ℝ} (j : Fin n) {t : ℝ}
    (h : ∀ τ ∈ J, t ∉ Set.Ico τ (τ + δ)) :
    ws_RS' p.T J K K' δ j t = K' (ws_gapL p.T J t) (ws_gapR p.T J t) j t := by
  unfold ws_RS'
  rw [Finset.sum_eq_zero (fun τ hτ => Set.indicator_of_notMem (s := Set.Ico τ (τ + δ)) (h τ hτ) _),
    add_zero]
section Pieces
variable [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
  {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} {δ : ℝ}
  (hPK : ws_PKer p a Cs J M M' Q) (hK : ws_PiecesOf p.T J M K K') (hδ : 0 < δ)
  (hsm : ws_small p.T J δ)
include hPK hK hδ hsm
theorem ws_RS_hasDeriv_gen (j : Fin n) {t : ℝ} (ht : t ∈ Ioo 0 p.T) (htn : t ∉ ws_nodes p.T J)
    (htd : ∀ τ ∈ J, t ≠ τ + δ) :
    HasDerivAt (ws_RS p.T J K δ j) (ws_RS' p.T J K K' δ j t) t := by
  by_cases hr : ∃ τ ∈ J, t ∈ Ioo τ (τ + δ)
  · obtain ⟨τ, hτ, hτt⟩ := hr
    exact (ws_RS_pt_ramp hPK hK hδ hsm j hτ hτt).1
  · push_neg at hr
    have hJt : t ∉ J := fun h => htn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    refine (ws_RS_pt_off hPK hK (δ := δ) j ht htn ?_).1
    intro τ hτ h
    rcases eq_or_lt_of_le h.1 with e | e
    · exact hJt (by rw [← e]; exact hτ)
    rcases eq_or_lt_of_le h.2 with e' | e'
    · exact htd τ hτ e'
    · exact hr τ hτ ⟨e, e'⟩
theorem ws_RS_Jd_val (j : Fin n) {τ : ℝ} (hτ : τ ∈ J) :
    ws_RS p.T J K δ j (τ + δ) = K τ (ws_gapR p.T J τ) j (τ + δ) := by
  have hτn : τ ∈ ws_nodes p.T J := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hτ)
  obtain ⟨-, -, -, -, -, hRn, hRt, hRT, hRgt, -⟩ :=
    ws_gap_props hPK.jumps (t := τ) ⟨(hPK.jumps τ hτ).1.le, (hPK.jumps τ hτ).2.le⟩
  have hlt : τ < ws_gapR p.T J τ := hRgt (hPK.jumps τ hτ).2
  have h1 : τ + δ < ws_gapR p.T J τ := hsm τ hτ
  have hs : τ + δ ∈ Ioo τ (ws_gapR p.T J τ) := ⟨by linarith, h1⟩
  exact ws_RS_gap j hτn hRn (hPK.jumps τ hτ).1.le hRT hlt ws_cons_gapR hs
    (ws_RS_rf hsm hτn ws_cons_gapR hs (fun _ => le_rfl))
theorem ws_RS_left_J (j : Fin n) {τ : ℝ} (hτ : τ ∈ J) :
    ContinuousWithinAt (ws_RS p.T J K δ j) (Iio τ) τ := by
  have hJ := hPK.jumps τ hτ
  have hτn : τ ∈ ws_nodes p.T J := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hτ)
  obtain ⟨hLn, hL0, -, hLlt, hLd, -, -, -, -, -⟩ :=
    ws_gap_props hPK.jumps (t := τ) ⟨hJ.1.le, hJ.2.le⟩
  have hxτ : ws_gapL p.T J τ < τ := hLlt hJ.1
  obtain ⟨c, hxc, hcτ, hcJ⟩ := ws_exists_c hδ hsm hτn hxτ
  have heq : ∀ s ∈ Ioo c τ, ws_RS p.T J K δ j s = K (ws_gapL p.T J τ) τ j s := by
    intro s hs
    have hsI : s ∈ Ioo (ws_gapL p.T J τ) τ := ⟨lt_trans hxc hs.1, hs.2⟩
    exact ws_RS_gap j hLn hτn hL0 hJ.2.le hxτ ws_cons_gapL hsI
      (ws_RS_rf hsm hLn ws_cons_gapL hsI (fun h => (hcJ h).trans hs.1.le))
  have hval : ws_RS p.T J K δ j τ = K (ws_gapL p.T J τ) τ j τ := by
    rw [ws_RS_ramp hsm j hτ (⟨le_rfl, by linarith⟩ : τ ∈ Ico τ (τ + δ)), sub_self, zero_div,
      AffineMap.lineMap_apply_zero]
    rfl
  exact ws_tend_left hcτ ((ws_K_cont hK j hL0 hxτ hJ.2.le hLd).mono (Icc_subset_Icc hxc.le le_rfl))
    heq hval
theorem ws_RS_right_J (j : Fin n) {τ : ℝ} (hτ : τ ∈ J) :
    ContinuousWithinAt (ws_RS p.T J K δ j) (Ioi τ) τ := by
  refine ws_tend_right (F := fun s => AffineMap.lineMap (ws_Lft p.T J K j τ)
    (ws_Rgt p.T J K j τ δ) ((s - τ) / δ)) (c := τ + δ) (by linarith) ?_ ?_ ?_
  · intro s _
    exact (ws_hasDeriv_lineMap (L := ws_Lft p.T J K j τ) (R := ws_Rgt p.T J K j τ δ)
      (τ := τ) (t := s) hδ.ne').continuousAt.continuousWithinAt
  · intro s hs
    exact ws_RS_ramp hsm j hτ (Set.Ioo_subset_Ico_self hs)
  · simp only [ws_RS_ramp hsm j hτ (⟨le_rfl, by linarith⟩ : τ ∈ Ico τ (τ + δ)), sub_self,
      zero_div, AffineMap.lineMap_apply_zero]
theorem ws_RS_left_Jd (j : Fin n) {τ : ℝ} (hτ : τ ∈ J) :
    ContinuousWithinAt (ws_RS p.T J K δ j) (Iio (τ + δ)) (τ + δ) := by
  refine ws_tend_left (F := fun s => AffineMap.lineMap (ws_Lft p.T J K j τ)
    (ws_Rgt p.T J K j τ δ) ((s - τ) / δ)) (c := τ) (by linarith) ?_ ?_ ?_
  · intro s _
    exact (ws_hasDeriv_lineMap (L := ws_Lft p.T J K j τ) (R := ws_Rgt p.T J K j τ δ)
      (τ := τ) (t := s) hδ.ne').continuousAt.continuousWithinAt
  · intro s hs
    exact ws_RS_ramp hsm j hτ (Set.Ioo_subset_Ico_self hs)
  · have e : (τ + δ - τ) / δ = 1 := by rw [add_sub_cancel_left, div_self hδ.ne']
    show ws_RS p.T J K δ j (τ + δ) = AffineMap.lineMap _ _ ((τ + δ - τ) / δ)
    rw [ws_RS_Jd_val hPK hK hδ hsm j hτ, e, AffineMap.lineMap_apply_one]
    rfl
theorem ws_RS_right_Jd (j : Fin n) {τ : ℝ} (hτ : τ ∈ J) :
    ContinuousWithinAt (ws_RS p.T J K δ j) (Ioi (τ + δ)) (τ + δ) := by
  have hτn : τ ∈ ws_nodes p.T J := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hτ)
  have hJ := hPK.jumps τ hτ
  obtain ⟨-, -, -, -, -, hRn, hRt, hRT, hRgt, hRd⟩ :=
    ws_gap_props hPK.jumps (t := τ) ⟨hJ.1.le, hJ.2.le⟩
  have hlt : τ < ws_gapR p.T J τ := hRgt hJ.2
  refine ws_tend_right (F := K τ (ws_gapR p.T J τ) j) (c := ws_gapR p.T J τ)
    (hsm τ hτ) ?_ ?_ (ws_RS_Jd_val hPK hK hδ hsm j hτ)
  · exact (ws_K_cont hK j hJ.1.le hlt hRT hRd).mono (Icc_subset_Icc (by linarith) le_rfl)
  · intro s hs
    have hsI : s ∈ Ioo τ (ws_gapR p.T J τ) := ⟨by linarith [hs.1], hs.2⟩
    exact ws_RS_gap j hτn hRn hJ.1.le hRT hlt ws_cons_gapR hsI
      (ws_RS_rf hsm hτn ws_cons_gapR hsI (fun _ => by linarith [hs.1]))
theorem ws_RS_right_zero (hT : 0 < p.T) (j : Fin n) :
    ContinuousWithinAt (ws_RS p.T J K δ j) (Ioi 0) 0 := by
  obtain ⟨hLn0, hL00, hL0le, -, -, hRn0, -, hR0T, hR0gt, hRd0⟩ :=
    ws_gap_props hPK.jumps (t := 0) ⟨le_rfl, hT.le⟩
  have hgl : ws_gapL p.T J 0 = 0 := le_antisymm hL0le hL00
  have hn0 : (0 : ℝ) ∈ ws_nodes p.T J := Finset.mem_insert_self _ _
  have hG : 0 < ws_gapR p.T J 0 := hR0gt hT
  refine ws_tend_right (F := K 0 (ws_gapR p.T J 0) j) (c := ws_gapR p.T J 0) hG ?_ ?_ ?_
  · exact ws_K_cont hK j le_rfl hG hR0T hRd0
  · intro s hs
    exact ws_RS_gap j hn0 hRn0 le_rfl hR0T hG ws_cons_gapR hs
      (ws_RS_rf hsm hn0 ws_cons_gapR hs (fun h => absurd (hPK.jumps 0 h).1 (lt_irrefl 0)))
  · have hrf0 : ∀ τ ∈ J, (0 : ℝ) ∉ Ico τ (τ + δ) :=
      fun τ hτ h => absurd h.1 (not_le.mpr (hPK.jumps τ hτ).1)
    rw [ws_RS_off (p := p) j hrf0, hgl]
theorem ws_RS_left_T (hT : 0 < p.T) (j : Fin n) :
    ContinuousWithinAt (ws_RS p.T J K δ j) (Iio p.T) p.T := by
  have hTn : p.T ∈ ws_nodes p.T J := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨hLnT, hL0T, -, hLltT, hLdT, -, hTle, hgrTle, -, -⟩ :=
    ws_gap_props hPK.jumps (t := p.T) ⟨hT.le, le_rfl⟩
  have hgrT : ws_gapR p.T J p.T = p.T := le_antisymm hgrTle hTle
  have hxT : ws_gapL p.T J p.T < p.T := hLltT hT
  obtain ⟨c, hxc, hcT, hcJ⟩ := ws_exists_c hδ hsm hTn hxT
  refine ws_tend_left (F := K (ws_gapL p.T J p.T) p.T j) (c := c) hcT ?_ ?_ ?_
  · exact (ws_K_cont hK j hL0T hxT le_rfl hLdT).mono (Icc_subset_Icc hxc.le le_rfl)
  · intro s hs
    have hsI : s ∈ Ioo (ws_gapL p.T J p.T) p.T := ⟨lt_trans hxc hs.1, hs.2⟩
    exact ws_RS_gap j hLnT hTn hL0T le_rfl hxT ws_cons_gapL hsI
      (ws_RS_rf hsm hLnT ws_cons_gapL hsI (fun h => (hcJ h).trans hs.1.le))
  · have hrfT : ∀ τ ∈ J, p.T ∉ Ico τ (τ + δ) := fun τ hτ h =>
      absurd h.2 (not_lt.mpr (((hsm τ hτ).le).trans (ws_gapR_le' hTn (hPK.jumps τ hτ).2)))
    rw [ws_RS_off (p := p) j hrfT, hgrT]
theorem ws_RS_cont (hT : 0 < p.T) (j : Fin n) :
    ContinuousOn (ws_RS p.T J K δ j) (Icc 0 p.T) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    exact (continuousWithinAt_Ioi_iff_Ici.mp (ws_RS_right_zero hPK hK hδ hsm hT j)).mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le ht.2 with hT' | hT'
    · rw [hT']
      exact (continuousWithinAt_Iio_iff_Iic.mp (ws_RS_left_T hPK hK hδ hsm hT j)).mono Icc_subset_Iic_self
    · apply ContinuousAt.continuousWithinAt
      by_cases hJt : t ∈ J
      · exact ws_cont_of_sides (ws_RS_left_J hPK hK hδ hsm j hJt) (ws_RS_right_J hPK hK hδ hsm j hJt)
      by_cases hJd : ∃ τ ∈ J, t = τ + δ
      · obtain ⟨τ, hτ, rfl⟩ := hJd
        exact ws_cont_of_sides (ws_RS_left_Jd hPK hK hδ hsm j hτ) (ws_RS_right_Jd hPK hK hδ hsm j hτ)
      · have ht' : t ∈ Ioo 0 p.T := ⟨h0, hT'⟩
        have htn : t ∉ ws_nodes p.T J := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h1
          · exact h0.ne' h1
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact hT'.ne h2
            · exact hJt h2
        exact (ws_RS_hasDeriv_gen hPK hK hδ hsm j ht' htn
          (fun τ hτ e => hJd ⟨τ, hτ, e⟩)).continuousAt
theorem ws_RS_bound_gen : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Fin n, ∀ t ∈ Ioo 0 p.T,
    t ∉ ws_nodes p.T J → (∀ τ ∈ J, t ≠ τ + δ) → ‖ws_RS' p.T J K K' δ j t‖ ≤ C := by
  have hB : ∀ (x y : ℝ) (j : Fin n), ∃ C : ℝ, (0 ≤ x → x < y → y ≤ p.T →
      Disjoint (Ioo x y) (J : Set ℝ) → ∀ s ∈ Icc x y, ‖K' x y j s‖ ≤ C) := by
    intro x y j
    by_cases hc : 0 ≤ x ∧ x < y ∧ y ≤ p.T ∧ Disjoint (Ioo x y) (J : Set ℝ)
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hK x y hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 j).2.1)
      exact ⟨C, fun _ _ _ _ s hs => hC s hs⟩
    · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc⟩
  choose Bf hBf using hB
  obtain ⟨C, hC⟩ := Finset.exists_le (insert 0
    ((((ws_nodes p.T J) ×ˢ (ws_nodes p.T J)) ×ˢ (Finset.univ : Finset (Fin n))).image
        (fun q => Bf q.1.1 q.1.2 q.2) ∪
      (J ×ˢ (Finset.univ : Finset (Fin n))).image
        (fun q => ‖ws_Rgt p.T J K q.2 q.1 δ - ws_Lft p.T J K q.2 q.1‖ / δ)))
  have hC0 : 0 ≤ C := hC 0 (Finset.mem_insert_self _ _)
  refine ⟨C, hC0, fun j t ht htn htd => ?_⟩
  have htJ : t ∉ J := fun h => htn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  by_cases hr : ∃ τ ∈ J, t ∈ Ioo τ (τ + δ)
  · obtain ⟨τ, hτ, hτt⟩ := hr
    have hb : ‖ws_Rgt p.T J K j τ δ - ws_Lft p.T J K j τ‖ / δ ≤ C :=
      hC _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(τ, j), Finset.mem_product.mpr ⟨hτ, Finset.mem_univ _⟩, rfl⟩)))
    rw [ws_RS'_at_ramp hsm hτ hτt j, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      ← div_eq_inv_mul]
    exact hb
  · push_neg at hr
    have hoff : ∀ τ ∈ J, t ∉ Ico τ (τ + δ) := by
      intro τ hτ h
      rcases eq_or_lt_of_le h.1 with e | e
      · exact htJ (by rw [← e]; exact hτ)
      · exact hr τ hτ ⟨e, h.2⟩
    rw [ws_RS'_off (p := p) j hoff]
    obtain ⟨hLn, hL0, hLt, hLlt, hLd, hRn, hRt, hRT, hRgt, hRd⟩ :=
      ws_gap_props hPK.jumps (t := t) ⟨ht.1.le, ht.2.le⟩
    have hlt : ws_gapL p.T J t < ws_gapR p.T J t := lt_trans (hLlt ht.1) (hRgt ht.2)
    have hdis : Disjoint (Ioo (ws_gapL p.T J t) (ws_gapR p.T J t)) (J : Set ℝ) := by
      rw [Set.disjoint_left]
      intro s hs hsJ
      rcases lt_trichotomy s t with h | h | h
      · exact Set.disjoint_left.mp hLd ⟨hs.1, h⟩ hsJ
      · exact htJ (by rw [← h]; exact Finset.mem_coe.mp hsJ)
      · exact Set.disjoint_left.mp hRd ⟨h, hs.2⟩ hsJ
    have hb := hBf (ws_gapL p.T J t) (ws_gapR p.T J t) j hL0 hlt hRT hdis t ⟨hLt, hRt⟩
    exact hb.trans (hC _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨((ws_gapL p.T J t, ws_gapR p.T J t), j),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hLn, hRn⟩, Finset.mem_univ _⟩, rfl⟩))))
theorem ws_RS_ac (hT : 0 < p.T) (j : Fin n) :
    AbsolutelyContinuousOnInterval (ws_RS p.T J K δ j) 0 p.T := by
  obtain ⟨C, hC0, hbd⟩ := ws_RS_bound_gen hPK hK hδ hsm
  set S : Finset ℝ := ws_nodes p.T J ∪ J.image (fun τ => τ + δ) with hS
  have hglob : ws_LipOn (ws_RS p.T J K δ j) C (Icc 0 p.T) := by
    refine ws_lip_fin S (g := ws_RS p.T J K δ j) (C := C) ?_ _ 0 p.T le_rfl hT le_rfl le_rfl
    intro x y hx hxy hyT hdis
    have hcont : ContinuousOn (ws_RS p.T J K δ j) (Icc x y) :=
      (ws_RS_cont hPK hK hδ hsm hT j).mono (Icc_subset_Icc hx hyT)
    apply ws_lip_closure hxy hcont
    have hfree : ∀ w ∈ Ioo x y, w ∉ S := fun w hw hwS =>
      Set.disjoint_left.mp hdis hw (Finset.mem_coe.mpr hwS)
    have hnode : ∀ w ∈ Ioo x y, w ∉ ws_nodes p.T J := fun w hw h =>
      hfree w hw (Finset.mem_union_left _ h)
    have hdn : ∀ w ∈ Ioo x y, ∀ τ ∈ J, w ≠ τ + δ := fun w hw τ hτ e =>
      hfree w hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨τ, hτ, e.symm⟩))
    have hw0 : ∀ w ∈ Ioo x y, w ∈ Ioo 0 p.T := fun w hw =>
      ⟨lt_of_le_of_lt hx hw.1, lt_of_lt_of_le hw.2 hyT⟩
    have hpt : ∀ w ∈ Ioo x y, HasDerivWithinAt (ws_RS p.T J K δ j) (ws_RS' p.T J K K' δ j w)
        (Ioo x y) w := fun w hw =>
      (ws_RS_hasDeriv_gen hPK hK hδ hsm j (hw0 w hw) (hnode w hw) (hdn w hw)).hasDerivWithinAt
    have hbound : ∀ w ∈ Ioo x y, ‖ws_RS' p.T J K K' δ j w‖ ≤ C := fun w hw =>
      hbd j w (hw0 w hw) (hnode w hw) (hdn w hw)
    intro u hu v hv
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hpt hbound (convex_Ioo x y) hv hu
    rw [Real.norm_eq_abs] at key
    exact key
  have hLip : LipschitzOnWith (C.toNNReal) (ws_RS p.T J K δ j) (Icc 0 p.T) :=
    LipschitzOnWith.of_dist_le' (fun x hx y hy => by
      rw [dist_eq_norm, Real.dist_eq]
      exact hglob x hx y hy)
  exact LipschitzOnWith.absolutelyContinuousOnInterval (by rw [Set.uIcc_of_le hT.le]; exact hLip)
end Pieces
theorem ws_RS_ker [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (hδ : 0 < δ) (hT : 0 < p.T)
    (hsm : ws_small p.T J δ) :
    ws_Ker p a Cs (ws_RS p.T J K δ) (ws_RS' p.T J K K' δ) (ws_Rd p.T J K Q δ) :=
  { nonneg := hPK.nonneg
    symm := fun j t ht x y => ws_RS_symm hPK hK hδ hT hsm j t ht x y
    bound := fun j t ht => ws_RS_bound hPK hK hδ hT hsm j t ht
    ac := fun j => ws_RS_ac hPK hK hδ hsm hT j
    deriv := fun j => ws_RS_deriv hPK hK hδ hT hsm j
    Qint := fun j => ws_Rd_integrable hPK hK hδ hsm j
    Q0 := fun j t => ws_Rd_nonneg hPK hK hδ hsm j t }
end ChaosF.Proofs
