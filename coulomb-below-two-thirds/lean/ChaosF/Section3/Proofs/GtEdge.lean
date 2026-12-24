module

public import ChaosF.Section3.GroupsDefs
public import ChaosF.Section3.Proofs.GtChain
public import ChaosF.Section3.Proofs.GvFinalMeas
public import ChaosF.Section3.Proofs.GvLinkCover
public import ChaosF.Section3.Proofs.MeetProb

/-! # Edges of the groups: symmetry, measurability and group sizes (`GtEdge`)

The relations `Meet` and `Linked` are symmetric.  The sets of pairs `{p | Meet .. p.1 p.2}` and
`{p | Linked .. p.1 p.2}` are measurable (closed for the Meet part, by the compact time slab of
`Meet`).  The chains of `gg_pair_seq` lie in the groups of their first and last label, so their
length is bounded by the sizes of those groups. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma gt_meet_comm (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ r V : ℝ) (z z' : Phase) :
    Meet φ N t₀ r V z z' ↔ Meet φ N t₀ r V z' z := by
  unfold Meet
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩

lemma gt_linked_comm (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ : ℝ) (z z' : Phase) :
    Linked φ N t₀ z z' ↔ Linked φ N t₀ z' z := by
  unfold Linked
  constructor
  · rintro (⟨h1, h2⟩ | h | h)
    · exact Or.inl ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
    · exact Or.inr (Or.inl ((gt_meet_comm φ N t₀ _ _ z z').1 h))
    · exact Or.inr (Or.inr ((gt_meet_comm φ N t₀ _ _ z z').1 h))
  · rintro (⟨h1, h2⟩ | h | h)
    · exact Or.inl ⟨by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
    · exact Or.inr (Or.inl ((gt_meet_comm φ N t₀ _ _ z' z).1 h))
    · exact Or.inr (Or.inr ((gt_meet_comm φ N t₀ _ _ z' z).1 h))

/-- The Meet relation on a compact slab of times is a closed condition of the pair. -/
lemma gt_meet_closed (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ paddedWindow T pad)
    (I : Set ℝ) (hI : IsCompact I) (hwin : ∀ u ∈ I, t₀ + u ∈ paddedWindow T pad) (r V : ℝ) :
    IsClosed {p : Phase × Phase | ∃ u ∈ I, ‖(ref φ t₀ u p.1).1 - (ref φ t₀ u p.2).1‖ ≤ r ∧
      ‖(ref φ t₀ u p.1).2 - (ref φ t₀ u p.2).2‖ ≤ V} := by
  have hR := gz_ref_cont T pad f φ hφ t₀ ht₀ I hwin
  have hc1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => ((q.1, q.2.1) : ℝ × Phase)) (I ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hc2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => ((q.1, q.2.2) : ℝ × Phase)) (I ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hm1 : MapsTo (fun q : ℝ × (Phase × Phase) => ((q.1, q.2.1) : ℝ × Phase)) (I ×ˢ univ) (I ×ˢ univ) :=
    fun q hq => ⟨hq.1, trivial⟩
  have hm2 : MapsTo (fun q : ℝ × (Phase × Phase) => ((q.1, q.2.2) : ℝ × Phase)) (I ×ˢ univ) (I ×ˢ univ) :=
    fun q hq => ⟨hq.1, trivial⟩
  have hA := (ContinuousOn.comp hR hc1 hm1)
  have hB := (ContinuousOn.comp hR hc2 hm2)
  have hF : ContinuousOn (fun q : ℝ × (Phase × Phase) => ‖(ref φ t₀ q.1 q.2.1).1 - (ref φ t₀ q.1 q.2.2).1‖)
      (I ×ˢ univ) := ((hA.fst).sub (hB.fst)).norm
  have hG : ContinuousOn (fun q : ℝ × (Phase × Phase) => ‖(ref φ t₀ q.1 q.2.1).2 - (ref φ t₀ q.1 q.2.2).2‖)
      (I ×ˢ univ) := ((hA.snd).sub (hB.snd)).norm
  have hCl := (gz_cont_closed I hI.isClosed _ hF r).inter (gz_cont_closed I hI.isClosed _ hG V)
  have key := gz_image_snd_closed I hI _ hCl (fun q hq => hq.1.1)
  convert key using 1
  ext p
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨(u, p), ⟨⟨hu, h1⟩, ⟨hu, h2⟩⟩, rfl⟩
  · rintro ⟨⟨u, q⟩, ⟨⟨hu, h1⟩, ⟨_, h2⟩⟩, rfl⟩
    exact ⟨u, hu, h1, h2⟩

/-- The Meet relation is a measurable set of pairs, when the slab lies in the padded window. -/
lemma gt_meet_measurable (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N : ℕ) (hH : 2 * sc eH N < pad) (r V : ℝ) :
    MeasurableSet {p : Phase × Phase | Meet φ N t₀ r V p.1 p.2} := by
  have hpt : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hwin : ∀ u ∈ Icc 0 (2 * sc eH N), t₀ + u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [ht₀.1, hu.1], by linarith [ht₀.2, hu.2]⟩
  exact (gt_meet_closed T pad f φ hφ t₀ hpt (Icc 0 (2 * sc eH N)) isCompact_Icc hwin (10 * r) (20 * V)).measurableSet

/-- The linked pairs form a measurable set of pairs. -/
lemma gt_linked_measurable (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N : ℕ) (hH : 2 * sc eH N < pad) :
    MeasurableSet {p : Phase × Phase | Linked φ N t₀ p.1 p.2} := by
  have hm1 : Measurable (fun p : Phase × Phase => ‖p.1.1 - p.2.1‖) := by fun_prop
  have hm2 : Measurable (fun p : Phase × Phase => ‖p.1.2 - p.2.2‖) := by fun_prop
  have hA : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 200 * sc (eH + eWr) N ∧
      ‖p.1.2 - p.2.2‖ ≤ 100 * sc eWr N} :=
    (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)
  have hB := gt_meet_measurable T pad f φ hφ hpad hT t₀ ht₀ N hH (sc ebs N) (sc eUm N)
  have hC := gt_meet_measurable T pad f φ hφ hpad hT t₀ ht₀ N hH (sc (eB EStar) N) (sc eU N)
  exact hA.union (hB.union hC)

/-- Labels `z t`, `t ∈ s`, reachable from `i` and distinct, lie in the group of `i`. -/
lemma gt_card_le_group {N M : ℕ} {G : SimpleGraph (Fin N)} (i : Fin N) (z : Fin M → Fin N)
    (hz : Function.Injective z) (s : Finset ℕ) (hs : ∀ t ∈ s, t < M)
    (hr : ∀ t (h : t < M), t ∈ s → G.Reachable i (z ⟨t, h⟩)) :
    s.card ≤ (Finset.univ.filter fun j => G.Reachable i j).card := by
  let zz : ℕ → Fin N := fun t => if h : t < M then z ⟨t, h⟩ else i
  have hzz : ∀ t (h : t < M), zz t = z ⟨t, h⟩ := fun t h => by simp only [zz, dif_pos h]
  refine Finset.card_le_card_of_injOn zz ?_ ?_
  · intro t ht
    have h := hs t (Finset.mem_coe.1 ht)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hzz t h]
    exact hr t h (Finset.mem_coe.1 ht)
  · intro t ht t' ht' heq
    have h1 := hs t (Finset.mem_coe.1 ht)
    have h2 := hs t' (Finset.mem_coe.1 ht')
    rw [hzz t h1, hzz t' h2] at heq
    have := congrArg Fin.val (hz heq)
    simpa using this

/-! ### Arithmetic of the scales -/

lemma gt_sc_add (a b : ℝ) (N : ℕ) (hN : 1 ≤ N) : sc (a + b) N = sc a N * sc b N := by
  unfold sc
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN)
  exact Real.rpow_add hN0 a b

lemma gt_sc_nat_mul (a : ℝ) (k : ℕ) (N : ℕ) : (sc a N) ^ k = sc ((k : ℝ) * a) N := by
  unfold sc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  ring_nf

lemma gt_sc_le (a b : ℝ) (N : ℕ) (hN : 1 ≤ N) (h : a ≤ b) : sc a N ≤ sc b N := by
  unfold sc
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

lemma gt_sc_pos (a : ℝ) (N : ℕ) (hN : 1 ≤ N) : 0 < sc a N := by
  unfold sc
  exact Real.rpow_pos_of_pos (by exact_mod_cast (lt_of_lt_of_le one_pos hN)) a

lemma gt_sc_le_one (a : ℝ) (N : ℕ) (hN : 1 ≤ N) (h : a ≤ 0) : sc a N ≤ 1 := by
  unfold sc
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) h

lemma gt_eP_pos : 0 < eP := by unfold eP eta; norm_num

lemma gt_EStar_pos : 0 < EStar := by unfold EStar; norm_num

/-- The numerical inequality behind the Meet bounds of the levels: `2 E_* P ≤ e_U + e_H - e_b`. -/
lemma gt_level_num : 2 * EStar * eP ≤ eU + eH - eb := by
  unfold EStar eP eU eH eb eta; norm_num

lemma gt_eU_nonpos : eU ≤ 0 := by unfold eU eta; norm_num

lemma gt_ebs_le : ebs ≤ eU + eH := by unfold ebs eU eH eta; norm_num

/-- The exponent of the Meet bound of a level `g`. -/
lemma gt_expo_le (g g' : ℝ) (h : g ≤ g') : eH + 2 * (eb + g' * eP) + 4 * (eU - g' * eP) ≤
    eH + 2 * (eb + g * eP) + 4 * (eU - g * eP) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) gt_eP_pos.le]

/-! ### The levels `[0, E_*]` form a finite set of polynomial size -/

/-- The finite set of levels: the five special ones and the dyadic ones `P^g = 2^l`. -/
noncomputable def gt_levelFin (N : ℕ) : Finset ℝ :=
  ({0, cStar, lStar, aStar, EStar} : Finset ℝ) ∪
    (Finset.range (⌊EStar * eP * Real.log N / Real.log 2⌋₊ + 1)).image
      (fun l : ℕ => (l : ℝ) * Real.log 2 / (eP * Real.log N))

lemma gt_log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma gt_log_N_pos (N : ℕ) (hN : 2 ≤ N) : 0 < Real.log N := by
  apply Real.log_pos
  exact_mod_cast (lt_of_lt_of_le one_lt_two hN)

lemma gt_isLevel_mem (N : ℕ) (hN : 2 ≤ N) (g : ℝ) (hg : IsLevel N g) : g ∈ gt_levelFin N := by
  obtain ⟨hgI, hcase⟩ := hg
  rcases hcase with hs | ⟨l, hl⟩
  · unfold gt_levelFin
    rw [Finset.mem_union]
    left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with h | h | h | h | h <;> simp [h]
  · unfold gt_levelFin
    rw [Finset.mem_union]
    right
    rw [Finset.mem_image]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le two_pos hN)
    have hlogN := gt_log_N_pos N hN
    have hlog : g * eP * Real.log N = l * Real.log 2 := by
      have h1 := congrArg Real.log hl
      unfold sc at h1
      rw [Real.log_rpow hN0, Real.log_pow] at h1
      linarith
    have hgl : (l : ℝ) * Real.log 2 ≤ EStar * eP * Real.log N := by
      have : g * eP * Real.log N ≤ EStar * eP * Real.log N := by
        have := mul_le_mul_of_nonneg_right hgI.2 (mul_nonneg gt_eP_pos.le hlogN.le)
        linarith
      linarith
    have hlM : (l : ℝ) ≤ EStar * eP * Real.log N / Real.log 2 := (le_div_iff₀ gt_log_two_pos).2 hgl
    refine ⟨l, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_floor hlM)
    · have hden : eP * Real.log N ≠ 0 := (mul_pos gt_eP_pos hlogN).ne'
      rw [div_eq_iff hden]
      linear_combination (-1 : ℝ) * hlog

lemma gt_levelFin_bounds (N : ℕ) (hN : 2 ≤ N) (g : ℝ) (hg : g ∈ gt_levelFin N) :
    0 ≤ g ∧ g ≤ EStar := by
  unfold gt_levelFin at hg
  rw [Finset.mem_union] at hg
  rcases hg with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have hc1 : (0 : ℝ) < cStar := by unfold cStar; norm_num
    have hc2 : cStar ≤ EStar := by unfold cStar EStar; norm_num
    have hl1 : (0 : ℝ) < lStar := by unfold lStar; norm_num
    have hl2 : lStar ≤ EStar := by unfold lStar EStar; norm_num
    have ha1 : (0 : ℝ) < aStar := by unfold aStar; norm_num
    have ha2 : aStar ≤ EStar := by unfold aStar EStar; norm_num
    rcases h with h | h | h | h | h <;> rw [h] <;> constructor <;> linarith [gt_EStar_pos]
  · rw [Finset.mem_image] at h
    obtain ⟨l, hl, rfl⟩ := h
    have hlogN := gt_log_N_pos N hN
    have hpos : 0 < eP * Real.log N := mul_pos gt_eP_pos hlogN
    have hM0 : 0 ≤ EStar * eP * Real.log N / Real.log 2 :=
      div_nonneg (mul_nonneg (mul_nonneg gt_EStar_pos.le gt_eP_pos.le) hlogN.le) gt_log_two_pos.le
    have hl' : l ≤ ⌊EStar * eP * Real.log N / Real.log 2⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hlM : (l : ℝ) ≤ EStar * eP * Real.log N / Real.log 2 :=
      le_trans (Nat.cast_le.2 hl') (Nat.floor_le hM0)
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg l) gt_log_two_pos.le) hpos.le
    · rw [div_le_iff₀ hpos]
      have := (le_div_iff₀ gt_log_two_pos).1 hlM
      linarith

/-- **Sizes of the groups of a pair chain.** The first part of the chain of `gg_pair_seq` lies in the
group of `i`, the second part in the group of `k`. -/
theorem gt_pair_group_cards {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (D : Fin N → Fin N → Prop) (hDs : ∀ a b, D a b → D b a)
    (hDG : ∀ a b, D a b → (linkGraph φ t₀ Z).Adj a b)
    (i j k p p' : Fin N) (hij : (linkGraph φ t₀ Z).Reachable i j) (hk : ¬ (linkGraph φ t₀ Z).Reachable i k)
    (hpr : (linkGraph φ t₀ Z).Reachable k p) (hD : D p p') (hpp : p ≠ p') :
    ∃ l n : ℕ, l + 1 ≤ (group φ t₀ Z i).card ∧ n + 2 ≤ (group φ t₀ Z k).card := by
  obtain ⟨l, n, z, hinj, h0, hreachI, hreachK, _⟩ :=
    gg_pair_seq (linkGraph φ t₀ Z) D hDs hDG i j k p p' hij hk hpr hD hpp
  refine ⟨l, n, ?_, ?_⟩
  · have := gt_card_le_group (G := linkGraph φ t₀ Z) i z hinj (Finset.range (l + 1))
      (fun t ht => by simp at ht; omega)
      (fun t h ht => hreachI ⟨t, h⟩ (by simp at ht; simp; omega))
    simpa [group] using this
  · have := gt_card_le_group (G := linkGraph φ t₀ Z) k z hinj (Finset.Ico (l + 1) (l + n + 2 + 1))
      (fun t ht => by simp at ht; omega)
      (fun t h ht => hreachK ⟨t, h⟩ (by simp at ht; simp; omega))
    have hc : (Finset.Ico (l + 1) (l + n + 2 + 1)).card = n + 2 := by simp; omega
    rw [hc] at this
    unfold group
    exact this

/-- **Size of the group of a path.** -/
theorem gt_path_group_card {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (D : Fin N → Fin N → Prop) (hDs : ∀ a b, D a b → D b a)
    (hDG : ∀ a b, D a b → (linkGraph φ t₀ Z).Adj a b)
    (i j k : Fin N) (hr : (linkGraph φ t₀ Z).Reachable i j) (hjk : j ≠ k) (hD : D j k) :
    ∃ n : ℕ, n + 2 ≤ (group φ t₀ Z i).card := by
  obtain ⟨n, x, hinj, _, _, _, hreach⟩ := gg_path (linkGraph φ t₀ Z) D hDs hDG i j k hr hjk hD
  refine ⟨n, ?_⟩
  have := gt_card_le_group (G := linkGraph φ t₀ Z) i x hinj (Finset.range (n + 2))
    (fun t ht => by simp at ht; omega) (fun t h _ => hreach ⟨t, h⟩)
  simpa [group] using this

end ChaosF.Proofs
