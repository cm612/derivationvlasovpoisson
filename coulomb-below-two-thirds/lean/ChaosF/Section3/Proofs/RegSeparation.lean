module

public import ChaosF.Gen.Defs
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section2.Proofs.VirialSoftened

/-! # Part F, Section 3: separation of the labels (FILE 3, prefix `rs_`)

Initial relative speeds of labels in distinct groups, and of labels of one group at a level. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma rs_sc_mul (a b : ℝ) (n : ℕ) (hn : 1 ≤ n) : sc a n * sc b n = sc (a + b) n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sc
  exact (Real.rpow_add hn0 a b).symm

lemma rs_sc_pos (a : ℝ) (n : ℕ) (hn : 1 ≤ n) : 0 < sc a n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sc
  exact Real.rpow_pos_of_pos hn0 a

lemma rs_tri {E : Type*} [NormedAddCommGroup E] (p q a b : E) :
    ‖a - b‖ ≤ ‖p - q‖ + ‖p - a‖ + ‖q - b‖ := by
  have e : a - b = (p - q) - (p - a) + (q - b) := by abel
  rw [e]
  have := norm_sub_le (p - q) (p - a)
  have := norm_add_le ((p - q) - (p - a)) (q - b)
  linarith

lemma rs_guard_bound (k : Cls) (n : ℕ) (hn : 1 ≤ n) :
    S3.guard n k ≤ 4 * sc (eD EStar) n + sc eds n := by
  have hD : 0 ≤ sc (eD EStar) n := (rs_sc_pos _ n hn).le
  have hs : 0 ≤ sc eds n := (rs_sc_pos _ n hn).le
  by_cases hk : k = Cls.secondary
  · subst hk
    show sc eds n ≤ 4 * sc (eD EStar) n + sc eds n
    linarith
  · have := rg_guard_nonsec_le n hn k hk
    linarith

lemma rs_guard_nonsec (k : Cls) (n : ℕ) (hn : 1 ≤ n) (hk : k ≠ Cls.secondary) :
    S3.guard n k ≤ 4 * sc (eD EStar) n :=
  rg_guard_nonsec_le n hn k hk

/-- The reference positions are close to the actual ones, up to the position errors. -/
lemma rs_bar_dist (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) {u : ℝ} (hu : u ∈ Icc 0 D.tf) (i j : Fin N)
    (hi : u ≤ H.entry D i) (hj : u ≤ H.entry D j) :
    ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ ‖(D.γ u i).1 - (D.γ u j).1‖
      + 2 * sc eH N * S3.guard N (D.kind i) + 2 * sc eH N * S3.guard N (D.kind j) := by
  have h1 := rg_position_clause D H hH hD hpad u hu i hi
  have h2 := rg_position_clause D H hH hD hpad u hu j hj
  have := rs_tri (D.γ u i).1 (D.γ u j).1 (D.bar u i).1 (D.bar u j).1
  linarith

/-- Two labels of different groups are not linked at the start. -/
lemma rs_not_linked (D : Block N) (i j : Fin N) (hji : j ∉ D.grp i) :
    ¬ S3.Linked D.φ N D.t₀ (D.γ 0 i) (D.γ 0 j) := by
  intro hL
  apply hji
  show j ∈ S3.group D.φ D.t₀ (D.γ 0) i
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  by_cases hij : i = j
  · subst hij
    exact SimpleGraph.Reachable.refl _
  · have hadj : (S3.linkGraph D.φ D.t₀ (D.γ 0)).Adj i j := by
      unfold S3.linkGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hij, Or.inl hL⟩
    exact hadj.reachable

/-- The linked criteria, negated. -/
lemma rs_not_linked_parts {z z' : Phase} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ)
    (h : ¬ S3.Linked φ N t₀ z z') :
    ¬ S3.Meet φ N t₀ (sc ebs N) (sc eUm N) z z' ∧ ¬ S3.Meet φ N t₀ (sc (eB EStar) N) (sc eU N) z z' := by
  unfold S3.Linked at h
  simp only [not_or] at h
  exact ⟨h.2.1, h.2.2⟩

/-- A reference pair which does not meet at the given radius and speed has a large reference relative speed. -/
lemma rs_speed_of_not_meet (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (hC : BaseData T pad Cf cf f) {u : ℝ} (hu : u ∈ Icc 0 D.tf) (i j : Fin N) {r V : ℝ}
    (hNM : ¬ S3.Meet D.φ N D.t₀ r V (D.γ 0 i) (D.γ 0 j))
    (hd : ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ 10 * r) :
    20 * V - 2 * (Cf * u) ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
  have hm : 20 * V < ‖(D.bar u i).2 - (D.bar u j).2‖ := by
    by_contra h
    push_neg at h
    exact hNM ⟨u, ⟨hu.1, hu.2.trans hD.range.2⟩, hd, h⟩
  have hi' := rg_bar_vel_change D hD hpad hC i hu
  have hj' := rg_bar_vel_change D hD hpad hC j hu
  rw [rg_bar_zero D hD hpad i] at hi'
  rw [rg_bar_zero D hD hpad j] at hj'
  have e : (D.bar u i).2 - (D.bar u j).2 - ((D.γ 0 i).2 - (D.γ 0 j).2)
      = ((D.bar u i).2 - (D.γ 0 i).2) - ((D.bar u j).2 - (D.γ 0 j).2) := by abel
  have hc : ‖(D.bar u i).2 - (D.bar u j).2 - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤ 2 * (Cf * u) := by
    rw [e]
    have := norm_sub_le ((D.bar u i).2 - (D.γ 0 i).2) ((D.bar u j).2 - (D.γ 0 j).2)
    linarith
  have := norm_sub_norm_le ((D.bar u i).2 - (D.bar u j).2) ((D.γ 0 i).2 - (D.γ 0 j).2)
  linarith

lemma rs_self_mem (D : Block N) (i : Fin N) : i ∈ S3.group D.φ D.t₀ (D.γ 0) i :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩

lemma rs_notin_O (D : Block N) (H : Entries N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N}
    (hj : u < H.entry D j) : j ∉ D.O := by
  intro hO
  unfold Entries.entry at hj
  rw [if_pos hO] at hj
  linarith [hu.1]

/-- The classes of a label of primary class. -/
lemma rs_primary_parts (D : Block N) (i : Fin N) (h : D.kind i = Cls.primary) :
    ¬ S3.Secondary D.φ D.t₀ (D.γ 0) i ∧ ¬ S3.DirectMedium D.φ D.t₀ (D.γ 0) i ∧
      ¬ S3.AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O i := by
  have h' : cls D.φ D.t₀ (D.γ 0) D.m₀ D.O i = Cls.primary := h
  by_cases hs : S3.Secondary D.φ D.t₀ (D.γ 0) i
  · rw [cls, if_pos hs] at h'
    simp at h'
  · by_cases hdm : S3.DirectMedium D.φ D.t₀ (D.γ 0) i ∨ S3.AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O i
    · rw [cls, if_neg hs, if_pos hdm] at h'
      simp at h'
    · exact ⟨hs, fun hd => hdm (Or.inl hd), fun ha => hdm (Or.inr ha)⟩

lemma rs_medium_not_secondary (D : Block N) (i : Fin N) (h : D.kind i = Cls.medium) :
    ¬ S3.Secondary D.φ D.t₀ (D.γ 0) i := by
  intro hs
  have h' : cls D.φ D.t₀ (D.γ 0) D.m₀ D.O i = Cls.medium := h
  rw [cls, if_pos hs] at h'
  simp at h'

lemma rs_cls_secondary (D : Block N) (i : Fin N) (h : D.kind i = Cls.secondary) :
    S3.Secondary D.φ D.t₀ (D.γ 0) i := by
  by_contra hs
  have h' : cls D.φ D.t₀ (D.γ 0) D.m₀ D.O i = Cls.secondary := h
  rw [cls, if_neg hs] at h'
  split_ifs at h' <;> simp at h'

/-- The relative velocity of the reference paths differs from the initial one by at most `2 Cf u`. -/
lemma rs_relvel_close (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (hC : BaseData T pad Cf cf f) {u : ℝ} (hu : u ∈ Icc 0 D.tf) (i j : Fin N) :
    ‖(D.bar u i).2 - (D.bar u j).2 - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤ 2 * (Cf * u) := by
  have hi' := rg_bar_vel_change D hD hpad hC i hu
  have hj' := rg_bar_vel_change D hD hpad hC j hu
  rw [rg_bar_zero D hD hpad i] at hi'
  rw [rg_bar_zero D hD hpad j] at hj'
  have e : (D.bar u i).2 - (D.bar u j).2 - ((D.γ 0 i).2 - (D.γ 0 j).2)
      = ((D.bar u i).2 - (D.γ 0 i).2) - ((D.bar u j).2 - (D.γ 0 j).2) := by abel
  rw [e]
  have := norm_sub_le ((D.bar u i).2 - (D.γ 0 i).2) ((D.bar u j).2 - (D.γ 0 j).2)
  linarith

/-- Reference distance bound for labels of distinct groups, with the non-secondary guards. -/
lemma rs_dist_nonsec (T pad : ℝ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad →
      H.IsHistory D → ∀ {u : ℝ}, u ∈ Icc 0 D.tf → ∀ i j : Fin n,
      D.kind i ≠ Cls.secondary → D.kind j ≠ Cls.secondary →
      u ≤ H.entry D i → u ≤ H.entry D j → ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb n →
      ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ 10 * sc (eB EStar) n := by
  have hA : eH + eD EStar < eB EStar := by
    simp only [eH, eD, ed0, eP, EStar, eB, eb, eta]
    norm_num
  have hAb : eb ≤ eB EStar := by
    simp only [eb, eB, EStar, eP, eta]
    norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small (eH + eD EStar) (eB EStar) 16 9 hA (by norm_num) (by norm_num)
  refine ⟨max N₁ 1, fun f n hn D H hD hpad hH u hu i j hki hkj hi hj hd => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have e1 := h1 n ((le_max_left _ _).trans hn)
  have hbd := rs_bar_dist D H hH hD hpad hu i j hi hj
  have hs := rs_sc_pos eH n hn1
  have g1 := mul_le_mul_of_nonneg_left (rs_guard_nonsec (D.kind i) n hn1 hki) (by linarith : (0:ℝ) ≤ 2 * sc eH n)
  have g2 := mul_le_mul_of_nonneg_left (rs_guard_nonsec (D.kind j) n hn1 hkj) (by linarith : (0:ℝ) ≤ 2 * sc eH n)
  have p1 := rs_sc_mul eH (eD EStar) n hn1
  have hsb : sc eb n ≤ sc (eB EStar) n := rg_sc_le hAb n hn1
  nlinarith

/-- Reference distance bound for labels of distinct groups, in general. -/
lemma rs_dist_general (T pad : ℝ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad →
      H.IsHistory D → ∀ {u : ℝ}, u ∈ Icc 0 D.tf → ∀ i j : Fin n,
      u ≤ H.entry D i → u ≤ H.entry D j → ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb n →
      ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ 10 * sc ebs n := by
  have hA1 : eH + eD EStar < ebs := by
    simp only [eH, eD, ed0, eP, EStar, ebs, eta]
    norm_num
  have hA2 : eH + eds < ebs := by
    simp only [eH, eds, ebs, eta]
    norm_num
  have hAb : eb ≤ ebs := by
    simp only [eb, ebs, eta]
    norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small (eH + eD EStar) ebs 16 (9 / 2) hA1 (by norm_num) (by norm_num)
  obtain ⟨N₂, h2⟩ := rg_pow_small (eH + eds) ebs 4 (9 / 2) hA2 (by norm_num) (by norm_num)
  refine ⟨max N₁ (max N₂ 1), fun f n hn D H hD hpad hH u hu i j hi hj hd => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have e1 := h1 n ((le_max_left _ _).trans hn)
  have e2 := h2 n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hbd := rs_bar_dist D H hH hD hpad hu i j hi hj
  have hs := rs_sc_pos eH n hn1
  have g1 := mul_le_mul_of_nonneg_left (rs_guard_bound (D.kind i) n hn1) (by linarith : (0:ℝ) ≤ 2 * sc eH n)
  have g2 := mul_le_mul_of_nonneg_left (rs_guard_bound (D.kind j) n hn1) (by linarith : (0:ℝ) ≤ 2 * sc eH n)
  have p1 := rs_sc_mul eH (eD EStar) n hn1
  have p2 := rs_sc_mul eH eds n hn1
  have hsb : sc eb n ≤ sc ebs n := rg_sc_le hAb n hn1
  nlinarith

/-- Labels of distinct groups, neither secondary: initial relative speed at least `sc eU`. -/
lemma rs_speed_nonsec (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad →
      H.IsHistory D → ∀ {u : ℝ}, u ∈ Icc 0 D.tf → ∀ i j : Fin n,
      D.kind i ≠ Cls.secondary → D.kind j ≠ Cls.secondary →
      u ≤ H.entry D i → u ≤ H.entry D j → ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb n → j ∉ D.grp i →
      sc eU n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
  obtain ⟨N₀, hN₀⟩ := rs_dist_nonsec T pad
  have hA : eH < eU := by
    simp only [eH, eU, eta]
    norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small eH eU (4 * max Cf 0) 19 hA (by positivity) (by norm_num)
  refine ⟨max N₀ N₁, fun f hC n hn D H hD hpad hH u hu i j hki hkj hi hj hd hjg => ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_right _ _).trans hn
  have hdist := hN₀ f n hn0 D H hD hpad hH hu i j hki hkj hi hj hd
  have hNM := (rs_not_linked_parts D.φ D.t₀ n (rs_not_linked D i j hjg)).2
  have key := rs_speed_of_not_meet D hD hpad hC hu i j hNM hdist
  have hu2 : u ≤ 2 * sc eH n := hu.2.trans hD.range.2
  have hcu : Cf * u ≤ Cf * (2 * sc eH n) := mul_le_mul_of_nonneg_left hu2 hC.C_pos.le
  have hbig := h1 n hn1
  rw [max_eq_left hC.C_pos.le] at hbig
  linarith

/-- Labels of distinct groups, one primary and one secondary: initial relative speed at least `sc eU`. -/
lemma rs_speed_prim_sec (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad →
      H.IsHistory D → ∀ {u : ℝ}, u ∈ Icc 0 D.tf → ∀ i j : Fin n,
      D.kind i = Cls.primary → D.kind j = Cls.secondary →
      u ≤ H.entry D i → u < H.entry D j → ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb n → j ∉ D.grp i →
      ∀ {K CR : ℝ} (R : RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ K CR D.O),
      sc eU n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
  obtain ⟨N₀, hN₀⟩ := rs_dist_general T pad
  have hA : eH < eU := by
    simp only [eH, eU, eta]
    norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small eH eU (4 * max Cf 0) 19 hA (by positivity) (by norm_num)
  refine ⟨max N₀ N₁, fun f hC n hn D H hD hpad hH u hu i j hki hkj hi hj hd hjg K CR R => ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_right _ _).trans hn
  have hdist := hN₀ f n hn0 D H hD hpad hH hu i j hi (le_of_lt hj) hd
  have hjO := rs_notin_O D H hu hj
  obtain ⟨hSi, hDMi, hAMi⟩ := rs_primary_parts D i hki
  have hSj := rs_cls_secondary D j hkj
  have hNM : ¬ S3.Meet D.φ n D.t₀ (sc ebs n) (sc eU n) (D.γ 0 i) (D.γ 0 j) := by
    intro hM
    exact hAMi ⟨hSi, hDMi, i, rs_self_mem D i, j, hjO, hSj, R.size j hjO, hM⟩
  have key := rs_speed_of_not_meet D hD hpad hC hu i j hNM hdist
  have hu2 : u ≤ 2 * sc eH n := hu.2.trans hD.range.2
  have hcu : Cf * u ≤ Cf * (2 * sc eH n) := mul_le_mul_of_nonneg_left hu2 hC.C_pos.le
  have hbig := h1 n hn1
  rw [max_eq_left hC.C_pos.le] at hbig
  linarith

/-- Labels of distinct groups, in general: initial relative speed at least `sc eUm`. -/
lemma rs_speed_general (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad →
      H.IsHistory D → ∀ {u : ℝ}, u ∈ Icc 0 D.tf → ∀ i j : Fin n,
      u ≤ H.entry D i → u ≤ H.entry D j → ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb n → j ∉ D.grp i →
      sc eUm n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
  obtain ⟨N₀, hN₀⟩ := rs_dist_general T pad
  have hA : eH < eUm := by
    simp only [eH, eUm, eU, lStar, eP, eta]
    norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small eH eUm (4 * max Cf 0) 19 hA (by positivity) (by norm_num)
  refine ⟨max N₀ N₁, fun f hC n hn D H hD hpad hH u hu i j hi hj hd hjg => ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := (le_max_right _ _).trans hn
  have hdist := hN₀ f n hn0 D H hD hpad hH hu i j hi hj hd
  have hNM := (rs_not_linked_parts D.φ D.t₀ n (rs_not_linked D i j hjg)).1
  have key := rs_speed_of_not_meet D hD hpad hC hu i j hNM hdist
  have hu2 : u ≤ 2 * sc eH n := hu.2.trans hD.range.2
  have hcu : Cf * u ≤ Cf * (2 * sc eH n) := mul_le_mul_of_nonneg_left hu2 hC.C_pos.le
  have hbig := h1 n hn1
  rw [max_eq_left hC.C_pos.le] at hbig
  linarith

/-- A label of primary class, or of medium class at a level in `[lStar, aStar]`, has no level meeting at that level. -/
lemma rs_no_levelmeet (D : Block N) (i : Fin N) (g : ℝ) (hlev : IsLevel N g)
    (hk : D.kind i = Cls.primary ∨ (D.kind i = Cls.medium ∧ lStar ≤ g ∧ g ≤ aStar)) :
    ¬ S3.LevelMeet D.φ D.t₀ (D.γ 0) i g := by
  intro hLM
  rcases hk with hp | ⟨hm, hl1, hl2⟩
  · obtain ⟨hS, hDM, _⟩ := rs_primary_parts D i hp
    exact hDM ⟨hS, g, hlev, hLM⟩
  · exact rs_medium_not_secondary D i hm ⟨g, hlev, hl1, hl2, hLM⟩

/-- Labels `i ≠ j` of one group at a level `g`, with the positions within `sc (eB g)`: initial relative speed at least `sc (eU - g eP)`. -/
lemma rs_speed_level (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad →
      H.IsHistory D → ∀ {u : ℝ}, u ∈ Icc 0 D.tf → ∀ i j : Fin n, i ≠ j →
      u ≤ H.entry D i → u ≤ H.entry D j → j ∈ D.grp i → ∀ g : ℝ, IsLevel n g →
      (D.kind i = Cls.primary ∨ (D.kind i = Cls.medium ∧ lStar ≤ g ∧ g ≤ aStar)) →
      ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ sc (eB g) n → ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ sc (eB g) n →
      ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc (eB g) n →
      sc (eU - g * eP) n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
  have hA : eH < eU - EStar * eP := by
    simp only [eH, eU, EStar, eP, eta]
    norm_num
  have hP : 0 ≤ eP := by
    simp only [eP, eta]
    norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small eH (eU - EStar * eP) (4 * max Cf 0) 19 hA (by positivity) (by norm_num)
  refine ⟨max N₁ 1, fun f hC n hn D H hD hpad hH u hu i j hij hi hj hjg g hlev hk hri hrj hrij => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn2 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hL := rs_no_levelmeet D i g hlev hk
  have hg : g ≤ EStar := hlev.1.2
  have hcc : eU - EStar * eP ≤ eU - g * eP := by
    have := mul_le_mul_of_nonneg_right hg hP
    linarith
  have hV := rg_sc_le hcc n hn1
  have hbig := h1 n hn2
  rw [max_eq_left hC.C_pos.le] at hbig
  have hu2 : u ≤ 2 * sc eH n := hu.2.trans hD.range.2
  have hcu : Cf * u ≤ Cf * (2 * sc eH n) := mul_le_mul_of_nonneg_left hu2 hC.C_pos.le
  have hw := rs_relvel_close D hD hpad hC hu i j
  have e : (D.bar u i).2 - (D.bar u j).2
      = ((D.γ 0 i).2 - (D.γ 0 j).2) + ((D.bar u i).2 - (D.bar u j).2 - ((D.γ 0 i).2 - (D.γ 0 j).2)) := by
    abel
  have hup0 := norm_add_le ((D.γ 0 i).2 - (D.γ 0 j).2)
    ((D.bar u i).2 - (D.bar u j).2 - ((D.γ 0 i).2 - (D.γ 0 j).2))
  rw [← e] at hup0
  by_contra hcon
  push_neg at hcon
  have hr0 : 0 ≤ sc (eB g) n := (rs_sc_pos _ n hn1).le
  have htri := rs_tri (D.γ u i).1 (D.γ u j).1 (D.bar u i).1 (D.bar u j).1
  have hd : ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ 10 * sc (eB g) n := by linarith
  have hv : ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ 20 * sc (eU - g * eP) n := by linarith
  have hu3 : u ∈ Icc 0 (2 * sc eH n) := ⟨hu.1, hu2⟩
  have hMeet : S3.Meet D.φ n D.t₀ (sc (eB g) n) (sc (eU - g * eP) n) (D.γ 0 i) (D.γ 0 j) :=
    ⟨u, hu3, hd, hv⟩
  exact hL ⟨i, rs_self_mem D i, j, hjg, hij, hMeet⟩

end ChaosF.Proofs
