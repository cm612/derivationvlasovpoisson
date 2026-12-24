module

public import ChaosF.Section3.Proofs.SparseCover

/-! # Part F, Section 3: the level `K_t` of the sparse part (bounds, monotonicity, Lipschitz, counts)

The level `level P A entry γ t z` is the supremum of the set `lvSet` of the two families of crowded centres and of the
constant `W_r`.  We prove: it lies between `W_r` and `max W_r (2 R_max)`, it is nondecreasing in `t`, it is
`1/1000`-Lipschitz in `z` for `t ≤ 2H`, and it dominates the two families; the counts of labels near a centre whose level is small
are bounded (`sl_count1`, `sl_count2`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical

variable {N : ℕ}

/-- The set of which `level` is the supremum. -/
def lvSet (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z : Phase) : Set ℝ :=
  {P.Wr} ∪ {r | ∃ V c, Crowded1 P A entry γ t V c ∧ r = V - ‖z - c‖ / 1000} ∪
    {r | ∃ V a c, Crowded2 P A entry γ t V a c ∧
      r = P.HV N V / P.H * (V - ‖((P.HV N V)⁻¹ • (P.H • z.1 + a • z.2), z.2) - c‖ / (1000 * logScale N ^ 2))}

lemma level_eq (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z : Phase) :
    level P A entry γ t z = sSup (lvSet P A entry γ t z) := rfl

lemma HV_div (P : Params) (V : ℝ) (hH : 0 < P.H) : P.HV N V / P.H = min 1 (P.R1 N / V) := by
  unfold Params.HV
  field_simp

lemma HV_pos (P : Params) (V : ℝ) (hH : 0 < P.H) (hR : 0 < P.R1 N) (hV : 0 < V) : 0 < P.HV N V := by
  unfold Params.HV
  apply mul_pos hH
  exact lt_min one_pos (div_pos hR hV)

lemma HV_le (P : Params) (V : ℝ) (hH : 0 < P.H) : P.HV N V ≤ P.H := by
  unfold Params.HV
  exact mul_le_of_le_one_right hH.le (min_le_left _ _)

lemma lv_bound (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z : Phase)
    (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) {r : ℝ} (hr : r ∈ lvSet P A entry γ t z) :
    r ≤ max P.Wr (2 * P.Rmax N) := by
  rcases hr with (hr | ⟨V, c, hc, rfl⟩) | ⟨V, a, c, hc, rfl⟩
  · rw [mem_singleton_iff] at hr
    rw [hr]
    exact le_max_left _ _
  · have hb := sp_size_bounds P N hWr hc.1
    have := norm_nonneg (z - c)
    have hV : V ≤ max P.Wr (2 * P.Rmax N) := hb.2
    linarith
  · obtain ⟨hs, -, -, -, t', ht', -, -⟩ := hc
    have hb := sp_size_bounds P N hWr hs
    have hVpos : 0 < V := lt_of_lt_of_le hWr hb.1
    have hF0 : 0 ≤ P.HV N V / P.H := div_nonneg (HV_pos P V hH hR hVpos).le hH.le
    have hF1 : P.HV N V / P.H ≤ 1 := by
      rw [HV_div P V hH]; exact min_le_left _ _
    have hd := norm_nonneg (((P.HV N V)⁻¹ • (P.H • z.1 + a • z.2), z.2) - c)
    have hK : 0 ≤ ‖((P.HV N V)⁻¹ • (P.H • z.1 + a • z.2), z.2) - c‖ / (1000 * logScale N ^ 2) :=
      div_nonneg hd (by positivity)
    have h1 : P.HV N V / P.H * (V - ‖((P.HV N V)⁻¹ • (P.H • z.1 + a • z.2), z.2) - c‖ /
        (1000 * logScale N ^ 2)) ≤ P.HV N V / P.H * V :=
      mul_le_mul_of_nonneg_left (by linarith) hF0
    have h2 : P.HV N V / P.H * V ≤ V := by nlinarith
    have hV : V ≤ max P.Wr (2 * P.Rmax N) := hb.2
    linarith [le_max_left P.Wr (2 * P.Rmax N)]

lemma lv_nonempty (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z : Phase) :
    (lvSet P A entry γ t z).Nonempty := ⟨P.Wr, Or.inl (Or.inl rfl)⟩

lemma lv_bdd (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z : Phase)
    (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) : BddAbove (lvSet P A entry γ t z) :=
  ⟨max P.Wr (2 * P.Rmax N), fun _ hr => lv_bound P A entry γ t z hWr hH hR hr⟩

/-- `W_r ≤ K_t(z)`. -/
lemma sl_ge (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z : Phase)
    (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) : P.Wr ≤ level P A entry γ t z := by
  rw [level_eq]
  exact le_csSup (lv_bdd P A entry γ t z hWr hH hR) (Or.inl (Or.inl rfl))

/-- `K_t(z) ≤ max W_r (2 R_max)`. -/
lemma sl_le (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z : Phase)
    (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) : level P A entry γ t z ≤ max P.Wr (2 * P.Rmax N) := by
  rw [level_eq]
  exact csSup_le (lv_nonempty P A entry γ t z) (fun _ hr => lv_bound P A entry γ t z hWr hH hR hr)

/-- Second family, first form: the first family dominates the level. -/
lemma sl_crowd1 (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t V : ℝ) (c : Phase)
    (z : Phase) (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) (h : Crowded1 P A entry γ t V c) :
    V - ‖z - c‖ / 1000 ≤ level P A entry γ t z := by
  rw [level_eq]
  exact le_csSup (lv_bdd P A entry γ t z hWr hH hR) (Or.inl (Or.inr ⟨V, c, h, rfl⟩))

/-- Second family, second form. -/
lemma sl_crowd2 (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t V a : ℝ) (c : Phase)
    (z : Phase) (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) (h : Crowded2 P A entry γ t V a c) :
    P.HV N V / P.H * (V - ‖((P.HV N V)⁻¹ • (P.H • z.1 + a • z.2), z.2) - c‖ / (1000 * logScale N ^ 2)) ≤
      level P A entry γ t z := by
  rw [level_eq]
  exact le_csSup (lv_bdd P A entry γ t z hWr hH hR) (Or.inr ⟨V, a, c, h, rfl⟩)

lemma crowded1_mono {P : Params} {A : Finset (Fin N)} {entry : Fin N → ℝ} {γ : ℝ → Config N} {t t' V : ℝ} {c : Phase}
    (h : t ≤ t') (hc : Crowded1 P A entry γ t V c) : Crowded1 P A entry γ t' V c := by
  obtain ⟨h1, h2, h3, t'', ht'', hcrowd⟩ := hc
  exact ⟨h1, h2, h3, t'', ⟨ht''.1, ht''.2.trans h⟩, hcrowd⟩

lemma crowded2_mono {P : Params} {A : Finset (Fin N)} {entry : Fin N → ℝ} {γ : ℝ → Config N} {t t' V a : ℝ} {c : Phase}
    (h : t ≤ t') (hc : Crowded2 P A entry γ t V a c) : Crowded2 P A entry γ t' V a c := by
  obtain ⟨h1, h2, h3, h4, t'', ht'', htt, hcrowd⟩ := hc
  exact ⟨h1, h2, h3, h4, t'', ht'', htt.trans h, hcrowd⟩

/-- The level is nondecreasing in time. -/
lemma sl_mono (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) {t t' : ℝ} (h : t ≤ t')
    (z : Phase) (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) :
    level P A entry γ t z ≤ level P A entry γ t' z := by
  rw [level_eq, level_eq]
  apply csSup_le_csSup (lv_bdd P A entry γ t' z hWr hH hR) (lv_nonempty P A entry γ t z)
  intro r hr
  rcases hr with (hr | ⟨V, c, hc, rfl⟩) | ⟨V, a, c, hc, rfl⟩
  · exact Or.inl (Or.inl hr)
  · exact Or.inl (Or.inr ⟨V, c, crowded1_mono h hc, rfl⟩)
  · exact Or.inr ⟨V, a, c, crowded2_mono h hc, rfl⟩

lemma csSup_le_add_of_forall {S T : Set ℝ} {K : ℝ} (hS : S.Nonempty) (hT : BddAbove T)
    (h : ∀ r ∈ S, ∃ r' ∈ T, r ≤ r' + K) : sSup S ≤ sSup T + K := by
  apply csSup_le hS
  intro r hr
  obtain ⟨r', hr', hle⟩ := h r hr
  linarith [le_csSup hT hr']

/-- The map `w_a(z) = ((H y + a v)/H_V, v)` of the second family. -/
noncomputable def wmap (P : Params) (N : ℕ) (V a : ℝ) (z : Phase) : Phase :=
  ((P.HV N V)⁻¹ • (P.H • z.1 + a • z.2), z.2)

/-- `w_a` is `3H/H_V`-Lipschitz for `0 ≤ a ≤ 2H`. -/
lemma w_lip (P : Params) (V a : ℝ) (hH : 0 < P.H) (hHV : 0 < P.HV N V) (ha0 : 0 ≤ a) (ha : a ≤ 2 * P.H)
    (z z' : Phase) : ‖wmap P N V a z' - wmap P N V a z‖ ≤ 3 * P.H / P.HV N V * ‖z - z'‖ := by
  have hd1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := by
    rw [Prod.norm_def, Prod.fst_sub]; exact le_max_left _ _
  have hd2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := by
    rw [Prod.norm_def, Prod.snd_sub]; exact le_max_right _ _
  have hd := norm_nonneg (z - z')
  have hinv : 0 < (P.HV N V)⁻¹ := inv_pos.2 hHV
  have hratio : 1 ≤ P.H / P.HV N V := by rw [le_div_iff₀ hHV]; linarith [HV_le (N := N) P V hH]
  have hK : 3 * P.H / P.HV N V * ‖z - z'‖ = (P.H / P.HV N V) * (3 * ‖z - z'‖) := by ring
  have e1 : ‖z'.1 - z.1‖ ≤ ‖z - z'‖ := by rw [norm_sub_rev]; exact hd1
  have e2 : ‖z'.2 - z.2‖ ≤ ‖z - z'‖ := by rw [norm_sub_rev]; exact hd2
  rw [hK, Prod.norm_def]
  apply max_le
  · have e : (wmap P N V a z' - wmap P N V a z).1 =
        (P.HV N V)⁻¹ • (P.H • (z'.1 - z.1) + a • (z'.2 - z.2)) := by
      simp only [wmap, Prod.fst_sub]
      module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
    have h3 : ‖P.H • (z'.1 - z.1) + a • (z'.2 - z.2)‖ ≤ P.H * ‖z - z'‖ + 2 * P.H * ‖z - z'‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hH, abs_of_nonneg ha0]
      have f1 := mul_le_mul_of_nonneg_left e1 hH.le
      have f2 := mul_le_mul_of_nonneg_left e2 ha0
      nlinarith
    calc (P.HV N V)⁻¹ * ‖P.H • (z'.1 - z.1) + a • (z'.2 - z.2)‖
        ≤ (P.HV N V)⁻¹ * (P.H * ‖z - z'‖ + 2 * P.H * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left h3 hinv.le
      _ = (P.H / P.HV N V) * (3 * ‖z - z'‖) := by field_simp; ring
  · have e : (wmap P N V a z' - wmap P N V a z).2 = z'.2 - z.2 := by
      simp only [wmap, Prod.snd_sub]
    rw [e]
    nlinarith

lemma R1_pos (P : Params) (hN : 2 ≤ N) (hW : 0 < P.W) : 0 < P.R1 N := by
  unfold Params.R1
  apply mul_pos _ hW
  apply Real.rpow_pos_of_pos
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- One inequality of the Lipschitz bound: `K_t(z) ≤ K_t(z') + ‖z - z'‖/1000` for `t ≤ 2H`. -/
lemma lv_half (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z z' : Phase)
    (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) (hL : 3 ≤ logScale N ^ 2) (ht : t ≤ 2 * P.H) :
    level P A entry γ t z ≤ level P A entry γ t z' + ‖z - z'‖ / 1000 := by
  rw [level_eq, level_eq]
  apply csSup_le_add_of_forall (lv_nonempty P A entry γ t z) (lv_bdd P A entry γ t z' hWr hH hR)
  intro r hr
  have hd := norm_nonneg (z - z')
  rcases hr with (hr | ⟨V, c, hc, rfl⟩) | ⟨V, a, c, hc, rfl⟩
  · rw [mem_singleton_iff] at hr
    exact ⟨P.Wr, Or.inl (Or.inl rfl), by rw [hr]; linarith⟩
  · refine ⟨V - ‖z' - c‖ / 1000, Or.inl (Or.inr ⟨V, c, hc, rfl⟩), ?_⟩
    have h1 := norm_sub_norm_le (z' - c) (z - c)
    rw [sub_sub_sub_cancel_right, norm_sub_rev z' z] at h1
    linarith
  · have hc0 := hc
    obtain ⟨hs, -, -, ⟨n, hn⟩, t', ht', ht't, -⟩ := hc0
    have hb := sp_size_bounds P N hWr hs
    have hVpos : 0 < V := lt_of_lt_of_le hWr hb.1
    have hHV : 0 < P.HV N V := HV_pos P V hH hR hVpos
    have ha0 : 0 ≤ a := by rw [hn]; exact mul_nonneg (Nat.cast_nonneg n) hHV.le
    have ha2 : a ≤ 2 * P.H := by linarith [ht'.1, ht'.2]
    set F := P.HV N V / P.H with hFdef
    have hF0 : 0 ≤ F := div_nonneg hHV.le hH.le
    have hL2 : 0 < logScale N ^ 2 := by linarith
    set K' := 1000 * logScale N ^ 2 with hK'
    have hK'pos : 0 < K' := by rw [hK']; positivity
    have hK'big : 3000 ≤ K' := by rw [hK']; nlinarith
    refine ⟨F * (V - ‖wmap P N V a z' - c‖ / K'), Or.inr ⟨V, a, c, hc, rfl⟩, ?_⟩
    show F * (V - ‖wmap P N V a z - c‖ / K') ≤ F * (V - ‖wmap P N V a z' - c‖ / K') + ‖z - z'‖ / 1000
    have hD := w_lip P V a hH hHV ha0 ha2 z z'
    have hFD : F * ‖wmap P N V a z' - wmap P N V a z‖ ≤ 3 * ‖z - z'‖ := by
      have hFH : F * (3 * P.H / P.HV N V) = 3 := by
        rw [hFdef]; field_simp
      have := mul_le_mul_of_nonneg_left hD hF0
      have e : F * (3 * P.H / P.HV N V * ‖z - z'‖) = 3 * ‖z - z'‖ := by
        rw [← mul_assoc, hFH]
      linarith
    have htri := norm_sub_le_norm_sub_add_norm_sub (wmap P N V a z') (wmap P N V a z) c
    have hu : ‖wmap P N V a z' - c‖ - ‖wmap P N V a z - c‖ ≤ ‖wmap P N V a z' - wmap P N V a z‖ := by
      linarith [norm_sub_rev (wmap P N V a z) c, norm_sub_rev (wmap P N V a z') c]
    have hFu : F * (‖wmap P N V a z' - c‖ - ‖wmap P N V a z - c‖) ≤ 3 * ‖z - z'‖ := by
      have := mul_le_mul_of_nonneg_left hu hF0
      linarith
    have hkey : F * (‖wmap P N V a z' - c‖ / K' - ‖wmap P N V a z - c‖ / K') ≤ ‖z - z'‖ / 1000 := by
      have e : F * (‖wmap P N V a z' - c‖ / K' - ‖wmap P N V a z - c‖ / K') =
          F * (‖wmap P N V a z' - c‖ - ‖wmap P N V a z - c‖) / K' := by
        rw [← sub_div]; ring
      rw [e, div_le_iff₀ hK'pos]
      nlinarith
    have e2 : F * (V - ‖wmap P N V a z - c‖ / K') - F * (V - ‖wmap P N V a z' - c‖ / K') =
        F * (‖wmap P N V a z' - c‖ / K' - ‖wmap P N V a z - c‖ / K') := by ring
    linarith

/-- **Lipschitz bound** for the level: `|K_t(z) - K_t(z')| ≤ ‖z - z'‖/1000` for `t ≤ 2H`. -/
theorem sl_lip (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (c C₁ : ℝ) (m : ℕ)
    (hA : P.Admissible N c C₁ m) (hN : 2 ≤ N) (hL : 3 ≤ logScale N ^ 2) (t : ℝ) (ht : t ≤ 2 * P.H) (z z' : Phase) :
    |level P A entry γ t z - level P A entry γ t z'| ≤ ‖z - z'‖ / 1000 := by
  obtain ⟨-, -, -, hH, hWr, hW⟩ := hA.pos
  have hR := R1_pos (N := N) P hN hW
  rw [abs_sub_le_iff]
  constructor
  · linarith [lv_half P A entry γ t z z' hWr hH hR hL ht]
  · have := lv_half P A entry γ t z' z hWr hH hR hL ht
    rw [norm_sub_rev z' z] at this
    linarith

/-! ### Counts -/

/-- Splitting a near set into the members at `t` and the others. -/
lemma near_split (A : Finset (Fin N)) (entry : Fin N → ℝ) (t H a ρ : ℝ) (c : Phase) (Z : Config N) :
    (near A H a t ρ c Z).card = (near (members A entry t) H a t ρ c Z).card +
      (near (A \ members A entry t) H a t ρ c Z).card := by
  have key := Finset.card_filter_add_card_filter_not (s := near A H a t ρ c Z) (fun i => entry i ≤ t)
  rw [← key]
  congr 1
  · congr 1
    ext i
    simp only [near, members, Finset.mem_filter]
    tauto
  · congr 1
    ext i
    simp only [near, members, Finset.mem_filter, Finset.mem_sdiff]
    tauto

/-- Second family, `n H_V` slab: at most `(C₀ + 1) crowd V` labels near a centre which is not crowded. -/
lemma sl_count2 (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf C₀ : ℝ) (m : ℕ) (hg : Given ζ P A entry γ f tf C₀ m)
    (V : ℝ) (hV : P.IsSize N V) (hR : P.R1 N / logScale N ^ 5 < V) (c : Phase) (hc : IsLattice V c)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc ((n : ℝ) * P.HV N V) ((n : ℝ) * P.HV N V + P.HV N V)) (ht0 : t ∈ Icc 0 tf)
    (hnot : ¬ Crowded2 P A entry γ t V ((n : ℝ) * P.HV N V) c) :
    ((near A (P.HV N V) ((n : ℝ) * P.HV N V) t (bigRadius N V) c (γ t)).card : ℝ) ≤
      (C₀ + 1) * P.crowd N V := by
  have hnc : ¬ (P.crowd N V ≤ ((near (members A entry t) (P.HV N V) ((n : ℝ) * P.HV N V) t
      (bigRadius N V) c (γ t)).card : ℝ)) :=
    fun h => hnot ⟨hV, hR, hc, ⟨n, rfl⟩, t, ht, le_rfl, h⟩
  have hlt := not_le.1 hnc
  have hreg := hg.regular2 n V c hV hR hc t ht0 ht
  rw [near_split A entry t, Nat.cast_add]
  linarith

/-! ### Scales of the crowding threshold -/

lemma R0_ge (P : Params) (cg : ℝ) (hN : 0 < (N : ℝ)) (hW : 0 < P.W)
    (h : (N : ℝ) ^ (2 * P.ν) * P.W ≤ (N : ℝ) ^ (-cg) * P.R0 N) :
    (N : ℝ) ^ (2 * P.ν + cg) * P.W ≤ P.R0 N := by
  have e1 : (N : ℝ) ^ (2 * P.ν + cg) = (N : ℝ) ^ (2 * P.ν) * (N : ℝ) ^ cg := Real.rpow_add hN _ _
  have e2 : (N : ℝ) ^ cg * (N : ℝ) ^ (-cg) = 1 := by
    rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero]
  have hc : 0 ≤ (N : ℝ) ^ cg := (Real.rpow_pos_of_pos hN cg).le
  rw [e1]
  calc (N : ℝ) ^ (2 * P.ν) * (N : ℝ) ^ cg * P.W = (N : ℝ) ^ cg * ((N : ℝ) ^ (2 * P.ν) * P.W) := by ring
    _ ≤ (N : ℝ) ^ cg * ((N : ℝ) ^ (-cg) * P.R0 N) := mul_le_mul_of_nonneg_left h hc
    _ = P.R0 N := by rw [← mul_assoc, e2, one_mul]

lemma Rmax_ge (P : Params) (cg : ℝ) (hN : 0 < (N : ℝ)) (hW : 0 < P.W)
    (h : (N : ℝ) ^ (2 * P.ν) * P.W ≤ (N : ℝ) ^ (-cg) * P.R0 N) :
    (N : ℝ) ^ (2 * P.ν + cg) * P.R1 N ≤ P.Rmax N := by
  have hR0 := R0_ge P cg hN hW h
  unfold Params.Rmax Params.R1
  have hν : (0 : ℝ) ≤ (N : ℝ) ^ P.ν := (Real.rpow_pos_of_pos hN _).le
  calc (N : ℝ) ^ (2 * P.ν + cg) * ((N : ℝ) ^ P.ν * P.W)
      = (N : ℝ) ^ P.ν * ((N : ℝ) ^ (2 * P.ν + cg) * P.W) := by ring
    _ ≤ (N : ℝ) ^ P.ν * P.R0 N := mul_le_mul_of_nonneg_left hR0 hν
    _ = (N : ℝ) ^ P.ν * P.R0 N := rfl

lemma sup_pos (P : Params) (hN : 0 < (N : ℝ)) (hW : 0 < P.W) (hp : 0 < P.p) : 0 < P.sup N := by
  unfold Params.sup
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hN _) hW) (Real.sqrt_pos.2 hp)

lemma crowd_lin (P : Params) (hsup : 0 < P.sup N) {V V' : ℝ} (hV : 0 < V) (h1 : V ≤ P.R1 N) (h2 : V' ≤ P.R1 N) :
    P.crowd N V' = V' / V * P.crowd N V := by
  unfold Params.crowd
  rw [max_eq_right h1, max_eq_right h2]
  have hs : P.sup N ≠ 0 := hsup.ne'
  field_simp

lemma crowd_nonneg (P : Params) (hN : 0 < (N : ℝ)) (hsup : 0 < P.sup N) (hR0 : 0 < P.R0 N) (hW : 0 < P.W)
    {V : ℝ} (hV : 0 ≤ V) : 0 ≤ P.crowd N V := by
  unfold Params.crowd
  apply mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hN _).le (div_nonneg hV hsup.le))
  exact div_nonneg (sq_nonneg _) (mul_nonneg hW.le hR0.le)

/-- **First family count**: a centre of size `V ≤ R₁/L⁵` with level `≤ L² V` has `≪ crowd V` labels near it. -/
theorem sl_count1 (ζ : ℝ → ℝ) (ν cg C₁ C₀ : ℝ) (m : ℕ) (hν : 0 ≤ ν) (hcg : 0 < cg) (hC₀ : 0 ≤ C₀) :
    ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ P : Params, P.ν = ν → P.Admissible N cg C₁ m →
      ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
        (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m → ∀ (V : ℝ) (c : Phase) (t : ℝ),
        P.IsSize N V → logScale N ^ 5 * V ≤ P.R1 N → t ∈ Icc 0 tf →
        level P A entry γ t c ≤ logScale N ^ 2 * V →
        ((near A P.H 0 t (bigRadius N V) c (γ t)).card : ℝ) ≤ (C₀ + 1) * logScale N ^ m' * P.crowd N V := by
  refine ⟨3, ⌈Real.exp 200⌉₊ + ⌈(100 : ℝ) ^ (1 / (2 * ν + cg))⌉₊ + 2, ?_⟩
  intro N hN hN2 P hPν hA tf htf A entry γ f hg V c t hV hR ht hlev
  obtain ⟨⟨hp, -, -, hH, hWr, hW⟩, -, -, -, -, -, -, -, -, hWR0, -, -, -⟩ := hA
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hexpN : Real.exp 200 ≤ N := by
    have h1 : ((⌈Real.exp 200⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈Real.exp 200⌉₊ ≤ N)
    exact (Nat.le_ceil _).trans h1
  have hpowN : (100 : ℝ) ^ (1 / (2 * ν + cg)) ≤ N := by
    have h1 : ((⌈(100 : ℝ) ^ (1 / (2 * ν + cg))⌉₊ : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by omega : ⌈(100 : ℝ) ^ (1 / (2 * ν + cg))⌉₊ ≤ N)
    exact (Nat.le_ceil _).trans h1
  have hLS : logScale N = Real.log (2 * (N : ℝ)) := rfl
  have hL200 : 200 ≤ logScale N := by
    have h1 : 200 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le hNpos]; exact hexpN
    have h2 := Real.log_le_log hNpos (show (N : ℝ) ≤ 2 * N by linarith)
    rw [hLS]; linarith
  have hLpos : 0 < logScale N := by linarith
  have hL2 : 1 ≤ logScale N ^ 2 := by nlinarith
  have hL3 : 200 * logScale N ^ 2 ≤ logScale N ^ 3 := by nlinarith
  have hNe0 : (100 : ℝ) ≤ (N : ℝ) ^ (2 * ν + cg) := by
    have he : 0 < 2 * ν + cg := by linarith
    calc (100 : ℝ) = ((100 : ℝ) ^ (1 / (2 * ν + cg))) ^ (2 * ν + cg) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100), one_div, inv_mul_cancel₀ he.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ (2 * ν + cg) := Real.rpow_le_rpow (by positivity) hpowN he.le
  have hNe : (100 : ℝ) ≤ (N : ℝ) ^ (2 * P.ν + cg) := by rw [hPν]; exact hNe0
  have hRmax : (N : ℝ) ^ (2 * P.ν + cg) * P.R1 N ≤ P.Rmax N := Rmax_ge P cg hNpos hW hWR0
  have hR1 : 0 < P.R1 N := by
    unfold Params.R1; exact mul_pos (Real.rpow_pos_of_pos hNpos _) hW
  have hR0 : 0 < P.R0 N := by
    have := R0_ge P cg hNpos hW hWR0
    have : 0 < (N : ℝ) ^ (2 * P.ν + cg) * P.W := mul_pos (Real.rpow_pos_of_pos hNpos _) hW
    linarith
  have hsup := sup_pos P hNpos hW hp
  obtain ⟨hVWr, -⟩ := sp_size_bounds P N hWr hV
  have hVpos : 0 < V := lt_of_lt_of_le hWr hVWr
  have hVle : V ≤ 100 * logScale N ^ 2 * V := by nlinarith
  have hx_ge : P.Wr ≤ 100 * logScale N ^ 2 * V := hVWr.trans hVle
  have hx_le : 100 * logScale N ^ 2 * V ≤ P.Rmax N := by
    have h1 : 100 * logScale N ^ 2 * V * logScale N ^ 3 = 100 * (logScale N ^ 5 * V) := by ring
    have h2 : 100 * (logScale N ^ 5 * V) ≤ 100 * P.R1 N := by linarith
    have h3 : 100 * logScale N ^ 2 * V ≤ 100 * P.R1 N := by
      have hx0 : 0 ≤ 100 * logScale N ^ 2 * V := by positivity
      nlinarith
    have h4 : 100 * P.R1 N ≤ (N : ℝ) ^ (2 * P.ν + cg) * P.R1 N := by nlinarith
    linarith
  obtain ⟨V', hV'size, hV'lo, hV'hi⟩ := sp_size_exists P N hWr hx_ge hx_le
  have hV'pos : 0 < V' := lt_of_lt_of_le (by positivity) hV'lo
  have hV'R1 : V' ≤ P.R1 N := by
    have h1 : 200 * logScale N ^ 2 * V * logScale N ^ 3 = 200 * (logScale N ^ 5 * V) := by ring
    have h2 : 200 * (logScale N ^ 5 * V) ≤ 200 * P.R1 N := by linarith
    have h3 : 200 * logScale N ^ 2 * V ≤ P.R1 N := by
      have hx0 : 0 ≤ 200 * logScale N ^ 2 * V := by positivity
      nlinarith
    linarith
  obtain ⟨c', hc'lat, hcc'⟩ := sp_nearest hV'pos c
  have hnc1 : ¬ Crowded1 P A entry γ t V' c' := by
    intro hcr
    have h1 := sl_crowd1 P A entry γ t V' c' c hWr hH hR1 hcr
    have h2 : V' - ‖c - c'‖ / 1000 ≤ logScale N ^ 2 * V := h1.trans hlev
    have h3 : 0 < logScale N ^ 2 * V := by positivity
    nlinarith
  have hcount1 : ((near (members A entry t) P.H 0 t (10 * V') c' (γ t)).card : ℝ) < P.crowd N V' := by
    by_contra hh
    push Not at hh
    exact hnc1 ⟨hV'size, hV'R1, hc'lat, t, ⟨ht.1, le_rfl⟩, hh⟩
  have hreg1 := hg.regular1 t ht V' c' hV'size hV'R1 hc'lat
  have hsplit := near_split A entry t P.H 0 (10 * V') c' (γ t)
  have hcard : ((near A P.H 0 t (10 * V') c' (γ t)).card : ℝ) ≤ (C₀ + 1) * P.crowd N V' := by
    rw [hsplit, Nat.cast_add]
    linarith
  have hsub : (near A P.H 0 t (bigRadius N V) c (γ t)).card ≤ (near A P.H 0 t (10 * V') c' (γ t)).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [near, Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (mark P.H 0 t (γ t i)) c c'
    have hb : ‖mark P.H 0 t (γ t i) - c‖ ≤ bigRadius N V := hi.2
    unfold bigRadius at hb
    linarith
  have hsup' : P.sup N ≠ 0 := hsup.ne'
  have hVR1 : V ≤ P.R1 N := by
    have : V ≤ logScale N ^ 5 * V := by nlinarith
    linarith
  have hcrowdlin := crowd_lin P hsup hVpos hVR1 hV'R1
  have hcnn := crowd_nonneg P hNpos hsup hR0 hW hVpos.le
  have hratio : V' / V ≤ 200 * logScale N ^ 2 := by
    rw [div_le_iff₀ hVpos]; nlinarith
  have hcrowd_bd : P.crowd N V' ≤ 200 * logScale N ^ 2 * P.crowd N V := by
    rw [hcrowdlin]; exact mul_le_mul_of_nonneg_right hratio hcnn
  have hC : (0 : ℝ) ≤ C₀ + 1 := by linarith
  have hsubR : ((near A P.H 0 t (bigRadius N V) c (γ t)).card : ℝ) ≤
      ((near A P.H 0 t (10 * V') c' (γ t)).card : ℝ) := by exact_mod_cast hsub
  calc ((near A P.H 0 t (bigRadius N V) c (γ t)).card : ℝ)
      ≤ ((near A P.H 0 t (10 * V') c' (γ t)).card : ℝ) := hsubR
    _ ≤ (C₀ + 1) * P.crowd N V' := hcard
    _ ≤ (C₀ + 1) * (200 * logScale N ^ 2 * P.crowd N V) := mul_le_mul_of_nonneg_left hcrowd_bd hC
    _ ≤ (C₀ + 1) * (logScale N ^ 3 * P.crowd N V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL3 hcnn) hC
    _ = (C₀ + 1) * logScale N ^ 3 * P.crowd N V := by ring

end ChaosF.Proofs
