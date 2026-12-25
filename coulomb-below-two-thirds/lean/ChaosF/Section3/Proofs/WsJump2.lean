module

public import ChaosF.Section3.Proofs.WsAux

/-! # Part F, `sel:signed`: piecewise `C¹` kernels, nodes and interpolation (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {n : ℕ}

/-- The nodes `0`, `T` and the jump times. -/
noncomputable def ws_nodes (T : ℝ) (J : Finset ℝ) : Finset ℝ := insert 0 (insert T J)

/-- The largest node below `t` (with `0` added, so that it is defined everywhere). -/
noncomputable def ws_gapL (T : ℝ) (J : Finset ℝ) (t : ℝ) : ℝ :=
  sSup (((ws_nodes T J : Set ℝ) ∩ Set.Iio t) ∪ {0})

/-- The smallest node above `t` (with `T` added, so that it is defined everywhere). -/
noncomputable def ws_gapR (T : ℝ) (J : Finset ℝ) (t : ℝ) : ℝ :=
  sInf (((ws_nodes T J : Set ℝ) ∩ Set.Ioi t) ∪ {T})

/-- The pieces: `K x y j` is `C¹` on `[x, y]` with derivative `K' x y j`, and equals `M j` on `(x, y)`. -/
def ws_PiecesOf (T : ℝ) (J : Finset ℝ) (M : Fin n → ℝ → ws_Op) (K K' : ℝ → ℝ → Fin n → ℝ → ws_Op) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ T → Disjoint (Set.Ioo x y) (J : Set ℝ) → ∀ j : Fin n,
    (∀ t ∈ Set.Icc x y, HasDerivWithinAt (K x y j) (K' x y j t) (Set.Icc x y) t) ∧
      ContinuousOn (K' x y j) (Set.Icc x y) ∧ Set.EqOn (K x y j) (M j) (Set.Ioo x y)

/-- The left value of the piece at the jump `τ`. -/
noncomputable def ws_Lft (T : ℝ) (J : Finset ℝ) (K : ℝ → ℝ → Fin n → ℝ → ws_Op) (j : Fin n) (τ : ℝ) : ws_Op :=
  K (ws_gapL T J τ) τ j τ

/-- The right value of the piece at `τ + δ`. -/
noncomputable def ws_Rgt (T : ℝ) (J : Finset ℝ) (K : ℝ → ℝ → Fin n → ℝ → ws_Op) (j : Fin n) (τ δ : ℝ) : ws_Op :=
  K τ (ws_gapR T J τ) j (τ + δ)

/-- The interpolated kernel: the piece of the gap containing `t`, with a linear ramp on `[τ, τ + δ)`. -/
noncomputable def ws_RS (T : ℝ) (J : Finset ℝ) (K : ℝ → ℝ → Fin n → ℝ → ws_Op) (δ : ℝ) (j : Fin n) (t : ℝ) : ws_Op :=
  K (ws_gapL T J t) (ws_gapR T J t) j t +
    ∑ τ ∈ J, (Set.Ico τ (τ + δ)).indicator
      (fun s => AffineMap.lineMap (ws_Lft T J K j τ) (ws_Rgt T J K j τ δ) ((s - τ) / δ) -
        K (ws_gapL T J s) (ws_gapR T J s) j s) t

/-- The derivative of `ws_RS`. -/
noncomputable def ws_RS' (T : ℝ) (J : Finset ℝ) (K : ℝ → ℝ → Fin n → ℝ → ws_Op)
    (K' : ℝ → ℝ → Fin n → ℝ → ws_Op) (δ : ℝ) (j : Fin n) (t : ℝ) : ws_Op :=
  K' (ws_gapL T J t) (ws_gapR T J t) j t +
    ∑ τ ∈ J, (Set.Ico τ (τ + δ)).indicator
      (fun s => δ⁻¹ • (ws_Rgt T J K j τ δ - ws_Lft T J K j τ) -
        K' (ws_gapL T J s) (ws_gapR T J s) j s) t

/-- The dominating function: `Q`, replaced by the slope norm on the ramps `(τ, τ + δ)`. -/
noncomputable def ws_Rd (T : ℝ) (J : Finset ℝ) (K : ℝ → ℝ → Fin n → ℝ → ws_Op) (Q : Fin n → ℝ → ℝ)
    (δ : ℝ) (j : Fin n) (t : ℝ) : ℝ :=
  Q j t + ∑ τ ∈ J, (Set.Ioo τ (τ + δ)).indicator
    (fun s => ‖ws_Rgt T J K j τ δ - ws_Lft T J K j τ‖ / δ - Q j s) t

/-- The averaged jump cost of the ramps of length `δ`. -/
noncomputable def ws_avg (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (J : Finset ℝ)
    (K : ℝ → ℝ → Fin n → ℝ → ws_Op) (δ : ℝ) : ℝ :=
  ∑ τ ∈ J, ∑ i ∈ m τ, ∑ l ∈ (m τ).filter (fun l => i < l),
    p.lam * ((∫ t in τ..τ + δ, stressMu (relR a t i l)) / δ) *
      ‖ws_Rgt p.T J K l τ δ - ws_Lft p.T J K l τ‖

/-- The ramps are short: each ramp ends before the next node. -/
def ws_small (T : ℝ) (J : Finset ℝ) (δ : ℝ) : Prop := ∀ τ ∈ J, τ + δ < ws_gapR T J τ

theorem ws_pieces [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q) :
    ∃ K K' : ℝ → ℝ → Fin n → ℝ → ws_Op, ws_PiecesOf p.T J M K K' := by
  have h : ∀ x y : ℝ, ∃ K K' : Fin n → ℝ → ws_Op, (0 ≤ x → x < y → y ≤ p.T →
      Disjoint (Set.Ioo x y) (J : Set ℝ) → ∀ j : Fin n,
        (∀ t ∈ Set.Icc x y, HasDerivWithinAt (K j) (K' j t) (Set.Icc x y) t) ∧
          ContinuousOn (K' j) (Set.Icc x y) ∧ Set.EqOn (K j) (M j) (Set.Ioo x y)) := by
    intro x y
    by_cases hc : 0 ≤ x ∧ x < y ∧ y ≤ p.T ∧ Disjoint (Set.Ioo x y) (J : Set ℝ)
    · choose! K K' hK using fun j => hPK.piece x y hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 j
      exact ⟨K, K', fun _ _ _ _ => hK⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc⟩
  choose K K' hK using h
  exact ⟨K, K', fun x y h1 h2 h3 h4 j => hK x y h1 h2 h3 h4 j⟩

theorem ws_gap_eq {T : ℝ} {J : Finset ℝ} {x y t : ℝ} (hx : x ∈ ws_nodes T J) (hy : y ∈ ws_nodes T J)
    (hx0 : 0 ≤ x) (hyT : y ≤ T) (hxy : x < y) (hd : ∀ s ∈ ws_nodes T J, s ∉ Set.Ioo x y)
    (ht : t ∈ Set.Ioo x y) : ws_gapL T J t = x ∧ ws_gapR T J t = y := by
  constructor
  · unfold ws_gapL
    apply IsGreatest.csSup_eq
    refine ⟨Or.inl ⟨Finset.mem_coe.mpr hx, ht.1⟩, ?_⟩
    intro b hb
    rcases hb with ⟨hs, hbt⟩ | hb0
    · by_contra hlt
      push_neg at hlt
      exact hd b (Finset.mem_coe.mp hs) ⟨hlt, lt_trans hbt ht.2⟩
    · rw [Set.mem_singleton_iff.mp hb0]
      exact hx0
  · unfold ws_gapR
    apply IsLeast.csInf_eq
    refine ⟨Or.inl ⟨Finset.mem_coe.mpr hy, ht.2⟩, ?_⟩
    intro b hb
    rcases hb with ⟨hs, hbt⟩ | hb0
    · by_contra hlt
      push_neg at hlt
      exact hd b (Finset.mem_coe.mp hs) ⟨lt_trans ht.1 hbt, hlt⟩
    · rw [Set.mem_singleton_iff.mp hb0]
      exact hyT

theorem ws_nodes_mem {T : ℝ} {J : Finset ℝ} (hJ : ∀ τ ∈ J, τ ∈ Set.Ioo 0 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∀ s ∈ ws_nodes T J, 0 ≤ s ∧ s ≤ T := by
  intro s hs
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  rw [ws_nodes, Finset.mem_insert, Finset.mem_insert] at hs
  rcases hs with h | h | h
  · rw [h]
    exact ⟨le_rfl, hT0⟩
  · rw [h]
    exact ⟨hT0, le_rfl⟩
  · exact ⟨(hJ s h).1.le, (hJ s h).2.le⟩

theorem ws_gap_props {T : ℝ} {J : Finset ℝ} (hJ : ∀ τ ∈ J, τ ∈ Set.Ioo 0 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ws_gapL T J t ∈ ws_nodes T J ∧ 0 ≤ ws_gapL T J t ∧ ws_gapL T J t ≤ t ∧
      (0 < t → ws_gapL T J t < t) ∧ Disjoint (Set.Ioo (ws_gapL T J t) t) (J : Set ℝ) ∧
    ws_gapR T J t ∈ ws_nodes T J ∧ t ≤ ws_gapR T J t ∧ ws_gapR T J t ≤ T ∧
      (t < T → t < ws_gapR T J t) ∧ Disjoint (Set.Ioo t (ws_gapR T J t)) (J : Set ℝ) := by
  have hnode := ws_nodes_mem hJ ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hJS : ∀ τ ∈ J, τ ∈ ws_nodes T J := fun τ hτ =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hτ)
  have hL0 : (0 : ℝ) ∈ ws_nodes T J := Finset.mem_insert_self _ _
  have hRT : T ∈ ws_nodes T J := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hAf : ((((ws_nodes T J : Set ℝ) ∩ Set.Iio t) ∪ {0})).Finite :=
    ((Finset.finite_toSet _).inter_of_left _).union (Set.finite_singleton 0)
  have hBf : ((((ws_nodes T J : Set ℝ) ∩ Set.Ioi t) ∪ {T})).Finite :=
    ((Finset.finite_toSet _).inter_of_left _).union (Set.finite_singleton T)
  have hAm : ws_gapL T J t ∈ (((ws_nodes T J : Set ℝ) ∩ Set.Iio t) ∪ {0}) :=
    Set.Nonempty.csSup_mem (⟨0, Or.inr (Set.mem_singleton 0)⟩ :
      (((ws_nodes T J : Set ℝ) ∩ Set.Iio t) ∪ {0}).Nonempty) hAf
  have hBm : ws_gapR T J t ∈ (((ws_nodes T J : Set ℝ) ∩ Set.Ioi t) ∪ {T}) :=
    Set.Nonempty.csInf_mem (⟨T, Or.inr (Set.mem_singleton T)⟩ :
      (((ws_nodes T J : Set ℝ) ∩ Set.Ioi t) ∪ {T}).Nonempty) hBf
  have hLmem : ws_gapL T J t ∈ ws_nodes T J := by
    rcases hAm with ⟨hs, _⟩ | h0
    · exact Finset.mem_coe.mp hs
    · rw [Set.mem_singleton_iff.mp h0]
      exact hL0
  have hRmem : ws_gapR T J t ∈ ws_nodes T J := by
    rcases hBm with ⟨hs, _⟩ | h0
    · exact Finset.mem_coe.mp hs
    · rw [Set.mem_singleton_iff.mp h0]
      exact hRT
  refine ⟨hLmem, (hnode _ hLmem).1, ?_, ?_, ?_, hRmem, ?_, (hnode _ hRmem).2, ?_, ?_⟩
  · unfold ws_gapL
    refine csSup_le ?_ ?_
    · exact ⟨0, Or.inr (Set.mem_singleton 0)⟩
    intro b hb
    rcases hb with ⟨_, hbt⟩ | hb0
    · exact le_of_lt hbt
    · rw [Set.mem_singleton_iff.mp hb0]
      exact ht.1
  · intro h0t
    rcases hAm with ⟨_, hlt⟩ | h0
    · exact hlt
    · rw [Set.mem_singleton_iff.mp h0]
      exact h0t
  · rw [Set.disjoint_left]
    intro τ hτ hτJ
    have hτA : τ ∈ (((ws_nodes T J : Set ℝ) ∩ Set.Iio t) ∪ {0}) :=
      Or.inl ⟨Finset.mem_coe.mpr (hJS τ (Finset.mem_coe.mp hτJ)), hτ.2⟩
    have := le_csSup hAf.bddAbove hτA
    unfold ws_gapL at hτ
    linarith [hτ.1]
  · unfold ws_gapR
    refine le_csInf ?_ ?_
    · exact ⟨T, Or.inr (Set.mem_singleton T)⟩
    intro b hb
    rcases hb with ⟨_, hbt⟩ | hb0
    · exact le_of_lt hbt
    · rw [Set.mem_singleton_iff.mp hb0]
      exact ht.2
  · intro hTt
    rcases hBm with ⟨_, hlt⟩ | h0
    · exact hlt
    · rw [Set.mem_singleton_iff.mp h0]
      exact hTt
  · rw [Set.disjoint_left]
    intro τ hτ hτJ
    have hτB : τ ∈ (((ws_nodes T J : Set ℝ) ∩ Set.Ioi t) ∪ {T}) :=
      Or.inl ⟨Finset.mem_coe.mpr (hJS τ (Finset.mem_coe.mp hτJ)), hτ.1⟩
    have := csInf_le hBf.bddBelow hτB
    unfold ws_gapR at hτ
    linarith [hτ.2]

theorem ws_gapR_le {T : ℝ} {J : Finset ℝ} {τ τ' : ℝ} (hτ' : τ' ∈ J) (h : τ < τ') :
    ws_gapR T J τ ≤ τ' := by
  unfold ws_gapR
  refine csInf_le ?_ ?_
  · exact (((Finset.finite_toSet _).inter_of_left _).union (Set.finite_singleton T)).bddBelow
  · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hτ')), h⟩

theorem ws_small_exists {T : ℝ} {J : Finset ℝ} (hJ : ∀ τ ∈ J, τ ∈ Set.Ioo 0 T) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ : ℝ, 0 < δ → δ < δ0 → ws_small T J δ := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ ∈ J, τ + δ < ws_gapR T J τ := by
    rw [Filter.eventually_all_finset]
    intro τ hτ
    have hlt : τ < ws_gapR T J τ :=
      (ws_gap_props hJ ⟨(hJ τ hτ).1.le, (hJ τ hτ).2.le⟩).2.2.2.2.2.2.2.2.1 (hJ τ hτ).2
    have hT0 : Tendsto (fun δ : ℝ => τ + δ) (𝓝 0) (𝓝 τ) :=
      (continuous_const.add continuous_id : Continuous fun δ : ℝ => τ + δ).tendsto' 0 τ (by simp)
    exact (hT0.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨u, hu, fun δ h0 hδ τ hτ => hsub ⟨h0, hδ⟩ τ hτ⟩

theorem ws_piece_symm [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ p.T) (hd : Disjoint (Set.Ioo x y) (J : Set ℝ)) (j : Fin n) :
    ∀ t ∈ Set.Icc x y, ∀ u v : Pos, inner ℝ (K x y j t u) v = inner ℝ u (K x y j t v) := by
  intro t ht u v
  obtain ⟨hder, -, heq⟩ := hK x y hx hxy hy hd j
  have hcont : ContinuousWithinAt (K x y j) (Set.Icc x y) t := (hder t ht).continuousWithinAt
  have hc1 : Continuous (fun L : ws_Op => inner ℝ (L u) v) :=
    ((ContinuousLinearMap.apply ℝ Pos u).continuous).inner continuous_const
  have hc2 : Continuous (fun L : ws_Op => inner ℝ u (L v)) :=
    (continuous_const.inner (ContinuousLinearMap.apply ℝ Pos v).continuous)
  have hF : ContinuousWithinAt (fun s => inner ℝ (K x y j s u) v - inner ℝ u (K x y j s v))
      (Set.Icc x y) t :=
    (hc1.continuousWithinAt.comp hcont (Set.mapsTo_univ _ _)).sub
      (hc2.continuousWithinAt.comp hcont (Set.mapsTo_univ _ _))
  have hsymm : ∀ s ∈ Set.Ioo x y, inner ℝ (K x y j s u) v - inner ℝ u (K x y j s v) = 0 := by
    intro s hs
    rw [heq hs]
    have hsJ : s ∉ J := fun h => Set.disjoint_left.mp hd hs (Finset.mem_coe.mpr h)
    have := hPK.symm j s ⟨lt_of_le_of_lt hx hs.1, lt_of_lt_of_le hs.2 hy⟩ hsJ u v
    rw [this]
    ring
  have hmem : t ∈ closure (Set.Ioo x y) := by rw [closure_Ioo hxy.ne]; exact ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hlim : Tendsto (fun s => inner ℝ (K x y j s u) v - inner ℝ u (K x y j s v)) (𝓝[Set.Ioo x y] t)
      (𝓝 (inner ℝ (K x y j t u) v - inner ℝ u (K x y j t v))) :=
    (hF.mono Set.Ioo_subset_Icc_self).tendsto
  have hzero : Tendsto (fun s => inner ℝ (K x y j s u) v - inner ℝ u (K x y j s v)) (𝓝[Set.Ioo x y] t)
      (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hsymm s hs).symm)
  have := tendsto_nhds_unique hlim hzero
  linarith

theorem ws_piece_bound [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ p.T) (hd : Disjoint (Set.Ioo x y) (J : Set ℝ)) (j : Fin n) :
    ∀ t ∈ Set.Icc x y, ‖K x y j t‖ ≤ Cs := by
  obtain ⟨hder, -, heq⟩ := hK x y hx hxy hy hd j
  intro t ht
  have hcont : ContinuousWithinAt (K x y j) (Set.Icc x y) t := (hder t ht).continuousWithinAt
  have hsub : ∀ u ∈ Set.Ioo x y, ‖K x y j u‖ ≤ Cs := by
    intro u hu
    rw [heq hu]
    have huJ : u ∉ J := fun h => Set.disjoint_left.mp hd hu (Finset.mem_coe.mpr h)
    exact hPK.bound j u ⟨lt_of_le_of_lt hx hu.1, lt_of_lt_of_le hu.2 hy⟩ huJ
  have hmem : t ∈ closure (Set.Ioo x y) := by rw [closure_Ioo hxy.ne]; exact ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hlim : Tendsto (fun u => ‖K x y j u‖) (𝓝[Set.Ioo x y] t) (𝓝 ‖K x y j t‖) :=
    ((hcont.mono Set.Ioo_subset_Icc_self).norm).tendsto
  exact le_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin (fun u hu => hsub u hu))

end ChaosF.Proofs
