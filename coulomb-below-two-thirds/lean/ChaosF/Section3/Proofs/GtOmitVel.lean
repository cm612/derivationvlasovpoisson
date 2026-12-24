module

public import ChaosF.Section3.Proofs.GtEdgeCost
public import ChaosF.Section3.Proofs.GtMassBox

/-! # Deterministic velocity bounds on the groups (`GtOmitVel`, File D)

Along the reference flow the velocity moves by at most `Cf` times the elapsed time, since the
field is bounded by `Cf` (`ChaosData.field_score_derivatives` at order `0`). Hence two marks
which are `Linked`, or joined by `gt_RC`, have velocities within `25 sc eU N` (`gg_link_vel`),
and the velocities of two labels of one group of at most `m₀` labels, joined by `gt_RC`, are
within `25 (m₀+1) sc eU N` (`gg_group_vel`). -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology

namespace ChaosF.Proofs

open ChaosF S3

lemma gd_pow_eventually (a b K : ℝ) (hab : a < b) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ (N : ℝ) ^ (b - a) := by
  have ht : Tendsto (fun x : ℝ => x ^ (b - a)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((ht.comp hn).eventually_ge_atTop K)
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

lemma gd_sc_mul (a b K : ℝ) (hab : a < b) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K * sc a N ≤ sc b N := by
  obtain ⟨N₀, hN₀⟩ := gd_pow_eventually a b K hab
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsc : sc b N = sc a N * (N : ℝ) ^ (b - a) := by
    unfold sc
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  rw [hsc]
  have hpa : 0 < sc a N := gt_sc_pos a N (by omega)
  have := mul_le_mul_of_nonneg_left (hN₀ N hN) hpa.le
  linarith [mul_comm K (sc a N)]

lemma gd_field_le (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (s : ℝ) (hs : s ∈ paddedWindow T pad) (x : Pos) :
    ‖RepulsiveChaos.E f s x‖ ≤ Cf := by
  have h := hf.field_score_derivatives s hs (x, 0) 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  have h2 := norm_nonneg (RepulsiveChaos.score f s (x, 0))
  linarith

/-- Along the reference flow, the velocity moves by at most `Cf u` on `[0,u]`. -/
lemma gd_vel_drift (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (z : Phase) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ pad / 2) :
    ‖(ref φ t₀ u z).2 - z.2‖ ≤ Cf * u := by
  have hpad : 0 < pad := hf.pad_pos
  have hW : ∀ w ∈ Icc (0 : ℝ) u, t₀ + w ∈ paddedWindow T pad := fun w hw =>
    gm_win T pad t₀ w hpad ht₀ hw.1 (by linarith [hw.2])
  have ht₀p : t₀ ∈ paddedWindow T pad := by
    simpa using hW 0 ⟨le_rfl, hu0⟩
  have hd : ∀ w ∈ Icc (0 : ℝ) u, HasDerivWithinAt (fun w' => (ref φ t₀ w' z).2)
      (RepulsiveChaos.E f (t₀ + w) (ref φ t₀ w z).1) (Icc 0 u) w := by
    intro w hw
    exact (hasFDerivAt_snd.comp_hasDerivAt w (sp_ref_deriv T pad f φ hφ t₀ w ht₀p (hW w hw) z)).hasDerivWithinAt
  have hb : ∀ w ∈ Ico (0 : ℝ) u, ‖RepulsiveChaos.E f (t₀ + w) (ref φ t₀ w z).1‖ ≤ Cf := fun w hw =>
    gd_field_le T pad Cf cf f hf (t₀ + w) (hW w ⟨hw.1, hw.2.le⟩) _
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hd hb u ⟨hu0, le_rfl⟩
  rw [gm_ref_zero T pad f φ hφ t₀ ht₀p, sub_zero] at key
  simpa using key

/-- Positions and velocities of a `Meet` pair: the velocities differ by at most `20 V` plus drift. -/
lemma gd_meet_vel (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N : ℕ) (hN : 2 ≤ N) (hH : 2 * sc eH N ≤ pad / 2) (r V : ℝ) (z z' : Phase)
    (hm : Meet φ N t₀ r V z z') : ‖z.2 - z'.2‖ ≤ 20 * V + 4 * Cf * sc eH N := by
  obtain ⟨u, hu, _, hv⟩ := hm
  have hH0 : 0 ≤ sc eH N := (gt_sc_pos eH N (by omega)).le
  have hu2 : u ≤ pad / 2 := le_trans hu.2 hH
  have d1 := gd_vel_drift T pad Cf cf f hf φ hφ t₀ ht₀ z u hu.1 hu2
  have d2 := gd_vel_drift T pad Cf cf f hf φ hφ t₀ ht₀ z' u hu.1 hu2
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hsplit : z.2 - z'.2 = (z.2 - (ref φ t₀ u z).2) + ((ref φ t₀ u z).2 - (ref φ t₀ u z').2)
      + ((ref φ t₀ u z').2 - z'.2) := by abel
  rw [hsplit]
  have t1 := norm_add_le ((z.2 - (ref φ t₀ u z).2) + ((ref φ t₀ u z).2 - (ref φ t₀ u z').2))
    ((ref φ t₀ u z').2 - z'.2)
  have t2 := norm_add_le (z.2 - (ref φ t₀ u z).2) ((ref φ t₀ u z).2 - (ref φ t₀ u z').2)
  rw [norm_sub_rev] at d1
  have hu' : u ≤ 2 * sc eH N := hu.2
  have hCu : Cf * u ≤ Cf * (2 * sc eH N) := mul_le_mul_of_nonneg_left hu' hCf
  linarith

/-- The two smallness facts for `N` large: `4 Cf H ≤ sc eU`, `4 sc eWr ≤ sc eU`, `sc eUm ≤ sc eU`, and the window. -/
lemma gd_N0 (T pad Cf : ℝ) (hpad : 0 < pad) (hCf : 0 ≤ Cf) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧ 4 * Cf * sc eH N ≤ sc eU N ∧ 4 * sc eWr N ≤ sc eU N ∧
      2 * sc eH N ≤ pad / 2 := by
  have heH : eH < eU := by unfold eH eU eta; norm_num
  have heW : eWr < eU := by unfold eWr eU eta; norm_num
  have hz : eH < 0 := by unfold eH eta; norm_num
  obtain ⟨A, hA⟩ := gd_sc_mul eH eU (4 * Cf) heH
  obtain ⟨B, hB⟩ := gd_sc_mul eWr eU 4 heW
  obtain ⟨C, hC⟩ := gd_sc_mul eH 0 (4 / pad) hz
  refine ⟨max (max A B) (max C 2), fun N hN => ?_⟩
  have hA' : A ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hB' : B ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hC' : C ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hsc0 : sc 0 N = 1 := by unfold sc; simp
  have hw := hC N hC' h2
  rw [hsc0] at hw
  refine ⟨h2, hA N hA' h2, hB N hB' h2, ?_⟩
  have hs : sc eH N ≤ pad / 4 := by
    calc sc eH N = (pad / 4) * ((4 / pad) * sc eH N) := by field_simp
      _ ≤ (pad / 4) * 1 := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = pad / 4 := by ring
  linarith

/-- The velocities of two marks which are linked, or joined by `gt_RC`, differ by at most `25 sc eU N`. -/
theorem gg_link_vel (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ t₀ ∈ Icc 0 T, ∀ N : ℕ, N₀ ≤ N → ∀ z z' : Phase,
      (Linked φ N t₀ z z' → ‖z.2 - z'.2‖ ≤ 25 * sc eU N) ∧
      ((z, z') ∈ gt_RC φ N t₀ → ‖z.2 - z'.2‖ ≤ 25 * sc eU N) := by
  have hpad : 0 < pad := hf.pad_pos
  have hCf : 0 ≤ Cf := hf.C_pos.le
  obtain ⟨N₀, hN₀⟩ := gd_N0 T pad Cf hpad hCf
  refine ⟨max N₀ 2, le_max_right _ _, fun t₀ ht₀ N hN z z' => ⟨fun hL => ?_, fun hR => ?_⟩⟩
  · obtain ⟨hN2, hA, hB, hW⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
    have hN1 : 1 ≤ N := by omega
    have hUm : sc eUm N ≤ sc eU N :=
      gt_sc_le _ _ N hN1 (by unfold eUm eU eP lStar eta; norm_num)
    have hpos : 0 < sc eU N := gt_sc_pos eU N hN1
    rcases hL with ⟨_, hv⟩ | h2 | h3
    · linarith
    · have := gd_meet_vel T pad Cf cf f hf φ hφ t₀ ht₀ N hN2 hW _ _ z z' h2
      linarith
    · have := gd_meet_vel T pad Cf cf f hf φ hφ t₀ ht₀ N hN2 hW _ _ z z' h3
      linarith
  · obtain ⟨hN2, hA, _, hW⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
    have hN1 : 1 ≤ N := by omega
    have hpos : 0 < sc eU N := gt_sc_pos eU N hN1
    have := gd_meet_vel T pad Cf cf f hf φ hφ t₀ ht₀ N hN2 hW _ _ z z' hR
    linarith

/-- Along a walk, the velocities move by at most `c` per edge. -/
lemma gd_walk_vel {N : ℕ} (G : SimpleGraph (Fin N)) (Z : Fin N → Phase) (c : ℝ)
    (hc : ∀ a b, G.Adj a b → ‖(Z a).2 - (Z b).2‖ ≤ c) :
    ∀ {a b : Fin N} (p : G.Walk a b), ‖(Z a).2 - (Z b).2‖ ≤ c * p.length := by
  intro a b p
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h1 := hc _ _ h
    have hsplit : (Z u).2 - (Z w).2 = ((Z u).2 - (Z v).2) + ((Z v).2 - (Z w).2) := by abel
    have h2 := norm_add_le ((Z u).2 - (Z v).2) ((Z v).2 - (Z w).2)
    rw [SimpleGraph.Walk.length_cons, hsplit]
    push_cast
    linarith

/-- A walk of minimal length from `i` to `j` in the group of `i` has length below the group size. -/
lemma gd_group_path {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (i j : Fin N)
    (hj : j ∈ group φ t₀ Z i) :
    ∃ p : (linkGraph φ t₀ Z).Walk i j, p.length + 1 ≤ (group φ t₀ Z i).card := by
  have hr : (linkGraph φ t₀ Z).Reachable i j := (Finset.mem_filter.1 hj).2
  obtain ⟨q⟩ := hr
  refine ⟨q.bypass, ?_⟩
  have hp := SimpleGraph.Walk.bypass_isPath q
  have hsub : q.bypass.support.toFinset ⊆ group φ t₀ Z i := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨q.bypass.takeUntil x hx⟩⟩
  have hc : q.bypass.support.toFinset.card = q.bypass.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  have := Finset.card_le_card hsub
  omega

/-- Two labels of one group of at most `m₀` labels, the first one joined by `gt_RC` to a third:
their velocities differ by at most `25 (m₀+1) sc eU N`. -/
theorem gg_group_vel (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ t₀ ∈ Icc 0 T, ∀ N : ℕ, N₀ ≤ N → ∀ (Z : Config N) (i j k : Fin N) (m₀ : ℕ),
      j ∈ group φ t₀ Z i → (group φ t₀ Z i).card ≤ m₀ → (Z j, Z k) ∈ gt_RC φ N t₀ →
      ‖(Z i).2 - (Z k).2‖ ≤ 25 * (m₀ + 1) * sc eU N := by
  obtain ⟨N₀, hN₀2, hN₀⟩ := gg_link_vel T pad Cf cf f hf φ hφ
  refine ⟨N₀, hN₀2, fun t₀ ht₀ N hN Z i j k m₀ hj hm hR => ?_⟩
  have hc : ∀ a b, (linkGraph φ t₀ Z).Adj a b → ‖(Z a).2 - (Z b).2‖ ≤ 25 * sc eU N := by
    intro a b hab
    simp only [linkGraph, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · exact (hN₀ t₀ ht₀ N hN (Z a) (Z b)).1 h
    · rw [norm_sub_rev]
      exact (hN₀ t₀ ht₀ N hN (Z b) (Z a)).1 h
  obtain ⟨p, hp⟩ := gd_group_path φ t₀ Z i j hj
  have hlen : p.length ≤ m₀ := by omega
  have hlenR : (p.length : ℝ) ≤ m₀ := by exact_mod_cast hlen
  have h1 := gd_walk_vel (linkGraph φ t₀ Z) Z (25 * sc eU N) hc p
  have h2 := (hN₀ t₀ ht₀ N hN (Z j) (Z k)).2 hR
  have hsplit := norm_add_le ((Z i).2 - (Z j).2) ((Z j).2 - (Z k).2)
  rw [sub_add_sub_cancel] at hsplit
  have hs : 0 < sc eU N := gt_sc_pos eU N (by linarith [hN₀2, hN] : 1 ≤ N)
  have h3 := mul_le_mul_of_nonneg_left hlenR (by linarith : (0:ℝ) ≤ 25 * sc eU N)
  nlinarith

end ChaosF.Proofs
