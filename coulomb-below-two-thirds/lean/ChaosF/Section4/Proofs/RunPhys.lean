module

public import ChaosF.Section4.Proofs.RunA

/-! # Part F, Sections 3 and 4: pieces 2b, 3 and 4 of `run_exists` (prefix `rp_`, theorems `run_…_pf`) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF ChaosF.S3

lemma rp_scBigH_pos (N : ℕ) (hN : 2 ≤ N) : 0 < scBigH N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold scBigH powScale
  exact Real.rpow_pos_of_pos hNpos _

/-- The block length is at most `scBigH`. -/
lemma rp_blockLen_le (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 0 < scBigH N) : blockLen T N ≤ scBigH N := by
  unfold blockLen
  have hpos : (0 : ℝ) < T / scBigH N := div_pos hT hN
  have hc : T / scBigH N ≤ ⌈T / scBigH N⌉₊ := Nat.le_ceil _
  have hcpos : (0 : ℝ) < ⌈T / scBigH N⌉₊ := by
    exact_mod_cast Nat.ceil_pos.mpr hpos
  rw [div_le_iff₀ hcpos]
  have h2 := (div_le_iff₀ hN).mp hc
  linarith [mul_comm (scBigH N) ((⌈T / scBigH N⌉₊ : ℕ) : ℝ)]

/-- Piece 2b (block length below the padding, `D.tf ≤ blockLen ≤ 2 sc eH N`). -/
theorem run_tf_pad_pf (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N) (te k : ℝ) (m₀ : ℕ) (O : Finset (Fin N)) (l : ℕ),
      (blk E Z te k m₀ O l).tf < pad := by
  by_cases hp : 0 < pad
  · have hy : (0 : ℝ) < 173979 * eta := by unfold eta; norm_num
    have hlim := (tendsto_rpow_neg_atTop hy).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hp))
    refine ⟨max N₀ 2, fun E hE hT N hN hN2 Z te k m₀ O l => ?_⟩
    have hTpos : 0 < E.T := hE.data.T_pos
    have hsc : scBigH N < pad := by
      have h := hN₀ N (le_trans (le_max_left _ _) hN)
      have he : scBigH N = (N : ℝ) ^ (-(173979 * eta)) := by
        unfold scBigH powScale
        congr 1
        push_cast
        ring
      rw [he]
      exact h
    have hL := rp_blockLen_le E.T hTpos N (rp_scBigH_pos N hN2)
    change endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l < pad
    unfold endOf startOf
    have h1 := min_le_left (((l : ℝ) + 1) * blockLen E.T N) te
    have h2 : ((l : ℝ) + 1) * blockLen E.T N = (l : ℝ) * blockLen E.T N + blockLen E.T N := by ring
    linarith
  · exact ⟨0, fun E hE _ _ _ _ _ _ _ _ _ _ => absurd hE.data.pad_pos hp⟩

/-- The fixed-time system of a solution, on the shifted time interval. -/
lemma rp_system {N : ℕ} (E : Env) (Z : ℝ → Config N) (hZ : E.Solution Z) (t₀ tf : ℝ) :
    Sparse.IsSystem E.ζ (E.ε N) Finset.univ 0 tf (fun u => Z (t₀ + u)) (fun _ _ => 0) := by
  have hd : ∀ t, HasDerivAt (fun u => Z (t₀ + u)) (newtonField E.ζ E.β (Z (t₀ + t))) t := fun t =>
    (hZ.2 (t₀ + t)).comp_const_add t₀ t
  have hc : ∀ t i, HasDerivAt (fun u => Z (t₀ + u) i) (newtonField E.ζ E.β (Z (t₀ + t)) i) t :=
    fun t i => hasDerivAt_pi.1 (hd t) i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _ i _ j _ hij
    exact hZ.1 (t₀ + t) i j hij
  · intro i _ t _
    exact (hasFDerivAt_fst.comp_hasDerivAt t (hc t i)).hasDerivWithinAt
  · intro i _ t _
    refine (hasFDerivAt_snd.comp_hasDerivAt t (hc t i)).hasDerivWithinAt.congr_deriv ?_
    simp only [add_zero]
    rfl
  · intro i _
    exact continuousOn_const

/-- Piece 3 (physical blocks): on a solution path, every block is physical (`Block.Physical`) for `N` large. -/
theorem run_physical_piece_pf (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ te : ℝ, te ≤ T → ∀ l < nSteps (blockLen E.T N) te,
      ∀ (k : ℝ) (m₀ : ℕ) (O : Finset (Fin N)), GroupClosed E.φ (blk E Z te k m₀ O l).t₀ ((blk E Z te k m₀ O l).γ 0) O →
        Block.Physical T pad E.f (blk E Z te k m₀ O l) := by
  refine ⟨2, fun E hE hT N hN hN2 Z hZ te hte l hl k m₀ O hO => ?_⟩
  have hTpos : 0 < E.T := hE.data.T_pos
  have hLpos : 0 < blockLen E.T N := by
    unfold blockLen
    apply div_pos hTpos
    exact_mod_cast Nat.ceil_pos.mpr (div_pos hTpos (rp_scBigH_pos N hN2))
  have hL := rp_blockLen_le E.T hTpos N (rp_scBigH_pos N hN2)
  have hlt : (l : ℝ) * blockLen E.T N < te := by
    unfold nSteps at hl
    have h1 : (l : ℝ) < te / blockLen E.T N := Nat.lt_ceil.mp hl
    exact (lt_div_iff₀ hLpos).mp h1
  have hs : scBigH N = sc eH N := (scBigH_eq N).1
  have hspos := rp_scBigH_pos N hN2
  refine ⟨by rw [← hT]; exact hE.flow, ?_, ?_, hE.beta, hE.cut, ?_, hO⟩
  · change (l : ℝ) * blockLen E.T N ∈ Icc 0 T
    exact ⟨by positivity, by linarith⟩
  · change 0 ≤ min (((l : ℝ) + 1) * blockLen E.T N) te - (l : ℝ) * blockLen E.T N ∧
      min (((l : ℝ) + 1) * blockLen E.T N) te - (l : ℝ) * blockLen E.T N ≤ 2 * sc eH N
    have h2 : ((l : ℝ) + 1) * blockLen E.T N = (l : ℝ) * blockLen E.T N + blockLen E.T N := by ring
    have h3 := min_le_left (((l : ℝ) + 1) * blockLen E.T N) te
    have h4 := le_min (show (l : ℝ) * blockLen E.T N ≤ ((l : ℝ) + 1) * blockLen E.T N by linarith) hlt.le
    constructor
    · linarith
    · linarith
  · exact rp_system E Z hZ (startOf (blockLen E.T N) l) (endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l)

lemma rp_entry_nonneg {N : ℕ} (D : Block N) (H : Entries N) (hH : H.IsHistory D) (i : Fin N) (hT : 0 ≤ D.tf) :
    0 ≤ H.entry D i := by
  unfold Entries.entry
  split_ifs
  · exact le_refl _
  · apply Real.sInf_nonneg
    intro x hx
    rcases hx with hx | ⟨i', hi', _, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      linarith
    · exact (hH.range i' hi').1

lemma rp_A_nonneg {N : ℕ} (D : Block N) (H : Entries N) (hH : H.IsHistory D) (u : ℝ) (hu : u ∈ Icc 0 D.tf) (i : Fin N) :
    0 ≤ H.A D u i := by
  unfold Entries.A
  have hT : 0 ≤ D.tf := le_trans hu.1 hu.2
  have hmin : 0 ≤ min u (H.entry D i) := le_min hu.1 (rp_entry_nonneg D H hH i hT)
  apply intervalIntegral.integral_nonneg hmin
  intro v _
  apply Finset.sum_nonneg
  intro k _
  unfold Block.F Sparse.pairF
  exact mul_nonneg (by unfold charge; positivity) (norm_nonneg _)

lemma rp_weight_nonneg {N : ℕ} (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hN : 2 ≤ N)
    (u : ℝ) (hu : u ∈ Icc 0 D.tf) (j : Fin N) : 0 ≤ D.δ₀ j + H.Amax D u j := by
  apply add_nonneg
  · unfold Block.δ₀
    split_ifs <;> (unfold sc; positivity)
  · apply Real.sSup_nonneg
    rintro x ⟨i, _, rfl⟩
    exact rp_A_nonneg D H hH u hu i

/-- Piece 4 (monotonicity used in the assembly): `RegularBounds` weakens when `c` decreases and `m` increases. -/
theorem run_regular_mono_pf {N : ℕ} (H : Entries N) (D : Block N) (f : ℝ → Phase → ℝ) (C c c' : ℝ) (m m' : ℕ)
    (hN : 2 ≤ N) (hC : 0 ≤ C) (hH : H.IsHistory D)
    (hc : c' ≤ c) (hm : m ≤ m') (h : H.RegularBounds D f C c m) : H.RegularBounds D f C c' m' := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 1 ≤ logScale N := st_logScale_one hN
  have hpow : logScale N ^ m ≤ logScale N ^ m' := pow_le_pow_right₀ hlog hm
  have hcpow : (N : ℝ) ^ (-c) ≤ (N : ℝ) ^ (-c') := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hε : 0 ≤ D.ε := by unfold Block.ε coreRadius; positivity
  have hch : 0 ≤ charge N := by unfold charge; positivity
  have hsc : ∀ e : ℝ, 0 < sc e N := fun e => by unfold sc; exact Real.rpow_pos_of_pos hNpos e
  have hhi : ∀ t i, 0 < H.hi D t i := fun t i => by
    unfold Entries.hi
    exact lt_of_lt_of_le (hsc _) (le_max_left _ _)
  have hq : 0 ≤ charge N / D.ε := div_nonneg hch hε
  refine ⟨h.velocity, h.position, ?_, h.shift, h.occupation, ?_, h.displaced, h.secondary, h.exterior⟩
  · intro u hu j hj hk
    obtain ⟨h1, h2⟩ := h.velocity' u hu j hj hk
    exact ⟨h1.trans (by linarith [mul_le_mul_of_nonneg_right hcpow (rp_weight_nonneg D H hH hN u hu j)]), h2⟩
  · intro i t₁ ht₁ t₂ ht₂ hle
    obtain ⟨c1, c2⟩ := h.cross i t₁ ht₁ t₂ ht₂ hle
    have hdt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₂.1
    constructor
    · have hX1 : 0 ≤ 1 / sc (if D.kind i = .primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i :=
        add_nonneg (div_nonneg zero_le_one (hsc _).le) (div_nonneg hdt (hhi _ _).le)
      exact le_trans c1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hq) hX1)
    · have hX2 : 0 ≤ 1 + (t₂ - t₁) / H.hi D t₂ i :=
        add_nonneg zero_le_one (div_nonneg hdt (hhi _ _).le)
      exact le_trans c2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hq) hX2)

end ChaosF.Proofs

end
