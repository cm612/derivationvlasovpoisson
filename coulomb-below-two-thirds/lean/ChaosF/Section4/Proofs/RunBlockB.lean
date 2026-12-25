module

public import ChaosF.Section4.Proofs.RunBlockA

/-! # Part F, Section 3, piece 2 (B): monotonicity in the constants, union of omitted sets, the time grid -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF ChaosF.S3

theorem run_logScale_nonneg (N : ℕ) (hN : 1 ≤ N) : 0 ≤ logScale N := by
  unfold logScale RepulsiveChaos.logScale
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

theorem run_L_nonneg (N : ℕ) : 0 ≤ likelihoodScale N := by
  unfold likelihoodScale; positivity

theorem run_sc_nonneg (e : ℝ) (N : ℕ) : 0 ≤ sc e N := by
  unfold sc; positivity

theorem run_visitOK_C {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {Z : Config N} {O : Finset (Fin N)}
    {m : ℕ} {K C C' : ℝ} (h : VisitOK φ t₀ Z O m K C) (hC : 0 < C) (hCC : C ≤ C') :
    VisitOK φ t₀ Z O m K C' := by
  refine ⟨fun τ hτ => ?_, fun τ τ' hτ hτ' D' hD' => ?_⟩
  · exact run_bound_mono (h.1 τ hτ) (Nat.cast_nonneg _) hC (by positivity) hCC
  · exact run_bound_mono (h.2 τ τ' hτ hτ' D' hD') (Nat.cast_nonneg _) hC (by positivity) hCC

theorem run_listOK_C {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {Z : Config N} {O : Finset (Fin N)}
    {m m₀ : ℕ} {K κ c₁ C C' : ℝ} (h : ListOK φ t₀ Z O m m₀ K κ c₁ C) (hC : 0 < C) (hCC : C ≤ C') :
    ListOK φ t₀ Z O m m₀ K κ c₁ C' := by
  intro L₁ L₂ D' h1 h2 h3 h4 h5
  obtain ⟨hA, hB⟩ := h L₁ L₂ D' h1 h2 h3 h4 h5
  exact ⟨run_bound_mono hA (Nat.cast_nonneg _) hC (run_L_nonneg N) hCC,
    fun hD 𝒯 h𝒯 hT => run_bound_mono (hB hD 𝒯 h𝒯 hT) (Nat.cast_nonneg _) hC (run_L_nonneg N) hCC⟩

theorem run_forest1_C {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ β k : ℝ} {Z : Config N} {m m₀ : ℕ}
    {K Λ C C' : ℝ} (h : ForestOK₁ φ t₀ β k Z m m₀ K Λ C) (hk : 0 ≤ k) (hC : 0 < C) (hCC : C ≤ C') :
    ForestOK₁ φ t₀ β k Z m m₀ K Λ C' := by
  intro g hg1 hg2 l U₂ hU Lst hLst hcard Vs hVs hv 𝒯 h𝒯 hT
  exact run_bound_mono (h g hg1 hg2 l hU Lst hLst hcard Vs hVs hv 𝒯 h𝒯 hT) (Nat.cast_nonneg _) hC hk hCC

theorem run_onelist_C {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ k : ℝ} {Z : Config N} {m : ℕ}
    {K C C' : ℝ} (h : OneListOK φ t₀ k Z m K C) (hC : 0 < C) (hCC : C ≤ C') :
    OneListOK φ t₀ k Z m K C' := by
  intro Lst hL hOk
  exact run_bound_mono (h Lst hL hOk) (Nat.cast_nonneg _) hC (by positivity) hCC

theorem run_refTests_C {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ β k : ℝ} {Z : Config N} {m₀ : ℕ}
    {K C C' : ℝ} {O : Finset (Fin N)} (h : RefTests φ t₀ β k Z m₀ K C O) (hL : 0 ≤ logScale N)
    (hC : 0 < C) (hCC : C ≤ C') : RefTests φ t₀ β k Z m₀ K C' O where
  size := h.size
  speed := h.speed
  ball := fun u hu x => le_trans (h.ball u hu x) (mul_le_mul_of_nonneg_right hCC (pow_nonneg hL 3))
  ball_medium := fun u hu x => le_trans (h.ball_medium u hu x) hCC
  ball_secondary := fun u hu x => le_trans (h.ball_secondary u hu x) hCC
  tracks := by
    intros
    exact le_trans (by apply h.tracks <;> assumption) (mul_le_mul_of_nonneg_right hCC hL)
  tracks_alpha := by
    intros
    exact le_trans (by apply h.tracks_alpha <;> assumption) (mul_le_mul_of_nonneg_right hCC hL)
  tracks_short := by
    intros
    exact le_trans (by apply h.tracks_short <;> assumption) (mul_le_mul_of_nonneg_right hCC hL)
  tracks_mid := by
    intros
    exact le_trans (by apply h.tracks_mid <;> assumption) (mul_le_mul_of_nonneg_right hCC hL)
  tracks_add := by
    intros
    exact le_trans (by apply h.tracks_add <;> assumption) (mul_le_mul_of_nonneg_right hCC hL)
  marks := by
    intros
    exact run_bound_mono (by apply h.marks <;> assumption) (Nat.cast_nonneg _) hC (pow_nonneg hL 40) hCC

/-- Choice of one omitted set for each index, and the union: the union is at most the sum of the bounds. -/
theorem run_choose_union {N : ℕ} {ι : Type*} [DecidableEq ι] (I : Finset ι) (P : ι → Finset (Fin N) → Prop)
    (b : ℝ) (h : ∀ i ∈ I, ∃ O : Finset (Fin N), P i O ∧ (O.card : ℝ) ≤ b) :
    ∃ A : Finset (Fin N), (A.card : ℝ) ≤ I.card * b ∧ ∀ i ∈ I, ∃ O : Finset (Fin N), O ⊆ A ∧ P i O := by
  choose! f hf1 hf2 using h
  refine ⟨I.biUnion f, ?_, fun i hi => ⟨f i, Finset.subset_biUnion_of_mem f hi, hf1 i hi⟩⟩
  have h1 : (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := Finset.card_biUnion_le
  have h2 : ((∑ i ∈ I, (f i).card : ℕ) : ℝ) ≤ ∑ i ∈ I, b := by
    push_cast
    exact Finset.sum_le_sum (fun i hi => hf2 i hi)
  have h3 : (∑ i ∈ I, b) = I.card * b := by simp
  have h4 : ((I.biUnion f).card : ℝ) ≤ ((∑ i ∈ I, (f i).card : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

theorem run_scBigH (N : ℕ) : scBigH N = sc eH N := by
  simp [scBigH, powScale, sc, eH, eta]

/-- The exponent of the time grid: `K2 = ∑ |x eP|` over the finite set of exponents. -/
noncomputable def runK2 (𝒵 : Finset ℝ) : ℝ := ∑ x ∈ 𝒵, |x * eP|

/-- The time grid: block starts and restart times (clamped to `[0,T]`). -/
noncomputable def runGrid (T : ℝ) (N : ℕ) (𝒵 : Finset ℝ) : Finset ℝ :=
  (Finset.range (⌈T / blockLen T N⌉₊ + 1)).image (fun l : ℕ => min T (startOf (blockLen T N) l)) ∪
    ((Finset.range (⌈T / blockLen T N⌉₊ + 1)) ×ˢ (𝒵 ×ˢ Finset.range (⌈(N : ℝ) ^ runK2 𝒵⌉₊ + 1))).image
      (fun q : ℕ × ℝ × ℕ => min T (startOf (blockLen T N) q.1 + (q.2.2 : ℝ) * sc (eH - q.2.1 * eP) N))

/-- `blockLen ≤ sc eH N`, and `T / blockLen = ⌈T / sc eH N⌉`. -/
theorem run_blockLen_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) :
    0 < blockLen T N ∧ blockLen T N ≤ sc eH N ∧ T / blockLen T N = (⌈T / sc eH N⌉₊ : ℝ) := by
  have hs : 0 < sc eH N := by
    unfold sc
    apply Real.rpow_pos_of_pos
    exact_mod_cast (show 0 < N by omega)
  have hc1 : (1 : ℝ) ≤ ⌈T / sc eH N⌉₊ := by
    have : 0 < T / sc eH N := div_pos hT hs
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 this).ne'
  have hcpos : (0 : ℝ) < ⌈T / sc eH N⌉₊ := by linarith
  have hb : blockLen T N = T / ⌈T / sc eH N⌉₊ := by
    unfold blockLen; rw [run_scBigH]
  have hbpos : 0 < blockLen T N := by rw [hb]; exact div_pos hT hcpos
  have hle : blockLen T N ≤ sc eH N := by
    rw [hb, div_le_iff₀ hcpos]
    have := Nat.le_ceil (T / sc eH N)
    rw [div_le_iff₀ hs] at this
    linarith
  refine ⟨hbpos, hle, ?_⟩
  rw [hb]
  field_simp

end ChaosF.Proofs

end
