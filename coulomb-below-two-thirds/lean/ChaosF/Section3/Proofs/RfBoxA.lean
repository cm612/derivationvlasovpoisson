module

public import ChaosF.Section3.Proofs.RfSlab

/-! # Part F, Section 3: the sources bound for `rf_box_piece` (FILE RfBoxA, prefix `rf_bx_`)

Per slab: the tubes of `rf_sl_fam` with the box width `w = sc eW N / J₂`, the sources of `cp_cap_src` for the boxes of positive
weight, and the bound of the box impulses by `cp_Qp` (`cp_cap_point`).  The slabs are concatenated by `rf_Fam_append`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- A continuous function with a derivative bounded by `C` off a finite set is `C`-Lipschitz (in integrated form). -/
lemma rf_bx_lip {V Vd : ℝ → Pos} {C t : ℝ} (hC : 0 ≤ C) (J : Finset ℝ) (hV : Continuous V)
    (hd : ∀ u ∈ Ioo 0 t, u ∉ J → HasDerivAt V (Vd u) u ∧ ‖Vd u‖ ≤ C) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ t) : ‖V y - V x‖ ≤ C * (y - x) := by
  have hae : ∀ᵐ u ∂volume, u ∈ uIoc x y → HasDerivAt V (deriv V u) u ∧ ‖deriv V u‖ ≤ C := by
    have hc : ((insert y J : Finset ℝ) : Set ℝ).Countable := (insert y J).countable_toSet
    filter_upwards [hc.ae_notMem volume] with u hu huI
    rw [uIoc_of_le hxy] at huI
    rw [Finset.mem_coe, Finset.mem_insert, not_or] at hu
    have h := hd u ⟨lt_of_le_of_lt hx huI.1, lt_of_lt_of_le (lt_of_le_of_ne huI.2 hu.1) hy⟩ hu.2
    rw [h.1.deriv]
    exact h
  have hb : ∀ᵐ u ∂volume, u ∈ uIoc x y → ‖deriv V u‖ ≤ C := by
    filter_upwards [hae] with u hu h using (hu h).2
  have hi : IntervalIntegrable (deriv V) volume x y := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const
      (aestronglyMeasurable_deriv V _) ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2 hb
  have heq : ∫ u in x..y, deriv V u = V y - V x := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le V (deriv V) hxy (s := (J : Set ℝ)) J.countable_toSet
      hV.continuousOn (fun u hu => ?_) hi
    have h := hd u ⟨lt_of_le_of_lt hx hu.1.1, lt_of_lt_of_le hu.1.2 hy⟩ (fun h => hu.2 (Finset.mem_coe.2 h))
    rw [h.1.deriv]
    exact h.1
  rw [← heq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae hb).trans (le_of_eq ?_)
  rw [abs_of_nonneg (sub_nonneg.2 hxy)]

/-- The box impulses of one slab are bounded by the integral of `cp_Qp` over the current particles. -/
lemma rf_bx_slab (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (A : Finset (Fin N)) {C₀ s w U a σ τ2 t : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < D.ε)
    (hcore : ∀ y : Pos, ‖coreForce D.ζ D.ε y‖ ≤ C₀ / (D.ε + ‖y‖) ^ 2) (hs : s ^ 2 = charge N / D.ε)
    (hw : 0 < w) (ha : 0 < a) (hσ : 0 ≤ σ) (hστ : σ ≤ τ2) (hτt : τ2 ≤ t) (htf : t ≤ D.tf)
    (hcur : ∀ u, 0 ≤ u → u < t → H.cur D u ⊆ A ∧ Sparse.members A (H.entry D) u = H.cur D u)
    (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N) (X : cp_Lat → ℝ → Pos)
    (hsrc : ∀ e ∈ 𝒞, ∀ u ∈ Icc σ τ2, u < H.entry D (j e) → X e u = (D.γ u (j e)).1)
    (G : ℝ → ℝ) (hG : IntervalIntegrable G volume σ τ2)
    (hQG : ∀ u ∈ Ioo σ τ2, ∑ i ∈ H.cur D u, cp_Qp D.ε s w {0} (fun _ => σ) (fun _ => τ2) (fun _ => a)
      (fun _ => 𝒞) (fun _ => X) u (D.γ u i).1 (D.γ u i).2 ≤ G u) :
    ∑ e ∈ 𝒞, rf_sl_om D H U w a σ τ2 e (j e) ≤ C₀ * Real.exp 2 * ∫ u in σ..τ2, G u := by
  have hcharge : 0 ≤ charge N := by
    change 0 ≤ (N : ℝ)⁻¹
    positivity
  obtain ⟨b, hb⟩ : ∃ b : cp_Lat → ℝ, ∀ e, b e = min τ2 (max σ (H.entry D (j e))) := ⟨_, fun _ => rfl⟩
  have hb1 : ∀ e, σ ≤ b e := fun e => by rw [hb]; exact le_min hστ (le_max_left _ _)
  have hb2 : ∀ e, b e ≤ τ2 := fun e => by rw [hb]; exact min_le_left _ _
  have hg : ∀ e, IntervalIntegrable (rf_sl_g D H U w a σ e (j e)) volume σ τ2 := fun e =>
    rf_sl_g_ii D hD hN hpad H U w a σ e (j e) hσ hστ (hτt.trans htf)
  have hind : ∀ e, IntervalIntegrable ({x | x ≤ b e}.indicator (rf_sl_g D H U w a σ e (j e))) volume σ τ2 := by
    intro e
    have h := hg e
    rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator (measurableSet_Iic (a := b e))
  have hom : ∀ e, rf_sl_om D H U w a σ τ2 e (j e) =
      ∫ u in σ..τ2, {x | x ≤ b e}.indicator (rf_sl_g D H U w a σ e (j e)) u := by
    intro e
    unfold rf_sl_om
    rw [← hb]
    exact (intervalIntegral.integral_indicator ⟨hb1 e, hb2 e⟩).symm
  have hsum : IntervalIntegrable (fun u => ∑ e ∈ 𝒞, {x | x ≤ b e}.indicator (rf_sl_g D H U w a σ e (j e)) u)
      volume σ τ2 := by
    have := IntervalIntegrable.sum 𝒞 (f := fun e => {x | x ≤ b e}.indicator (rf_sl_g D H U w a σ e (j e)))
      (fun e _ => hind e)
    simpa only [Finset.sum_fn] using this
  rw [Finset.sum_congr rfl fun e _ => hom e, ← intervalIntegral.integral_finsetSum fun e _ => hind e,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict hστ hsum (hG.const_mul _) ?_
  have hcount : ((insert σ (insert τ2 (𝒞.image b)) : Finset ℝ) : Set ℝ).Countable :=
    (insert σ (insert τ2 (𝒞.image b))).countable_toSet
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hcount.ae_notMem volume] with u hu huI
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, not_or, not_or] at hu
  obtain ⟨h1, h2, h3⟩ := hu
  have hu1 : σ < u := lt_of_le_of_ne huI.1 (Ne.symm h1)
  have hu2 : u < τ2 := lt_of_le_of_ne huI.2 h2
  have hu0 : 0 ≤ u := hσ.trans hu1.le
  have hut : u < t := lt_of_lt_of_le hu2 hτt
  obtain ⟨hsub, -⟩ := hcur u hu0 hut
  obtain ⟨h, hh⟩ : ∃ h : cp_Lat → Fin N → ℝ, ∀ e i, h e i = if (∀ c : Fin 3,
      ⌊((D.γ u i).1 c - (u - σ) * (D.γ u i).2 c) / (a * w)⌋ = e.1 c) ∧
      (∀ c : Fin 3, ⌊(D.γ u i).2 c / w⌋ = e.2 c) then
        charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - X e u)‖ else 0 := ⟨_, fun _ _ => rfl⟩
  have hh0 : ∀ e i, 0 ≤ h e i := fun e i => by
    rw [hh]; split_ifs
    · exact mul_nonneg hcharge (norm_nonneg _)
    · exact le_rfl
  have hle : ∀ e ∈ 𝒞, {x | x ≤ b e}.indicator (rf_sl_g D H U w a σ e (j e)) u ≤ ∑ i ∈ H.cur D u, h e i := by
    intro e he
    by_cases hc : u ≤ b e
    · rw [Set.indicator_of_mem (s := {x | x ≤ b e}) hc]
      have hlt : u < b e := lt_of_le_of_ne hc (fun heq => h3 (heq ▸ Finset.mem_image_of_mem _ he))
      have hent : u < H.entry D (j e) := by
        rw [hb] at hlt
        rcases lt_max_iff.1 (lt_min_iff.1 hlt).2 with h4 | h4
        · exact absurd h4 (not_lt.2 hu1.le)
        · exact h4
      have hX := hsrc e he u ⟨hu1.le, hu2.le⟩ hent
      unfold rf_sl_g
      refine (Finset.sum_le_sum (g := fun i => h e i) fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => h e i) (Finset.filter_subset _ _) fun i _ _ => hh0 e i)
      obtain ⟨-, -, -, hfl⟩ := (Finset.mem_filter.1 hi).2
      rw [hh, ite_eq_left ⟨fun c => (hfl c).1, fun c => (hfl c).2⟩, hX]
      exact le_of_eq rfl
    · rw [Set.indicator_of_notMem (s := {x | x ≤ b e}) hc]
      exact Finset.sum_nonneg fun i _ => hh0 e i
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQG u ⟨hu1, hu2⟩) (mul_nonneg hC₀ (Real.exp_pos 2).le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => hh e i)) ?_
  exact cp_cap_point (ζ := D.ζ) (ε := D.ε) (q := charge N) (s := s) (w := w) (u₀ := σ) (a := a)
    (t₂ := τ2) (u := u) hε hcharge hs hw ha hC₀ hcore 𝒞 X (D.γ u i).1 (D.γ u i).2 ⟨hu1.le, hu2⟩

end ChaosF.Proofs
