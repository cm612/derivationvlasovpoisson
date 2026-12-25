module

public import ChaosF.Section9.Proofs.LngCShellPiece
public import ChaosF.Section9.Proofs.LngCShellFloor
public import ChaosF.Section3.Proofs.CpCapA

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block Entries)
open S9 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The shell impulse contributed by the current labels in a slab box. -/
noncomputable def lngC_cap_g (D : Block N) (H : Entries N) (U w a σ : ℝ)
    (e : cp_Lat) (i : Fin N) : ℝ → ℝ :=
  lngC_shell_piece D H U
    (fun u l => u ∈ Icc 0 D.tf ∧ lngC_floor a w (u - σ) e (D.γ u l).1 (D.γ u l).2) i

/-- Stop the box impulse at the entry of its target, clamped to the slab. -/
noncomputable def lngC_cap_om (D : Block N) (H : Entries N) (U w a σ τ2 : ℝ)
    (e : cp_Lat) (i : Fin N) : ℝ :=
  ∫ u in σ..(min τ2 (max σ (entry D H i))), lngC_cap_g D H U w a σ e i u

/-- The box impulses of one slab are bounded by the integral of `cp_Qp` over the current particles. -/
lemma lngC_cap_slab (D : Block N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (A : Finset (Fin N)) {C₀ s w U a σ τ2 t : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < D.ε)
    (hcore : ∀ y : Pos, ‖coreForce D.ζ D.ε y‖ ≤ C₀ / (D.ε + ‖y‖) ^ 2) (hs : s ^ 2 = charge N / D.ε)
    (hw : 0 < w) (ha : 0 < a) (hσ : 0 ≤ σ) (hστ : σ ≤ τ2) (hτt : τ2 ≤ t) (htf : t ≤ D.tf)
    (hcur : ∀ u, 0 ≤ u → u < t → cur D H u ⊆ A ∧ Sparse.members A (entry D H) u = cur D H u)
    (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N) (X : cp_Lat → ℝ → Pos)
    (hsrc : ∀ e ∈ 𝒞, ∀ u ∈ Icc σ τ2, u < entry D H (j e) → X e u = (D.γ u (j e)).1)
    (G : ℝ → ℝ) (hG : IntervalIntegrable G volume σ τ2)
    (hQG : ∀ u ∈ Ioo σ τ2, ∑ i ∈ cur D H u, cp_Qp D.ε s w {0} (fun _ => σ) (fun _ => τ2) (fun _ => a)
      (fun _ => 𝒞) (fun _ => X) u (D.γ u i).1 (D.γ u i).2 ≤ G u) :
    ∑ e ∈ 𝒞, lngC_cap_om D H U w a σ τ2 e (j e) ≤ C₀ * Real.exp 2 * ∫ u in σ..τ2, G u := by
  have hcharge : 0 ≤ charge N := by
    change 0 ≤ (N : ℝ)⁻¹
    positivity
  obtain ⟨b, hb⟩ : ∃ b : cp_Lat → ℝ, ∀ e, b e = min τ2 (max σ (entry D H (j e))) := ⟨_, fun _ => rfl⟩
  have hb1 : ∀ e, σ ≤ b e := fun e => by rw [hb]; exact le_min hστ (le_max_left _ _)
  have hb2 : ∀ e, b e ≤ τ2 := fun e => by rw [hb]; exact min_le_left _ _
  obtain ⟨_, _, _, hmeas⟩ := lngC_floor_finite hD a w σ
  have hp : 0 < pad := hD.range.1.trans_lt hpad
  have hend : D.t₀ + D.tf < T + pad := add_lt_add_of_le_of_lt hD.start.2 hpad
  have hg (e : cp_Lat) : IntervalIntegrable (lngC_cap_g D H U w a σ e (j e)) volume σ τ2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hστ]
    exact (lngC_shell_piece_integrable D hD hN hp hend H U _ (hmeas e) (j e)
      ⟨hσ.trans hστ, hτt.trans htf⟩).mono_set (Ioc_subset_Ioc_left hσ)
  have hind : ∀ e, IntervalIntegrable ({x | x ≤ b e}.indicator (lngC_cap_g D H U w a σ e (j e))) volume σ τ2 := by
    intro e
    have h := hg e
    rw [intervalIntegrable_iff] at h ⊢
    exact h.indicator (measurableSet_Iic (a := b e))
  have hom : ∀ e, lngC_cap_om D H U w a σ τ2 e (j e) =
      ∫ u in σ..τ2, {x | x ≤ b e}.indicator (lngC_cap_g D H U w a σ e (j e)) u := by
    intro e
    unfold lngC_cap_om
    rw [← hb]
    exact (intervalIntegral.integral_indicator ⟨hb1 e, hb2 e⟩).symm
  have hsum : IntervalIntegrable (fun u => ∑ e ∈ 𝒞, {x | x ≤ b e}.indicator (lngC_cap_g D H U w a σ e (j e)) u)
      volume σ τ2 := by
    have := IntervalIntegrable.sum 𝒞 (f := fun e => {x | x ≤ b e}.indicator (lngC_cap_g D H U w a σ e (j e)))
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
  have hle : ∀ e ∈ 𝒞, {x | x ≤ b e}.indicator (lngC_cap_g D H U w a σ e (j e)) u ≤ ∑ i ∈ cur D H u, h e i := by
    intro e he
    by_cases hc : u ≤ b e
    · rw [Set.indicator_of_mem (s := {x | x ≤ b e}) hc]
      have hlt : u < b e := lt_of_le_of_ne hc (fun heq => h3 (heq ▸ Finset.mem_image_of_mem _ he))
      have hent : u < entry D H (j e) := by
        rw [hb] at hlt
        rcases lt_max_iff.1 (lt_min_iff.1 hlt).2 with h4 | h4
        · exact absurd h4 (not_lt.2 hu1.le)
        · exact h4
      have hX := hsrc e he u ⟨hu1.le, hu2.le⟩ hent
      letI (i : Fin N) : Decidable (u ∈ Icc 0 D.tf ∧
          lngC_floor a w (u - σ) e (D.γ u i).1 (D.γ u i).2) := Classical.propDecidable _
      unfold lngC_cap_g lngC_shell_piece
      refine (Finset.sum_le_sum (g := fun i => h e i) fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => h e i) (Finset.filter_subset _ _) fun i _ _ => hh0 e i)
      obtain ⟨_, _, hfl⟩ := (Finset.mem_filter.mp hi).2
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
