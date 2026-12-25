module

public import ChaosF.Section9.Proofs.LngCCapSlab
public import ChaosF.Section9.Proofs.LngCSlowGeometry
public import ChaosF.Section9.Proofs.LngCSlowForce

/-! Bound the positive floor-box impulses by the slow test on one slab. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 MeasureTheory Set Classical

private lemma lngC_slow_point {ζ : ℝ → ℝ} {ε L C₀ a w σ u : ℝ}
    (hC₀ : 0 ≤ C₀) (hε : 0 < ε) (hL : 1 ≤ L) (ha : 0 < a) (hw : 0 < w)
    (hcore : ∀ y : Pos, ‖coreForce ζ ε y‖ ≤ C₀ / (ε + ‖y‖)^2)
    {e : cp_Lat} {p : Phase} (hfloor : lngC_floor a w (u - σ) e p.1 p.2)
    (d y : Pos) (hd : ‖d‖ = 1) :
    ‖coreForce ζ ε y‖ ≤ (2 * C₀ / ε) *
      lngC_slow_Q L ε w (w • mx_pt e) (Sparse.mark a σ u p) (inner ℝ d y) := by
  have hclose := lngC_slow_box ha hw hfloor
  have hscaled : ‖w⁻¹ • (Sparse.mark a σ u p - w • mx_pt e)‖ ≤ 5 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), inv_mul_le_iff₀ hw]
    linarith
  have hb : 1/2 ≤ lngC_slow_B L w (w • mx_pt e) (Sparse.mark a σ u p) :=
    lngC_slow_bump_one hL hscaled
  have hi := abs_real_inner_le_norm d y
  rw [hd, one_mul] at hi
  have hden : ε * (ε + |inner ℝ d y|) ≤ (ε + ‖y‖)^2 := by
    calc
      _ ≤ (ε + ‖y‖) * (ε + ‖y‖) := mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (add_le_add le_rfl hi) (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ C₀ / (ε + ‖y‖)^2 := hcore y
    _ ≤ C₀ / (ε * (ε + |inner ℝ d y|)) := div_le_div_of_nonneg_left hC₀ (by positivity) hden
    _ = (2 * C₀ / ε) * ((1/2) / (ε + |inner ℝ d y|)) := by
      field_simp [hε.ne', (show 0 < ε + |inner ℝ d y| by positivity).ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (by positivity)

lemma lngC_slow_slab {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    {C₀ L w U a σ τ2 t : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < D.ε) (hL : 1 ≤ L)
    (hcore : ∀ y : Pos, ‖coreForce D.ζ D.ε y‖ ≤ C₀ / (D.ε + ‖y‖) ^ 2)
    (hw : 0 < w) (ha : 0 < a) (hσ : 0 ≤ σ) (hστ : σ ≤ τ2) (hτt : τ2 ≤ t) (htf : t ≤ D.tf)
    (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (hd : ∀ e ∈ 𝒞, ‖d e‖ = 1)
    (G : ℝ → ℝ) (hG : IntervalIntegrable G volume σ τ2)
    (hQG : ∀ u ∈ Ioo σ τ2, ∑ e ∈ 𝒞.filter (fun e => u < entry D H (j e)),
      ∑ i ∈ cur D H u, lngC_slow_Q L D.ε w (w • mx_pt e) (Sparse.mark a σ u (D.γ u i))
        (inner ℝ (d e) ((D.γ u i).1 - (D.γ u (j e)).1)) ≤ G u) :
    ∑ e ∈ 𝒞, lngC_cap_om D H U w a σ τ2 e (j e) ≤
      2 * C₀ * (charge N / D.ε) * ∫ u in σ..τ2, G u := by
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
  let Q (e : cp_Lat) (i : Fin N) := lngC_slow_Q L D.ε w (w • mx_pt e)
    (Sparse.mark a σ u (D.γ u i)) (inner ℝ (d e) ((D.γ u i).1 - (D.γ u (j e)).1))
  let K := 2 * C₀ * (charge N / D.ε)
  have hK : 0 ≤ K := by positivity
  have hQ₀ (e : cp_Lat) (i : Fin N) : 0 ≤ Q e i :=
    lngC_slow_Q_nonneg (zero_le_one.trans hL) hε _ _ _ _
  have hle : ∀ e ∈ 𝒞, {x | x ≤ b e}.indicator (lngC_cap_g D H U w a σ e (j e)) u ≤
      if u < entry D H (j e) then K * ∑ i ∈ cur D H u, Q e i else 0 := by
    intro e he
    by_cases hc : u ≤ b e
    · rw [Set.indicator_of_mem (s := {x | x ≤ b e}) hc]
      have hlt : u < b e := lt_of_le_of_ne hc (fun heq => h3 (heq ▸ Finset.mem_image_of_mem _ he))
      have hent : u < entry D H (j e) := by
        rw [hb] at hlt
        rcases lt_max_iff.mp (lt_min_iff.mp hlt).2 with h | h
        · exact (hu1.not_gt h).elim
        · exact h
      rw [ite_eq_left hent, Finset.mul_sum]
      letI (i : Fin N) : Decidable (u ∈ Icc 0 D.tf ∧
          lngC_floor a w (u - σ) e (D.γ u i).1 (D.γ u i).2) := Classical.propDecidable _
      unfold lngC_cap_g lngC_shell_piece
      refine (Finset.sum_le_sum (g := fun i => K * Q e i) fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          mul_nonneg hK (hQ₀ e i))
      obtain ⟨_, _, hfloor⟩ := (Finset.mem_filter.mp hi).2
      have hn := lngC_slow_point hC₀ hε hL ha hw hcore hfloor (d e)
        ((D.γ u i).1 - (D.γ u (j e)).1) (hd e he)
      change charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u (j e)).1)‖ ≤ _
      refine (mul_le_mul_of_nonneg_left hn hcharge).trans_eq ?_
      unfold K Q
      ring
    · rw [Set.indicator_of_notMem (s := {x | x ≤ b e}) hc]
      split_ifs
      · exact mul_nonneg hK (Finset.sum_nonneg fun i _ => hQ₀ e i)
      · exact le_rfl
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hQG u ⟨hu1, hu2⟩) hK

end ChaosF.Proofs
