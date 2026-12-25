module

public import ChaosF.Section7.Proofs.SignedIncrMarkerSupport
public import ChaosF.Section6.Proofs.NotCandidate
public import ChaosF.Section6.Proofs.GuardScales
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Section6.Proofs.RestoreProfiles
public import ChaosF.Level1.Proofs.MarkerProperties
public import ChaosF.Section7.SignedDefs

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6 ChaosF.Proofs

theorem mkr_clip_norm (x : Pos) : ‖clip x‖ ≤ 1 := by
  unfold clip
  split_ifs with h
  · exact h
  · simp

theorem mkr_glue_norm {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) :
    ∀ l, ‖glue M ξ ω l‖ ≤ 1 := by
  intro l
  unfold glue
  split_ifs <;> exact mkr_clip_norm _

theorem mkr_freeze_norm {N n : ℕ} (M : Fin n → Fin N × Fin N) (C : Finset (Fin n)) (e : Fin n)
    (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1) : ∀ l, ‖freeze M C e ξ l‖ ≤ 1 := by
  intro l
  unfold freeze
  split_ifs
  · simp
  · exact hξ l

theorem mkr_label_ne {N n : ℕ} {M : Fin n → Fin N × Fin N} (hm : IsMatching M) {e d : Fin n} (hed : e ≠ d) :
    (M e).1 ≠ (M d).1 ∧ (M e).1 ≠ (M d).2 ∧ (M e).2 ≠ (M d).1 ∧ (M e).2 ≠ (M d).2 := by
  refine ⟨fun h => hed ?_, fun h => ?_, fun h => ?_, fun h => hed ?_⟩
  · exact Sum.inl_injective (hm (a₁ := Sum.inl e) (a₂ := Sum.inl d) h)
  · exact absurd (hm (a₁ := Sum.inl e) (a₂ := Sum.inr d) h) Sum.inl_ne_inr
  · exact absurd (hm (a₁ := Sum.inr e) (a₂ := Sum.inl d) h) Sum.inr_ne_inl
  · exact Sum.inr_injective (hm (a₁ := Sum.inr e) (a₂ := Sum.inr d) h)

theorem mkr_mw_zero {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1) (A : ℝ) (hA : 8 ≤ A)
    (i k : Fin N) (hik : i ≠ k) (hna : ¬ (F.cgraph s Zh A).Adj i k) (Em : ℝ → ℝ) :
    F.mw s (shift Zh ξ) Em i k = 0 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by norm_num) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  unfold Pred.mw
  exact signed_incr_marker_nonadj s Zh P Bs T pad Cf cf h hP (scRf N) A rfl hR hA i k hik hna Em
    (fun t => (F.rel s (shift Zh ξ) i k t).1)
    (fun t ht => (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k t ht))

theorem mkr_sup_diff {E₁ E₂ ω : ℝ → ℝ} (hE₂ : ∀ t, 0 ≤ E₂ t ∧ E₂ t ≤ 1) (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1)
    (y : ℝ → Pos) (R a T : ℝ) (ξ : Pos) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t ∈ Icc a T, |E₁ t - E₂ t| ≤ δ) :
    markerSup E₁ y R ω a T ξ ≤ markerSup E₂ y R ω a T ξ + δ := by
  have h0 := (markerSup_bounds hE₂ hω y R a T ξ).1
  unfold markerSup at h0 ⊢
  refine Real.iSup_le (fun t => ?_) (by linarith)
  have hbdd : BddAbove (Set.range fun s : Icc a T => E₂ s * ω (R⁻¹ * ‖y s + R • ξ‖)) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact (mul_unit_bounds (hE₂ s) (hω _)).2⟩
  have hle : E₂ t * ω (R⁻¹ * ‖y t + R • ξ‖) ≤
      ⨆ s : Icc a T, E₂ s * ω (R⁻¹ * ‖y s + R • ξ‖) := le_ciSup hbdd t
  have hw := hω (R⁻¹ * ‖y t + R • ξ‖)
  have hd := h (t : ℝ) t.2
  have hsplit : E₁ t * ω (R⁻¹ * ‖y t + R • ξ‖) - E₂ t * ω (R⁻¹ * ‖y t + R • ξ‖)
      = (E₁ t - E₂ t) * ω (R⁻¹ * ‖y t + R • ξ‖) := by ring
  have hd2 : (E₁ t - E₂ t) * ω (R⁻¹ * ‖y t + R • ξ‖) ≤ δ := by
    calc (E₁ t - E₂ t) * ω (R⁻¹ * ‖y t + R • ξ‖)
        ≤ |E₁ t - E₂ t| * ω (R⁻¹ * ‖y t + R • ξ‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hw.1
      _ ≤ δ * 1 := mul_le_mul hd hw.2 hw.1 hδ
      _ = δ := mul_one δ
  linarith

theorem mkr_markerW_diff {E₁ E₂ : ℝ → ℝ} {ω : ℝ → ℝ} {ψ : Pos → ℝ}
    (hE₁ : ∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1) (hE₂ : ∀ t, 0 ≤ E₂ t ∧ E₂ t ≤ 1)
    (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1) (hωc : Continuous ω)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ x, ψ x = 1) (x : ℝ → Pos) (R a T : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t ∈ Icc a T, |E₁ t - E₂ t| ≤ δ) :
    |PartF.Level1.markerW E₁ x R ω ψ a T - PartF.Level1.markerW E₂ x R ω ψ a T| ≤ δ := by
  have hψint : Integrable ψ := by
    by_contra hn
    rw [integral_undef hn] at hψ1
    norm_num at hψ1
  have hint : ∀ E : ℝ → ℝ, (∀ t, 0 ≤ E t ∧ E t ≤ 1) →
      Integrable (fun ξ : Pos => ψ ξ * markerSup E x R ω a T ξ) := by
    intro E hE
    refine Integrable.mono' hψint ?_ (ae_of_all _ fun ξ => ?_)
    · exact hψint.aestronglyMeasurable.mul
        (markerSup_measurable hE hω hωc x R a T).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 ξ)]
      refine mul_le_of_le_one_right (hψ0 ξ) ?_
      rw [abs_of_nonneg (markerSup_bounds hE hω x R a T ξ).1]
      exact (markerSup_bounds hE hω x R a T ξ).2
  have hbound : ∀ ξ : Pos,
      ‖ψ ξ * markerSup E₁ x R ω a T ξ - ψ ξ * markerSup E₂ x R ω a T ξ‖ ≤ ψ ξ * δ := by
    intro ξ
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hψ0 ξ)]
    refine mul_le_mul_of_nonneg_left ?_ (hψ0 ξ)
    rw [abs_le]
    have h12 := mkr_sup_diff hE₂ hω x R a T ξ hδ h
    have h21 := mkr_sup_diff hE₁ hω x R a T ξ hδ (fun t ht => by rw [abs_sub_comm]; exact h t ht)
    constructor <;> linarith
  rw [markerW_eq, markerW_eq, ← integral_sub (hint E₁ hE₁) (hint E₂ hE₂), ← Real.norm_eq_abs]
  calc ‖∫ ξ, (ψ ξ * markerSup E₁ x R ω a T ξ - ψ ξ * markerSup E₂ x R ω a T ξ)‖
      ≤ ∫ ξ, ψ ξ * δ := norm_integral_le_of_norm_le (hψint.mul_const _) (ae_of_all _ hbound)
    _ = δ := by rw [integral_mul_const, hψ1, one_mul]

theorem mkr_mw_mem {F : Pred} {N : ℕ} {s : ℝ} (hP : F.P.Ok) (Z : Config N) (Em : ℝ → ℝ)
    (hEm : ∀ t, 0 ≤ Em t ∧ Em t ≤ 1) (i k : Fin N) : F.mw s Z Em i k ∈ Icc (0:ℝ) 1 := by
  unfold Pred.mw
  exact pi_markerW_bounds Em hEm F.P.ωm hP.ωm.2.1 F.P.ψm hP.ψm.nonneg hP.ψm.one _ _ _ _

theorem mkr_mw_diff {F : Pred} {N : ℕ} {s : ℝ} (hP : F.P.Ok) (Z : Config N) {E₁ E₂ : ℝ → ℝ}
    (hE₁ : ∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1) (hE₂ : ∀ t, 0 ≤ E₂ t ∧ E₂ t ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t, |E₁ t - E₂ t| ≤ δ) (i k : Fin N) :
    |F.mw s Z E₁ i k - F.mw s Z E₂ i k| ≤ δ := by
  unfold Pred.mw
  exact mkr_markerW_diff hE₁ hE₂ hP.ωm.2.1 hP.ωm.1.continuous hP.ψm.nonneg hP.ψm.one _ _ _ _ hδ
    (fun t _ => h t)

theorem mkr_prod_pair {a b c d δ : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (h1 : |a - c| ≤ δ) (h2 : |b - d| ≤ δ) :
    |(1 - a) * (1 - b) - (1 - c) * (1 - d)| ≤ 2 * δ := by
  rw [show (1 - a) * (1 - b) - (1 - c) * (1 - d) = (1 - a) * (d - b) + (1 - d) * (c - a) by ring]
  have e1 : |d - b| ≤ δ := by rw [abs_sub_comm]; exact h2
  have e2 : |c - a| ≤ δ := by rw [abs_sub_comm]; exact h1
  have f1 : (1 - a) * |d - b| ≤ δ :=
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ha.1])).trans e1
  have f2 : (1 - d) * |c - a| ≤ δ :=
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hd.1])).trans e2
  have g1 : |(1 - a) * (d - b)| = (1 - a) * |d - b| := by
    rw [abs_mul, abs_of_nonneg (by linarith [ha.2])]
  have g2 : |(1 - d) * (c - a)| = (1 - d) * |c - a| := by
    rw [abs_mul, abs_of_nonneg (by linarith [hd.2])]
  calc |(1 - a) * (d - b) + (1 - d) * (c - a)|
      ≤ |(1 - a) * (d - b)| + |(1 - d) * (c - a)| := abs_add_le _ _
    _ ≤ 2 * δ := by rw [g1, g2]; linarith

theorem mkr_unit_diff {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : |x - y| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩

theorem mkr_outMark_diff {P : Prof} (K : NNReal) (hK : LipschitzWith K P.φm) {N : ℕ} {s b : ℝ}
    (hsb : s ≤ b) (hd : b - s ≤ sch1 N) (hs1 : 0 < sch1 N) (hM : 0 < hMark N) (t : ℝ) :
    |outMark P N s t - outMark P N b t| ≤ max 1 (K : ℝ) * (sch1 N / hMark N) := by
  have hK0 : (0:ℝ) ≤ K := NNReal.coe_nonneg K
  simp only [outMark]
  have hl := hK.dist_le_mul ((t - s) / hMark N) ((t - b) / hMark N)
  rw [Real.dist_eq, Real.dist_eq,
    show (t - s) / hMark N - (t - b) / hMark N = (b - s) / hMark N by ring,
    abs_of_nonneg (div_nonneg (by linarith) hM.le)] at hl
  have h3 : (b - s) / hMark N ≤ sch1 N / hMark N := div_le_div_of_nonneg_right hd hM.le
  have h4 : (K : ℝ) * ((b - s) / hMark N) ≤ max 1 (K : ℝ) * (sch1 N / hMark N) := by
    calc (K : ℝ) * ((b - s) / hMark N) ≤ (K : ℝ) * (sch1 N / hMark N) :=
          mul_le_mul_of_nonneg_left h3 hK0
      _ ≤ max 1 (K : ℝ) * (sch1 N / hMark N) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hs1.le hM.le)
  linarith

theorem mkr_case_facts {P : Prof} {N : ℕ} {a₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ}
    (K : NNReal) (hK : LipschitzWith K P.φm) (hφ : ∀ r, 0 ≤ P.φm r ∧ P.φm r ≤ 1) (hN : 0 < N)
    (hcase : MarkCase P N a₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    0 ≤ α ∧ (∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1) ∧ (∀ t, 0 ≤ E₂ t ∧ E₂ t ≤ 1) ∧
      ∀ t, |E₁ t - E₂ t| ≤ max 1 (K : ℝ) * α := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hs1 : 0 < sch1 N := Real.rpow_pos_of_pos hn _
  have hM : 0 < hMark N := mul_pos (Real.rpow_pos_of_pos hn _) hs1
  have hin (a b t : ℝ) : 0 ≤ inMark a b t ∧ inMark a b t ≤ 1 := by
    unfold inMark
    split_ifs <;> norm_num
  have hz (t : ℝ) : 0 ≤ (fun _ : ℝ => (0:ℝ)) t ∧ (fun _ : ℝ => (0:ℝ)) t ≤ 1 := by norm_num
  have hK0 : (0:ℝ) ≤ K := NNReal.coe_nonneg K
  have hmax : (1:ℝ) ≤ max 1 (K : ℝ) := le_max_left _ _
  cases hcase with
  | outerSuffix _ hsb _ hd =>
    refine ⟨div_nonneg hs1.le hM.le, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simp only [outMark]
      exact hφ _
    · simp only [outMark]
      exact hφ _
    · exact mkr_outMark_diff K hK hsb hd hs1 hM t
  | outerStep b hsb hbθ hd =>
    refine ⟨zero_le_one, fun t => ?_, fun t => by norm_num, fun t => ?_⟩
    · simp only [outMark]
      exact hφ _
    · simp only [outMark, sub_zero, mul_one]
      rw [abs_of_nonneg (hφ _).1]
      linarith [(hφ ((t - s) / hMark N)).2]
  | outerStart =>
    refine ⟨zero_le_one, fun t => ?_, fun t => by norm_num, fun t => ?_⟩
    · simp only [outMark]
      exact hφ _
    · simp only [outMark, sub_zero, mul_one]
      rw [abs_of_nonneg (hφ _).1]
      linarith [(hφ ((t - s) / hMark N)).2]
  | innerSuffix _ _ _ _ _ _ _ _ _ _ _ hEa =>
    have hEb : ∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1 := by
      intro t
      rcases hEa with h | h
      · rw [h]; exact hin _ _ _
      · rw [h]; norm_num
    refine ⟨zero_le_one, fun t => hEb t, fun t => hin _ _ t, fun t => ?_⟩
    rw [mul_one]
    exact (mkr_unit_diff (hEb t) (hin _ _ t)).trans hmax
  | innerStep _ _ _ _ _ _ _ _ hEa =>
    have hEb : ∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1 := by
      intro t
      rcases hEa with h | h
      · rw [h]; exact hin _ _ _
      · rw [h]; norm_num
    refine ⟨zero_le_one, fun t => hEb t, fun t => by norm_num, fun t => ?_⟩
    rw [mul_one]
    exact (mkr_unit_diff (hEb t) (hz t)).trans hmax

end ChaosF.S7
