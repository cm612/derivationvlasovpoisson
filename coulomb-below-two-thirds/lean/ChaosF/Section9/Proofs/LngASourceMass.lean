module

public import ChaosF.Section9.Proofs.LngATwoMass

/-! # Part F, Section 9: two-visit mass for a prescribed source reference -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set MeasureTheory
open scoped ENNReal

private lemma lngA_source_mono {N m m' : ℕ} (hN : 1 ≤ (N : ℝ)) (hm : m ≤ m')
    {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ} {τ : VisitTest} (hτ : lngA_GridOk φ t₀ H N m τ) :
    lngA_GridOk φ t₀ H N m' τ := by
  have hm' : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have hlo := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hm')
  have hhi : (N : ℝ) ^ m ≤ (N : ℝ) ^ m' := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN hm'
  obtain ⟨z, hz, hpath⟩ := hτ.path
  exact ⟨⟨z, hz.trans hhi, hpath⟩, hτ.slab, hτ.mesh, fun x hx =>
    ⟨hlo.trans (hτ.poly x hx).1, (hτ.poly x hx).2.trans hhi⟩⟩

theorem lngA_source_mass (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ K : ℝ, 1 ≤ K → ∀ m : ℕ,
      ∀ τ : VisitTest, lngA_GridOk φ t₀ (sc xT N) N m τ → ∀ y D' : ℝ,
      0 < y → 0 < D' → K * y ≤ D' / 4 → τ.B / τ.U ≤ D' → ∀ w : Phase,
        RepulsiveChaos.markLaw f t₀ {z | ∃ u' u, D' ≤ |u - u'| ∧ τ.Hit φ t₀ K u' z ∧
          u ∈ Icc 0 (2 * sc xT N) ∧ ‖(ref φ t₀ u z).1 - (ref φ t₀ u w).1‖ ≤ K * y ∧
            ‖(ref φ t₀ u z).2 - (ref φ t₀ u w).2‖ ≤ K} ≤
          ENNReal.ofReal (C * K ^ 4 * (sc xT N * y ^ 2 * S9.cost τ / D' ^ 3)) := by
  obtain ⟨C₂, hC₂, N₀, hbound⟩ := lngA_two_mass T pad Cf cf
  refine ⟨2 * C₂, mul_pos (by norm_num) hC₂, N₀, ?_⟩
  intro f hf φ hφ N hN₀ hN t₀ ht K hK m τ hτ y D' hy hD hyD hstep w
  let H := sc xT N
  have hbase : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hH : 0 < H := Real.rpow_pos_of_pos (zero_lt_one.trans hbase) _
  obtain ⟨hstart, hend⟩ := hτ.slab
  by_cases hDmax : D' ≤ 3 * H
  swap
  · have hempty : {z | ∃ u' u, D' ≤ |u - u'| ∧ τ.Hit φ t₀ K u' z ∧
        u ∈ Icc 0 (2 * H) ∧ ‖(ref φ t₀ u z).1 - (ref φ t₀ u w).1‖ ≤ K * y ∧
          ‖(ref φ t₀ u z).2 - (ref φ t₀ u w).2‖ ≤ K} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨u', u, hsep, hhit, hu, _, _⟩
      have hu' := hhit.1
      exact hDmax (hsep.trans (abs_le.mpr ⟨by linarith [hu.1, hu'.2], by linarith [hu.2, hu'.1]⟩))
    rw [hempty, measure_empty]
    exact zero_le
  let Y := K * y
  have hY : 0 < Y := mul_pos (zero_lt_one.trans_le hK) hy
  let Q := max 1 (max ‖w‖ (max Y Y⁻¹))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt Q hbase
  let m' := max m n
  have hQ : Q ≤ (N : ℝ) ^ m' :=
    hn.le.trans (pow_le_pow_right₀ hbase.le (le_max_right _ _))
  have hτ' := lngA_source_mono hbase.le (le_max_left m n) hτ
  have hw : ‖w‖ ≤ (N : ℝ) ^ m' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hQ
  have hYhi : Y ≤ (N : ℝ) ^ m' :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
  have hYinv : Y⁻¹ ≤ (N : ℝ) ^ m' :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ
  have hYlo : (N : ℝ) ^ (-(m' : ℝ)) ≤ Y := by
    rw [vc_rpow_neg]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hY) hYinv
  have hOne : 1 ≤ (N : ℝ) ^ m' := (le_max_left _ _).trans hQ
  let ρ : VisitTest := ⟨fun u => ref φ t₀ u w, 0, 2 * H, Y, 1⟩
  have hρ : lngA_GridOk φ t₀ H N m' ρ := by
    refine ⟨⟨w, hw, Or.inl rfl⟩, ⟨le_rfl, ?_⟩, ?_, ?_⟩
    · show 0 + 2 * H ≤ 3 * H
      linarith
    · show Y / 1 ≤ 2 * H
      rw [div_one]
      linarith [show Y ≤ D' / 4 from hyD]
    · intro x hx
      change x ∈ ({Y, 1} : Set ℝ) at hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨hYlo, hYhi⟩
      · rw [vc_rpow_neg]
        exact ⟨inv_le_one_of_one_le₀ hOne, hOne⟩
  have hρstep : ρ.B / ρ.U ≤ D' := by
    change Y / 1 ≤ D'
    rw [div_one]
    linarith [show Y ≤ D' / 4 from hyD]
  have hsub : {z | ∃ u' u, D' ≤ |u - u'| ∧ τ.Hit φ t₀ K u' z ∧
        u ∈ Icc 0 (2 * H) ∧ ‖(ref φ t₀ u z).1 - (ref φ t₀ u w).1‖ ≤ K * y ∧
          ‖(ref φ t₀ u z).2 - (ref φ t₀ u w).2‖ ≤ K} ⊆
        {z | ρ.Hit₂ φ t₀ K D' τ z z} := by
    rintro z ⟨u', u, hsep, hhit, hu, hp, hv⟩
    refine ⟨u, u', hsep, ?_, hhit⟩
    change u ∈ Icc 0 (0 + 2 * H) ∧ ‖(ref φ t₀ u w).1 - (ref φ t₀ u z).1‖ ≤ Y ∧
      ‖(ref φ t₀ u w).2 - (ref φ t₀ u z).2‖ ≤ K * 1
    exact ⟨by simpa only [zero_add] using hu, by rwa [norm_sub_rev], by rwa [mul_one, norm_sub_rev]⟩
  refine (measure_mono hsub).trans ((hbound f hf φ hφ N hN₀ hN t₀ ht K hK m'
    ρ τ hρ hτ' D' hD hρstep hstep).trans_eq ?_)
  congr 1
  dsimp [VisitTest.mean₂, S9.cost, ρ, Y, H]
  ring

end ChaosF.Proofs
