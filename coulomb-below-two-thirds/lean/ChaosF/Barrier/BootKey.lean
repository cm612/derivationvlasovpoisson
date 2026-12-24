module

public import ChaosF.Barrier.BootCalc
public import ChaosF.Barrier.ForceBounds

/-! # Section 13, B2(c): the displacement bootstrap, one step

If on `[0,u₀]` every designated label stays within `δℓ` of its launch and every exterior label within `R` (so the static
estimates hold there), then on `[0,u₀]` the displacements are at most `δℓ/2` and `R/2`.
-/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Classical
open scoped ENNReal Topology

/-- Designated labels: the force splits into the internal and the exterior sums. -/
theorem bd_des_split {N : ℕ} (K : Pos → Pos) (P M : Finset (Fin N)) (Y : Config N) {i : Fin N} (hi : i ∈ P ∪ M) :
    CoulombCutoff.particleForce K Y i =
      (N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M).erase i, K ((Y i).1 - (Y j).1) +
        (N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1) := by
  unfold CoulombCutoff.particleForce
  rw [← smul_add, ← Finset.sum_union]
  · congr 2
    ext j
    by_cases hjU : j ∈ P ∪ M
    · rw [Finset.mem_union, Finset.mem_erase, Finset.mem_compl]
      simp [hjU]
    · have hne : j ≠ i := fun h => hjU (h ▸ hi)
      have hjP : j ∉ P ∧ j ∉ M := by
        constructor
        · exact fun h => hjU (Finset.mem_union_left _ h)
        · exact fun h => hjU (Finset.mem_union_right _ h)
      simp [hjU, hne, hjP]
  · exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) disjoint_compl_right

/-- Positional hypotheses at a time, from the displacement bounds. -/
theorem bd_clusterPos_at {N : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh w C₁ : ℝ} {Z Y : Config N}
    (cs : ClusterStart P M x₀ e ℓ δ Z) (es : ExteriorStart ((P ∪ M)ᶜ) (N : ℝ) x₀ R Rh w C₁ Z)
    (hRRh : R ≤ Rh) (hdes : ∀ i ∈ P ∪ M, ‖(Y i).1 - (Z i).1‖ ≤ δ * ℓ)
    (hext : ∀ i ∈ (P ∪ M)ᶜ, ‖(Y i).1 - (Z i).1‖ ≤ R) : ClusterPos P M x₀ e ℓ δ R Rh Y where
  des_plus := fun i hi => by
    have h1 := cs.plus i hi
    have h2 := hdes i (Finset.mem_union_left _ hi)
    have h3 : (Y i).1 - (x₀ + (3 * ℓ / 2) • e) = ((Y i).1 - (Z i).1) + ((Z i).1 - (x₀ + (3 * ℓ / 2) • e)) := by abel
    rw [h3]
    linarith [norm_add_le ((Y i).1 - (Z i).1) ((Z i).1 - (x₀ + (3 * ℓ / 2) • e)), h1.1]
  des_minus := fun i hi => by
    have h1 := cs.minus i hi
    have h2 := hdes i (Finset.mem_union_right _ hi)
    have h3 : (Y i).1 - (x₀ - (3 * ℓ / 2) • e) = ((Y i).1 - (Z i).1) + ((Z i).1 - (x₀ - (3 * ℓ / 2) • e)) := by abel
    rw [h3]
    linarith [norm_add_le ((Y i).1 - (Z i).1) ((Z i).1 - (x₀ - (3 * ℓ / 2) • e)), h1.1]
  ext_sep := fun i hi j hj hij => by
    have hz := es.spacing i hi j hj hij
    have hi1 := hext i hi
    have hj1 := hext j hj
    have h : (Z i).1 - (Z j).1 = ((Y i).1 - (Y j).1) + (((Z i).1 - (Y i).1) - ((Z j).1 - (Y j).1)) := by abel
    have h3 := norm_sub_le ((Z i).1 - (Y i).1) ((Z j).1 - (Y j).1)
    rw [norm_sub_rev (Z i).1 (Y i).1, norm_sub_rev (Z j).1 (Y j).1] at h3
    have h4 := norm_add_le ((Y i).1 - (Y j).1) (((Z i).1 - (Y i).1) - ((Z j).1 - (Y j).1))
    rw [← h] at h4
    linarith
  ext_hole := fun i hi => by
    have hz := es.hole i hi
    have hi1 := hext i hi
    have h : (Z i).1 - x₀ = ((Y i).1 - x₀) + ((Z i).1 - (Y i).1) := by abel
    have h4 := norm_add_le ((Y i).1 - x₀) ((Z i).1 - (Y i).1)
    rw [← h] at h4
    rw [norm_sub_rev (Y i).1 (Z i).1] at hi1
    linarith

/-- Velocity and displacement of one label from the acceleration bound on `[0,t)`. -/
theorem bd_vel_disp {N : ℕ} {K : Pos → Pos} {γ : ℝ → Config N}
    (hγ : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t) (i : Fin N) {M0 Ma t : ℝ}
    (ht : 0 ≤ t) (hv0 : ‖(γ 0 i).2‖ ≤ M0) (hMa : 0 ≤ Ma)
    (hacc : ∀ s ∈ Ico 0 t, ‖CoulombCutoff.particleForce K (γ s) i‖ ≤ Ma) :
    ‖(γ t i).2‖ ≤ M0 + Ma * t ∧ ‖(γ t i).1 - (γ 0 i).1‖ ≤ (M0 + Ma * t) * t := by
  have hV : ∀ s, 0 ≤ s → s ≤ t → ‖(γ s i).2 - (γ 0 i).2‖ ≤ Ma * s := by
    intro s hs hst
    apply bd_mv (fun r => (γ r i).2) (fun r => CoulombCutoff.particleForce K (γ r) i) hs
      (fun r => (bd_label_deriv hγ i r).2)
    intro r hr
    exact hacc r ⟨hr.1, lt_of_lt_of_le hr.2 hst⟩
  have hnorm : ∀ s, ‖(γ s i).2‖ ≤ ‖(γ s i).2 - (γ 0 i).2‖ + ‖(γ 0 i).2‖ := by
    intro s
    have h := norm_add_le ((γ s i).2 - (γ 0 i).2) ((γ 0 i).2)
    rw [sub_add_cancel] at h
    exact h
  have hMt : ∀ s, 0 ≤ s → s ≤ t → Ma * s ≤ Ma * t := fun s _ hst => mul_le_mul_of_nonneg_left hst hMa
  have hv_s : ∀ s, 0 ≤ s → s ≤ t → ‖(γ s i).2‖ ≤ M0 + Ma * t := by
    intro s hs hst
    have h1 := hV s hs hst
    have h2 := hnorm s
    have h3 := hMt s hs hst
    linarith
  refine ⟨hv_s t ht le_rfl, ?_⟩
  apply bd_mv (fun r => (γ r i).1) (fun r => (γ r i).2) ht (fun r => (bd_label_deriv hγ i r).1)
  intro s hs
  exact hv_s s hs.1 (le_of_lt hs.2)


/-- The designated displacement bound `(1 + Bt) t ≤ δℓ/2` for `t ≤ τ`. -/
theorem bd_des_small {k N : ℕ} {ℓ δ κ c₀ C₁ τ t : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hδ : 0 < δ)
    (hC₁ : 0 ≤ C₁) (ht : 0 ≤ t) (htτ : t ≤ τ) (hτκ : τ ≤ κ * ℓ) (hκδ : κ ≤ δ / 8) (hκ2 : 32 * C₁ * κ ^ 2 ≤ δ / 8)
    (hc0 : c₀ ^ 2 ≤ δ / 8) (hτc : τ ^ 2 * (2 * (k : ℝ) / N) ≤ c₀ ^ 2 * ℓ ^ 3) (hX : 0 ≤ 2 * (k : ℝ) / N) :
    (1 + (32 * C₁ + 2 * (k : ℝ) / N / ℓ ^ 2) * t) * t ≤ δ * ℓ / 2 := by
  have h1 : t ≤ δ * ℓ / 8 := by nlinarith
  have hl2 : ℓ ^ 2 ≤ ℓ := by nlinarith
  have h2 : 32 * C₁ * t ^ 2 ≤ δ * ℓ / 8 := by
    have ht2 : t ^ 2 ≤ κ ^ 2 * ℓ ^ 2 := by
      have : t ≤ κ * ℓ := le_trans htτ hτκ
      nlinarith
    have hC : 0 ≤ 32 * C₁ := by linarith
    calc 32 * C₁ * t ^ 2 ≤ 32 * C₁ * (κ ^ 2 * ℓ ^ 2) := mul_le_mul_of_nonneg_left ht2 hC
      _ = (32 * C₁ * κ ^ 2) * ℓ ^ 2 := by ring
      _ ≤ (δ / 8) * ℓ := by
          apply mul_le_mul hκ2 hl2 (by positivity) (by positivity)
      _ = δ * ℓ / 8 := by ring
  have h3 : (2 * (k : ℝ) / N / ℓ ^ 2) * t ^ 2 ≤ c₀ ^ 2 * ℓ := by
    rw [show (2 * (k : ℝ) / N / ℓ ^ 2) * t ^ 2 = (2 * (k : ℝ) / N * t ^ 2) / ℓ ^ 2 by ring]
    rw [div_le_iff₀ (by positivity)]
    have hA : 2 * (k : ℝ) / N * t ^ 2 ≤ 2 * (k : ℝ) / N * τ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htτ 2) hX
    have hB : 2 * (k : ℝ) / N * τ ^ 2 ≤ c₀ ^ 2 * ℓ ^ 3 := by linarith [hτc, mul_comm (τ ^ 2) (2 * (k : ℝ) / N)]
    calc 2 * (k : ℝ) / N * t ^ 2 ≤ c₀ ^ 2 * ℓ ^ 3 := le_trans hA hB
      _ = c₀ ^ 2 * ℓ * ℓ ^ 2 := by ring
  have h4 : c₀ ^ 2 * ℓ ≤ δ * ℓ / 8 := by nlinarith
  have hexp : (1 + (32 * C₁ + 2 * (k : ℝ) / N / ℓ ^ 2) * t) * t =
      t + 32 * C₁ * t ^ 2 + (2 * (k : ℝ) / N / ℓ ^ 2) * t ^ 2 := by ring
  rw [hexp]
  linarith


/-- One step of the bootstrap: if the displacements stay within the full bounds on `[0,u₀]`, they stay within the half bounds. -/
theorem bd_key {N k : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh w C₁ κ c₀ τ u0 : ℝ}
    {K : Pos → Pos} {Z : Config N} {γ : ℝ → Config N}
    (hK : ∀ x : Pos, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹)
    (hKc : 1 < k → ∀ x : Pos, ‖x‖ ≤ 3 / 4 * ℓ → ‖K x‖ ≤ (ℓ ^ 2)⁻¹)
    (hγ : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t) (hγ0 : γ 0 = Z)
    (hN1 : 1 ≤ N) (hP : P.card = k) (hM : M.card = k) (hdisj : Disjoint P M)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓRh : ℓ ≤ Rh) (hR : 0 < R) (hRRh : R ≤ Rh) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    (he : ‖e‖ = 1) (hC₁ : 0 ≤ C₁)
    (cs : ClusterStart P M x₀ e ℓ δ Z) (es : ExteriorStart ((P ∪ M)ᶜ) (N : ℝ) x₀ R Rh w C₁ Z)
    (hw : 0 ≤ w) (hκ : 0 < κ) (hκδ : κ ≤ δ / 8) (hκ2 : 32 * C₁ * κ ^ 2 ≤ δ / 8) (hc0 : c₀ ^ 2 ≤ δ / 8)
    (hκA : κ * (1 + 1027) ≤ 1 / 2)
    (hτ : 0 ≤ τ) (hu0 : 0 ≤ u0) (hu0τ : u0 ≤ τ) (hτκ : τ ≤ κ * ℓ) (hτw : τ * w ≤ κ * R)
    (hτc : τ ^ 2 * (2 * (k : ℝ) / N) ≤ c₀ ^ 2 * ℓ ^ 3)
    (hτA : τ ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2) ≤ κ * R)
    (H : ∀ r ∈ Icc 0 u0, (∀ i ∈ P ∪ M, ‖(γ r i).1 - (Z i).1‖ ≤ δ * ℓ) ∧ (∀ i ∈ (P ∪ M)ᶜ, ‖(γ r i).1 - (Z i).1‖ ≤ R)) :
    ∀ r ∈ Icc 0 u0, (∀ i ∈ P ∪ M, ‖(γ r i).1 - (Z i).1‖ ≤ δ * ℓ / 2) ∧
      (∀ i ∈ (P ∪ M)ᶜ, ‖(γ r i).1 - (Z i).1‖ ≤ R / 2) := by
  have hX : (0 : ℝ) ≤ 2 * (k : ℝ) / N := by positivity
  have hAex0 : (0 : ℝ) ≤ 1027 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2) := by
    have : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h2 : (0 : ℝ) ≤ 2 * (k : ℝ) / N / Rh ^ 2 := by positivity
    have h3 : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 := by positivity
    linarith
  have hBd0 : (0 : ℝ) ≤ 32 * C₁ + 2 * (k : ℝ) / N / ℓ ^ 2 := by positivity
  have hAcc : ∀ s ∈ Icc 0 u0,
      (∀ i ∈ (P ∪ M)ᶜ, ‖CoulombCutoff.particleForce K (γ s) i‖ ≤
        1027 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2)) ∧
      (∀ i ∈ P ∪ M, ‖CoulombCutoff.particleForce K (γ s) i‖ ≤ 32 * C₁ + 2 * (k : ℝ) / N / ℓ ^ 2) := by
    intro s hs
    obtain ⟨hd, hx⟩ := H s hs
    have hCP := bd_clusterPos_at cs es hRRh hd hx
    refine ⟨fun i hi => bd_ext_acc N k P M x₀ e ℓ δ R Rh K (γ s) hN1 hK hCP hP hM hdisj hℓ hℓRh hR hRRh hδ he i hi, ?_⟩
    intro i hi
    rw [bd_des_split K P M (γ s) hi]
    have h1 := bd_des_internal K hK hKc hCP hP hM hdisj hN1 hℓ hδ he hi
    have h2 := bd_des_ext N k P M x₀ e ℓ δ R Rh w C₁ K (γ s) Z hN1 hK hCP hℓ hℓRh hR hRRh hδ he hC₁ es hx i hi
    have h3 := norm_add_le ((N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M).erase i, K ((γ s i).1 - (γ s j).1))
      ((N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M)ᶜ, K ((γ s i).1 - (γ s j).1))
    linarith
  have hv0 : ∀ i ∈ P ∪ M, ‖(γ 0 i).2‖ ≤ 1 := by
    intro i hi
    rw [hγ0]
    rcases Finset.mem_union.mp hi with hP' | hM'
    · exact (cs.plus i hP').2
    · exact (cs.minus i hM').2
  have hvw : ∀ i ∈ (P ∪ M)ᶜ, ‖(γ 0 i).2‖ ≤ w := by
    intro i hi
    rw [hγ0]
    exact es.speed i hi
  intro r hr
  have hr' : r ≤ τ := le_trans hr.2 hu0τ
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨_, hd1⟩ := bd_vel_disp hγ i (M0 := 1) (Ma := 32 * C₁ + 2 * (k : ℝ) / N / ℓ ^ 2) hr.1 (hv0 i hi) hBd0
      (fun s hs => (hAcc s ⟨hs.1, le_trans (le_of_lt hs.2) hr.2⟩).2 i hi)
    rw [hγ0] at hd1
    have hsm := bd_des_small (k := k) (N := N) hℓ hℓ1 hδ0 hC₁ hr.1 hr' hτκ hκδ hκ2 hc0 hτc hX
    linarith
  · obtain ⟨_, hd1⟩ := bd_vel_disp hγ i (M0 := w) (Ma := 1027 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2))
      hr.1 (hvw i hi) hAex0 (fun s hs => (hAcc s ⟨hs.1, le_trans (le_of_lt hs.2) hr.2⟩).1 i hi)
    rw [hγ0] at hd1
    have hw1 : w * r ≤ τ * w := by nlinarith
    have hAsq : 1027 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2) * r ^ 2 ≤
        1027 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2) * τ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr' 2) hAex0
    have hAtau : 1027 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2) * τ ^ 2 ≤ 1027 * (κ * R) := by
      have := hτA
      nlinarith
    have hexp : (w + 1027 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2) * r) * r =
        w * r + 1027 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2) * r ^ 2 := by ring
    have hfinal : κ * R * (1 + 1027) ≤ R / 2 := by
      have := mul_le_mul_of_nonneg_right hκA hR.le
      linarith
    rw [hexp] at hd1
    nlinarith

end ChaosF.BarrierProofs
