module

public import ChaosF.Barrier.Packing

/-! # Section 13, B2(b): static estimates of the forces

For a configuration `Y` in which the designated labels `P ∪ M` are within `2δℓ` of the two ends
`x₀ ± (3ℓ/2)e`, and the exterior labels `(P∪M)ᶜ` are separated by `2R` and lie at distance `≥ 3Rh` from `x₀`:
the force of each exterior label, the exterior force sums, the exterior force on a designated label, and its
internal force.  Only the bound `|K(x)| ≤ 2|x|^{-2}` is used, except for the internal force, which uses the cut bound
at `|x| ≤ 3ℓ/4` (hypothesis `hKc`, supplied by `bd_cut_bound` when `ℓ = ε`).
-/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Classical
open scoped ENNReal Topology

/-- The positional hypotheses of the static estimates. -/
structure ClusterPos {N : ℕ} (P M : Finset (Fin N)) (x₀ e : Pos) (ℓ δ R Rh : ℝ) (Y : Config N) : Prop where
  des_plus : ∀ i ∈ P, ‖(Y i).1 - (x₀ + (3 * ℓ / 2) • e)‖ ≤ 2 * δ * ℓ
  des_minus : ∀ i ∈ M, ‖(Y i).1 - (x₀ - (3 * ℓ / 2) • e)‖ ≤ 2 * δ * ℓ
  ext_sep : ∀ i ∈ (P ∪ M)ᶜ, ∀ j ∈ (P ∪ M)ᶜ, i ≠ j → 2 * R ≤ ‖(Y i).1 - (Y j).1‖
  ext_hole : ∀ i ∈ (P ∪ M)ᶜ, 3 * Rh ≤ ‖(Y i).1 - x₀‖

/-- The force on `i ∈ (P∪M)ᶜ` splits into the exterior and the designated sums. -/
theorem bd_force_split {N : ℕ} (K : Pos → Pos) (hK : ∀ x, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹) (P M : Finset (Fin N))
    (Y : Config N) {i : Fin N} (hi : i ∈ (P ∪ M)ᶜ) :
    ‖CoulombCutoff.particleForce K Y i‖ ≤ (N : ℝ)⁻¹ *
      (2 * ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ +
        2 * ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) := by
  have hi' : i ∉ P ∪ M := Finset.mem_compl.mp hi
  unfold CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => j ∈ P ∪ M)]
  have e1 : (Finset.univ.erase i).filter (fun j => j ∈ P ∪ M) = P ∪ M := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.2, fun hj => ⟨fun h => hi' (h ▸ hj), hj⟩⟩
  have e2 : (Finset.univ.erase i).filter (fun j => ¬ j ∈ P ∪ M) = ((P ∪ M)ᶜ).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl]
  rw [e1, e2]
  have hA : ‖∑ j ∈ P ∪ M, K ((Y i).1 - (Y j).1)‖ ≤ 2 * ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hK _)
  have hB : ‖∑ j ∈ ((P ∪ M)ᶜ).erase i, K ((Y i).1 - (Y j).1)‖ ≤
      2 * ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hK _)
  have hC := norm_add_le (∑ j ∈ P ∪ M, K ((Y i).1 - (Y j).1))
    (∑ j ∈ ((P ∪ M)ᶜ).erase i, K ((Y i).1 - (Y j).1))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- Centres of the two clusters are at distance `3ℓ/2` from `x₀`. -/
theorem bd_center_norm {x₀ e : Pos} {ℓ : ℝ} (hℓ : 0 < ℓ) (he : ‖e‖ = 1) :
    ‖(x₀ + (3 * ℓ / 2) • e) - x₀‖ = 3 * ℓ / 2 ∧ ‖(x₀ - (3 * ℓ / 2) • e) - x₀‖ = 3 * ℓ / 2 := by
  constructor
  · rw [add_sub_cancel_left, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
  · rw [sub_sub_cancel_left, norm_neg, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]

theorem bd_near_norm {y c x₀ : Pos} {a b : ℝ} (hc : ‖c - x₀‖ = a) (hy : ‖y - c‖ ≤ b) :
    ‖y - x₀‖ ≤ a + b := by
  have h : y - x₀ = (y - c) + (c - x₀) := by abel
  rw [h, ← hc]
  linarith [norm_add_le (y - c) (c - x₀)]

/-- A designated label is at distance `≥ Rh` from an exterior label. -/
theorem bd_des_dist {N : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh : ℝ} {Y : Config N}
    (hC : ClusterPos P M x₀ e ℓ δ R Rh Y) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ Rh) (hδ : δ ≤ 1 / 16) (he : ‖e‖ = 1)
    {i j : Fin N} (hi : i ∈ (P ∪ M)ᶜ) (hj : j ∈ P ∪ M) : Rh ≤ ‖(Y i).1 - (Y j).1‖ := by
  obtain ⟨c1, c2⟩ := bd_center_norm hℓ he
  have hyj : ‖(Y j).1 - x₀‖ ≤ 3 * ℓ / 2 + 2 * δ * ℓ := by
    rcases Finset.mem_union.mp hj with hP | hM
    · exact bd_near_norm c1 (hC.des_plus j hP)
    · exact bd_near_norm c2 (hC.des_minus j hM)
  have hyi := hC.ext_hole i hi
  have htri : ‖(Y i).1 - x₀‖ - ‖(Y j).1 - x₀‖ ≤ ‖(Y i).1 - (Y j).1‖ := by
    have := norm_sub_norm_le ((Y i).1 - x₀) ((Y j).1 - x₀)
    rwa [sub_sub_sub_cancel_right] at this
  have hδℓ : δ * ℓ ≤ ℓ / 16 := by nlinarith
  linarith

/-- (b1) The force on an exterior label: `≤ C (N^{-2/3}/R² + (2k/N)/Rh²)`. -/
theorem bd_ext_acc : ∃ C : ℝ, 0 < C ∧ ∀ (N k : ℕ) (P M : Finset (Fin N)) (x₀ e : Pos) (ℓ δ R Rh : ℝ)
    (K : Pos → Pos) (Y : Config N),
    1 ≤ N → (∀ x, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹) → ClusterPos P M x₀ e ℓ δ R Rh Y →
    P.card = k → M.card = k → Disjoint P M → 0 < ℓ → ℓ ≤ Rh → 0 < R → R ≤ Rh → δ ≤ 1 / 16 → ‖e‖ = 1 →
    ∀ i ∈ (P ∪ M)ᶜ, ‖CoulombCutoff.particleForce K Y i‖ ≤
      C * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * k / N / Rh ^ 2) := by
  obtain ⟨Cp, hCp, hpk⟩ := packing_sum
  refine ⟨Cp + 2, by linarith, ?_⟩
  intro N k P M x₀ e ℓ δ R Rh K Y hN hK hC hPk hMk hdisj hℓ hℓR hR hRh hδ he i hi
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsplit := bd_force_split K hK P M Y hi
  -- exterior sum by packing
  have hsep : ∀ a ∈ (P ∪ M)ᶜ, ∀ b ∈ (P ∪ M)ᶜ, a ≠ b → 2 * R ≤ ‖(fun j : Fin N => (Y j).1) a - (fun j : Fin N => (Y j).1) b‖ :=
    fun a ha b hb hab => hC.ext_sep a ha b hb hab
  have hcardX : (((P ∪ M)ᶜ).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have hX := hpk (Fin N) ((P ∪ M)ᶜ) (fun j => (Y j).1) (2 * R) (by linarith) hsep i hi (N : ℝ) hN1 hcardX
  have hXe : ∑ j ∈ ((P ∪ M)ᶜ).erase i, ((‖(Y i).1 - (Y j).1‖) ^ 2)⁻¹ ≤ Cp * (N : ℝ) ^ (1 / 3 : ℝ) / (2 * R) ^ 2 := by
    convert hX using 2
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter]
    tauto
  -- designated sum
  have hcardU : (P ∪ M).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hPk, hMk]
    ring
  have hD : ∑ j ∈ P ∪ M, ((‖(Y i).1 - (Y j).1‖) ^ 2)⁻¹ ≤ 2 * k / Rh ^ 2 := by
    have h1 : ∀ j ∈ P ∪ M, ((‖(Y i).1 - (Y j).1‖) ^ 2)⁻¹ ≤ (Rh ^ 2)⁻¹ := by
      intro j hj
      have hd := bd_des_dist hC hℓ hℓR hδ he hi hj
      exact inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hd 2)
    calc ∑ j ∈ P ∪ M, ((‖(Y i).1 - (Y j).1‖) ^ 2)⁻¹ ≤ ∑ j ∈ P ∪ M, (Rh ^ 2)⁻¹ :=
          Finset.sum_le_sum h1
      _ = 2 * k / Rh ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardU]
          push_cast
          ring
  -- algebra
  have hid : (N : ℝ)⁻¹ * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [show -(2 / 3 : ℝ) = 1 / 3 - 1 by norm_num, Real.rpow_sub hN0, Real.rpow_one]
    ring
  have hpow : 0 ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hN0.le _
  have hBnn : 0 ≤ 2 * (k : ℝ) / N / Rh ^ 2 := by positivity
  have hAnn : 0 ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 := by positivity
  have hfin : (N : ℝ)⁻¹ * (2 * (Cp * (N : ℝ) ^ (1 / 3 : ℝ) / (2 * R) ^ 2) + 2 * (2 * k / Rh ^ 2)) =
      Cp / 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2) + 2 * (2 * k / N / Rh ^ 2) := by
    rw [← hid]
    field_simp
  have hfin2 : (N : ℝ)⁻¹ * (2 * ∑ j ∈ ((P ∪ M)ᶜ).erase i, ((‖(Y i).1 - (Y j).1‖) ^ 2)⁻¹ +
      2 * ∑ j ∈ P ∪ M, ((‖(Y i).1 - (Y j).1‖) ^ 2)⁻¹) ≤
      Cp / 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2) + 2 * (2 * k / N / Rh ^ 2) := by
    rw [← hfin]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hfinal : Cp / 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2) + 2 * (2 * k / N / Rh ^ 2) ≤
      (Cp + 2) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * k / N / Rh ^ 2) := by
    nlinarith
  linarith

/-- The designated labels are at distance `≤ 3ℓ/2 + 2δℓ` from `x₀`. -/
theorem bd_des_norm {N : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh : ℝ} {Y : Config N}
    (hC : ClusterPos P M x₀ e ℓ δ R Rh Y) (hℓ : 0 < ℓ) (he : ‖e‖ = 1) {j : Fin N} (hj : j ∈ P ∪ M) :
    ‖(Y j).1 - x₀‖ ≤ 3 * ℓ / 2 + 2 * δ * ℓ := by
  obtain ⟨c1, c2⟩ := bd_center_norm hℓ he
  rcases Finset.mem_union.mp hj with hP | hM
  · exact bd_near_norm c1 (hC.des_plus j hP)
  · exact bd_near_norm c2 (hC.des_minus j hM)

/-- Exterior labels move by at most `R`: their distance from `x₀` is comparable to the launch one. -/
theorem bd_ext_ref {N : ℕ} {x₀ : Pos} {R Rh : ℝ} {Y Z : Config N} {j : Fin N} (hR : R ≤ Rh)
    (hZ : 4 * Rh ≤ ‖(Z j).1 - x₀‖) (hd : ‖(Y j).1 - (Z j).1‖ ≤ R) :
    3 / 4 * ‖(Z j).1 - x₀‖ ≤ ‖(Y j).1 - x₀‖ := by
  have h : (Z j).1 - x₀ = ((Y j).1 - x₀) + ((Z j).1 - (Y j).1) := by abel
  have h2 : ‖(Z j).1 - x₀‖ ≤ ‖(Y j).1 - x₀‖ + R := by
    rw [h]
    have := norm_add_le ((Y j).1 - x₀) ((Z j).1 - (Y j).1)
    rw [norm_sub_rev (Z j).1 (Y j).1] at this
    linarith
  linarith

/-- Pairs of exterior labels: the current distance is at least half the launch distance. -/
theorem bd_pair_half {N : ℕ} {R : ℝ} {Y Z : Config N} {i j : Fin N} (hR : 0 < R)
    (hZ : 4 * R ≤ ‖(Z i).1 - (Z j).1‖) (hi : ‖(Y i).1 - (Z i).1‖ ≤ R) (hj : ‖(Y j).1 - (Z j).1‖ ≤ R) :
    (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ 4 * (‖(Z i).1 - (Z j).1‖ ^ 2)⁻¹ := by
  have h : (Z i).1 - (Z j).1 = ((Y i).1 - (Y j).1) + (((Z i).1 - (Y i).1) - ((Z j).1 - (Y j).1)) := by abel
  have h2 : ‖(Z i).1 - (Z j).1‖ ≤ ‖(Y i).1 - (Y j).1‖ + 2 * R := by
    rw [h]
    have := norm_add_le ((Y i).1 - (Y j).1) (((Z i).1 - (Y i).1) - ((Z j).1 - (Y j).1))
    have h3 := norm_sub_le ((Z i).1 - (Y i).1) ((Z j).1 - (Y j).1)
    rw [norm_sub_rev (Z i).1 (Y i).1] at h3
    rw [norm_sub_rev (Z j).1 (Y j).1] at h3
    linarith
  have hpos : 0 < ‖(Z i).1 - (Z j).1‖ := by linarith
  have hd : ‖(Z i).1 - (Z j).1‖ / 2 ≤ ‖(Y i).1 - (Y j).1‖ := by linarith
  calc (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ ((‖(Z i).1 - (Z j).1‖ / 2) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd 2)
    _ = 4 * (‖(Z i).1 - (Z j).1‖ ^ 2)⁻¹ := by
        field_simp
        ring

/-- (b2) The total exterior force is `≤ C C₁ (N + 2k)`. -/
theorem bd_ext_sum : ∃ C : ℝ, 0 < C ∧ ∀ (N k : ℕ) (P M : Finset (Fin N)) (x₀ e : Pos) (ℓ δ R Rh w C₁ : ℝ)
    (K : Pos → Pos) (Y Z : Config N),
    1 ≤ N → (∀ x, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹) → ClusterPos P M x₀ e ℓ δ R Rh Y →
    P.card = k → M.card = k → Disjoint P M → 0 < ℓ → ℓ ≤ Rh → 0 < R → R ≤ Rh → δ ≤ 1 / 16 → ‖e‖ = 1 → 0 ≤ C₁ →
    ExteriorStart ((P ∪ M)ᶜ) (N : ℝ) x₀ R Rh w C₁ Z →
    (∀ i ∈ (P ∪ M)ᶜ, ‖(Y i).1 - (Z i).1‖ ≤ R) →
    ∑ i ∈ (P ∪ M)ᶜ, ‖CoulombCutoff.particleForce K Y i‖ ≤ C * C₁ * (N + 2 * k) := by
  refine ⟨64, by norm_num, ?_⟩
  intro N k P M x₀ e ℓ δ R Rh w C₁ K Y Z hN hK hC hPk hMk hdisj hℓ hℓR hR hRh hδ he hC1 hZ hdisp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcardU : (P ∪ M).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hPk, hMk]
    ring
  -- per-term bounds
  have hA : ∀ i ∈ (P ∪ M)ᶜ, ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤
      4 * ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Z i).1 - (Z j).1‖ ^ 2)⁻¹ := by
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hji := Finset.mem_erase.mp hj
    have hjX := hji.2
    exact bd_pair_half hR (by
      have := hZ.spacing i hi j hjX (Ne.symm hji.1)
      linarith) (hdisp i hi) (hdisp j hjX)
  have hB : ∀ i ∈ (P ∪ M)ᶜ, ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤
      (2 * k : ℝ) * (16 * ((‖(Z i).1 - x₀‖ ^ 2)⁻¹)) := by
    intro i hi
    have hc : 0 < ‖(Z i).1 - x₀‖ := by have := hZ.hole i hi; linarith
    have h1 : ∀ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ 16 * ((‖(Z i).1 - x₀‖ ^ 2)⁻¹) := by
      intro j hj
      have hd := bd_des_dist hC hℓ hℓR hδ he hi hj
      have hyj := bd_des_norm hC hℓ he hj
      have hyi := hC.ext_hole i hi
      have hzi := hZ.hole i hi
      have hratio := bd_ext_ref hRh hzi (hdisp i hi)
      have hdd : ‖(Z i).1 - x₀‖ / 4 ≤ ‖(Y i).1 - (Y j).1‖ := by
        have hyjx : ‖(Y i).1 - x₀‖ - ‖(Y j).1 - x₀‖ ≤ ‖(Y i).1 - (Y j).1‖ := by
          have := norm_sub_norm_le ((Y i).1 - x₀) ((Y j).1 - x₀)
          rwa [sub_sub_sub_cancel_right] at this
        have hδℓ : δ * ℓ ≤ ℓ / 16 := by nlinarith
        linarith
      have hpos4 : 0 < ‖(Z i).1 - x₀‖ / 4 := by positivity
      calc (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ ((‖(Z i).1 - x₀‖ / 4) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos4.le hdd 2)
        _ = 16 * ((‖(Z i).1 - x₀‖ ^ 2)⁻¹) := by
            field_simp
            ring
    calc ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ ∑ j ∈ P ∪ M, 16 * ((‖(Z i).1 - x₀‖ ^ 2)⁻¹) :=
          Finset.sum_le_sum h1
      _ = (2 * k : ℝ) * (16 * ((‖(Z i).1 - x₀‖ ^ 2)⁻¹)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardU]
          push_cast
          ring
  have hsumA : ∑ i ∈ (P ∪ M)ᶜ, ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ 4 * (C₁ * (N : ℝ) ^ 2) := by
    calc _ ≤ ∑ i ∈ (P ∪ M)ᶜ, 4 * ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Z i).1 - (Z j).1‖ ^ 2)⁻¹ :=
          Finset.sum_le_sum hA
      _ = 4 * ∑ i ∈ (P ∪ M)ᶜ, ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Z i).1 - (Z j).1‖ ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 4 * (C₁ * (N : ℝ) ^ 2) := by
          have := hZ.sum_two
          linarith
  have hsumB : ∑ i ∈ (P ∪ M)ᶜ, ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ 32 * k * (C₁ * N) := by
    calc _ ≤ ∑ i ∈ (P ∪ M)ᶜ, (2 * k : ℝ) * (16 * ((‖(Z i).1 - x₀‖ ^ 2)⁻¹)) := Finset.sum_le_sum hB
      _ = 32 * k * ∑ i ∈ (P ∪ M)ᶜ, ((‖(Z i).1 - x₀‖ ^ 2)⁻¹) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros
          ring
      _ ≤ 32 * k * (C₁ * N) := by
          have := hZ.sum_one
          have hk : (0 : ℝ) ≤ 32 * k := by positivity
          nlinarith
  -- assemble
  have hstep : ∑ i ∈ (P ∪ M)ᶜ, ‖CoulombCutoff.particleForce K Y i‖ ≤
      ∑ i ∈ (P ∪ M)ᶜ, (N : ℝ)⁻¹ * (2 * ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ +
        2 * ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) :=
    Finset.sum_le_sum fun i hi => bd_force_split K hK P M Y hi
  rw [← Finset.mul_sum] at hstep
  have hsum2 : ∑ i ∈ (P ∪ M)ᶜ, (2 * ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ +
        2 * ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) =
      2 * ∑ i ∈ (P ∪ M)ᶜ, ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ +
        2 * ∑ i ∈ (P ∪ M)ᶜ, ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hsum2] at hstep
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hfin : (N : ℝ)⁻¹ * (2 * (4 * (C₁ * (N : ℝ) ^ 2)) + 2 * (32 * k * (C₁ * N))) ≤
      64 * C₁ * (N + 2 * k) := by
    have e : (N : ℝ)⁻¹ * (2 * (4 * (C₁ * (N : ℝ) ^ 2)) + 2 * (32 * k * (C₁ * N))) =
        8 * C₁ * N + 64 * k * C₁ := by
      field_simp
      ring
    rw [e]
    nlinarith
  have hmul : (N : ℝ)⁻¹ * (2 * ∑ i ∈ (P ∪ M)ᶜ, ∑ j ∈ ((P ∪ M)ᶜ).erase i, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ +
      2 * ∑ i ∈ (P ∪ M)ᶜ, ∑ j ∈ P ∪ M, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹) ≤
      (N : ℝ)⁻¹ * (2 * (4 * (C₁ * (N : ℝ) ^ 2)) + 2 * (32 * k * (C₁ * N))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  linarith

/-- (b3) The exterior part of the force on a designated label is `≤ 32 C₁`. -/
theorem bd_des_ext : ∃ C : ℝ, 0 < C ∧ ∀ (N k : ℕ) (P M : Finset (Fin N)) (x₀ e : Pos) (ℓ δ R Rh w C₁ : ℝ)
    (K : Pos → Pos) (Y Z : Config N),
    1 ≤ N → (∀ x, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹) → ClusterPos P M x₀ e ℓ δ R Rh Y →
    0 < ℓ → ℓ ≤ Rh → 0 < R → R ≤ Rh → δ ≤ 1 / 16 → ‖e‖ = 1 → 0 ≤ C₁ →
    ExteriorStart ((P ∪ M)ᶜ) (N : ℝ) x₀ R Rh w C₁ Z →
    (∀ j ∈ (P ∪ M)ᶜ, ‖(Y j).1 - (Z j).1‖ ≤ R) →
    ∀ i ∈ P ∪ M, ‖(N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1)‖ ≤ C * C₁ := by
  refine ⟨32, by norm_num, ?_⟩
  intro N k P M x₀ e ℓ δ R Rh w C₁ K Y Z hN hK hC hℓ hℓR hR hRh hδ he hC1 hZ hdisp i hi
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hyi := bd_des_norm hC hℓ he hi
  have hpair : ∀ j ∈ (P ∪ M)ᶜ, (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ 16 * ((‖(Z j).1 - x₀‖ ^ 2)⁻¹) := by
    intro j hj
    have hyj := hC.ext_hole j hj
    have hzj := hZ.hole j hj
    have hratio := bd_ext_ref hRh hzj (hdisp j hj)
    have hc : 0 < ‖(Z j).1 - x₀‖ := by linarith
    have hdd : ‖(Y j).1 - x₀‖ / 3 ≤ ‖(Y i).1 - (Y j).1‖ := by
      have htri : ‖(Y j).1 - x₀‖ - ‖(Y i).1 - x₀‖ ≤ ‖(Y j).1 - (Y i).1‖ := by
        have := norm_sub_norm_le ((Y j).1 - x₀) ((Y i).1 - x₀)
        rwa [sub_sub_sub_cancel_right] at this
      rw [norm_sub_rev (Y j).1 (Y i).1] at htri
      have hδℓ : δ * ℓ ≤ ℓ / 16 := by nlinarith
      linarith
    have hb : 0 < ‖(Y j).1 - x₀‖ / 3 := by linarith
    have hb2 : 3 / 4 * ‖(Z j).1 - x₀‖ ≤ ‖(Y j).1 - x₀‖ := hratio
    calc (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ ((‖(Y j).1 - x₀‖ / 3) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le hdd 2)
      _ = 9 * ((‖(Y j).1 - x₀‖) ^ 2)⁻¹ := by
          field_simp
          ring
      _ ≤ 9 * ((3 / 4 * ‖(Z j).1 - x₀‖) ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb2 2)
      _ = 16 * ((‖(Z j).1 - x₀‖ ^ 2)⁻¹) := by
          field_simp
          ring
  have hsum := hZ.sum_one
  have hS : ‖∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1)‖ ≤ 32 * (C₁ * N) := by
    calc ‖∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1)‖
        ≤ ∑ j ∈ (P ∪ M)ᶜ, ‖K ((Y i).1 - (Y j).1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ (P ∪ M)ᶜ, 2 * (16 * ((‖(Z j).1 - x₀‖ ^ 2)⁻¹)) := by
          apply Finset.sum_le_sum
          intro j hj
          have h1 := hK ((Y i).1 - (Y j).1)
          have h2 := hpair j hj
          linarith
      _ = 32 * ∑ j ∈ (P ∪ M)ᶜ, ((‖(Z j).1 - x₀‖ ^ 2)⁻¹) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros
          ring
      _ ≤ 32 * (C₁ * N) := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1)‖ ≤ (N : ℝ)⁻¹ * (32 * (C₁ * N)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 32 * C₁ := by
        field_simp

/-- Two designated labels of opposite clusters are at distance `≥ 3ℓ - 4δℓ`. -/
theorem bd_opp_dist {y₁ y₂ x₀ e : Pos} {ℓ δ : ℝ} (hℓ : 0 < ℓ) (he : ‖e‖ = 1)
    (h1 : ‖y₁ - (x₀ + (3 * ℓ / 2) • e)‖ ≤ 2 * δ * ℓ) (h2 : ‖y₂ - (x₀ - (3 * ℓ / 2) • e)‖ ≤ 2 * δ * ℓ) :
    3 * ℓ - 4 * δ * ℓ ≤ ‖y₁ - y₂‖ := by
  have hcpm : (x₀ + (3 * ℓ / 2) • e) - (x₀ - (3 * ℓ / 2) • e) = (3 * ℓ) • e := by
    module
  have hn : ‖(x₀ + (3 * ℓ / 2) • e) - (x₀ - (3 * ℓ / 2) • e)‖ = 3 * ℓ := by
    rw [hcpm, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
  have e1 : (x₀ + (3 * ℓ / 2) • e) - (x₀ - (3 * ℓ / 2) • e) =
      (y₁ - y₂) - ((y₁ - (x₀ + (3 * ℓ / 2) • e)) - (y₂ - (x₀ - (3 * ℓ / 2) • e))) := by abel
  have n1 := norm_sub_le (y₁ - y₂) ((y₁ - (x₀ + (3 * ℓ / 2) • e)) - (y₂ - (x₀ - (3 * ℓ / 2) • e)))
  have n2 := norm_sub_le (y₁ - (x₀ + (3 * ℓ / 2) • e)) (y₂ - (x₀ - (3 * ℓ / 2) • e))
  rw [← e1, hn] at n1
  linarith

/-- Two designated labels of the same cluster are at distance `≤ 4δℓ`. -/
theorem bd_same_dist {y₁ y₂ c : Pos} {ℓ δ : ℝ} (h1 : ‖y₁ - c‖ ≤ 2 * δ * ℓ) (h2 : ‖y₂ - c‖ ≤ 2 * δ * ℓ) :
    ‖y₁ - y₂‖ ≤ 4 * δ * ℓ := by
  have h : y₁ - y₂ = (y₁ - c) - (y₂ - c) := by abel
  rw [h]
  linarith [norm_sub_le (y₁ - c) (y₂ - c)]

/-- (b4) The internal force on a designated label: `≤ (2k/N)/ℓ²`. -/
theorem bd_des_internal {N k : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh : ℝ} {Y : Config N}
    (K : Pos → Pos) (hK : ∀ x, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹)
    (hKc : 1 < k → ∀ x : Pos, ‖x‖ ≤ 3 / 4 * ℓ → ‖K x‖ ≤ (ℓ ^ 2)⁻¹)
    (hC : ClusterPos P M x₀ e ℓ δ R Rh Y) (hPk : P.card = k) (hMk : M.card = k) (hdisj : Disjoint P M)
    (hN : 1 ≤ N) (hℓ : 0 < ℓ) (hδ : δ ≤ 1 / 16) (he : ‖e‖ = 1) {i : Fin N} (hi : i ∈ P ∪ M) :
    ‖(N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M).erase i, K ((Y i).1 - (Y j).1)‖ ≤ 2 * k / N / ℓ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hcardU : (P ∪ M).card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hPk, hMk]
    ring
  have hterm : ∀ j ∈ (P ∪ M).erase i, ‖K ((Y i).1 - (Y j).1)‖ ≤ (ℓ ^ 2)⁻¹ := by
    intro j hj
    obtain ⟨hne, hjU⟩ := Finset.mem_erase.mp hj
    have hne' : i ≠ j := Ne.symm hne
    have hℓ2 : 0 < ℓ ^ 2 := by positivity
    rcases Finset.mem_union.mp hi with hiP | hiM <;> rcases Finset.mem_union.mp hjU with hjP | hjM
    · have hk : 1 < k := by
        rw [← hPk]
        exact Finset.one_lt_card.mpr ⟨i, hiP, j, hjP, hne'⟩
      apply hKc hk
      have := bd_same_dist (hC.des_plus i hiP) (hC.des_plus j hjP)
      have hδℓ : 4 * δ * ℓ ≤ 3 / 4 * ℓ := by nlinarith
      linarith [norm_sub_le ((Y i).1) ((Y j).1)]
    · have hd := bd_opp_dist hℓ he (hC.des_plus i hiP) (hC.des_minus j hjM)
      have hδℓ : 4 * δ * ℓ ≤ ℓ := by nlinarith
      have hd2 : (2 * ℓ) ≤ ‖(Y i).1 - (Y j).1‖ := by linarith
      have h1 := hK ((Y i).1 - (Y j).1)
      have h2 : (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ ((2 * ℓ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd2 2)
      have h3 : ((2 * ℓ) ^ 2)⁻¹ * 2 ≤ (ℓ ^ 2)⁻¹ := by
        rw [show ((2 * ℓ) ^ 2)⁻¹ * 2 = (ℓ ^ 2)⁻¹ / 2 by field_simp]
        have : 0 ≤ (ℓ ^ 2)⁻¹ := by positivity
        linarith
      linarith
    · have hd := bd_opp_dist hℓ he (hC.des_plus j hjP) (hC.des_minus i hiM)
      have hδℓ : 4 * δ * ℓ ≤ ℓ := by nlinarith
      have hd2 : (2 * ℓ) ≤ ‖(Y i).1 - (Y j).1‖ := by
        rw [norm_sub_rev]
        linarith
      have h1 := hK ((Y i).1 - (Y j).1)
      have h2 : (‖(Y i).1 - (Y j).1‖ ^ 2)⁻¹ ≤ ((2 * ℓ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hd2 2)
      have h3 : ((2 * ℓ) ^ 2)⁻¹ * 2 ≤ (ℓ ^ 2)⁻¹ := by
        rw [show ((2 * ℓ) ^ 2)⁻¹ * 2 = (ℓ ^ 2)⁻¹ / 2 by field_simp]
        have : 0 ≤ (ℓ ^ 2)⁻¹ := by positivity
        linarith
      linarith
    · have hk : 1 < k := by
        rw [← hMk]
        exact Finset.one_lt_card.mpr ⟨i, hiM, j, hjM, hne'⟩
      apply hKc hk
      have := bd_same_dist (hC.des_minus i hiM) (hC.des_minus j hjM)
      have hδℓ : 4 * δ * ℓ ≤ 3 / 4 * ℓ := by nlinarith
      linarith [norm_sub_le ((Y i).1) ((Y j).1)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hS : ‖∑ j ∈ (P ∪ M).erase i, K ((Y i).1 - (Y j).1)‖ ≤ 2 * k * (ℓ ^ 2)⁻¹ := by
    calc ‖∑ j ∈ (P ∪ M).erase i, K ((Y i).1 - (Y j).1)‖
        ≤ ∑ j ∈ (P ∪ M).erase i, ‖K ((Y i).1 - (Y j).1)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ (P ∪ M).erase i, (ℓ ^ 2)⁻¹ := Finset.sum_le_sum hterm
      _ = ((P ∪ M).erase i).card * (ℓ ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * k : ℝ) * (ℓ ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_erase_le (s := P ∪ M) (a := i)
          rw [hcardU] at this
          exact_mod_cast this
      _ = 2 * k * (ℓ ^ 2)⁻¹ := rfl
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ (P ∪ M).erase i, K ((Y i).1 - (Y j).1)‖ ≤ (N : ℝ)⁻¹ * (2 * k * (ℓ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 * k / N / ℓ ^ 2 := by
        field_simp
