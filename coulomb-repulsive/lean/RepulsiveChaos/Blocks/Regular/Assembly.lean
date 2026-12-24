module
public import RepulsiveChaos.Blocks.Regular.Occupation
public import RepulsiveChaos.Blocks.Regular.Scale

/-! Assembly helpers for `regular_block_geometry` (RG5). Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

lemma charge_eq_spacing_cube {N : ℕ} (hN : 0 < (N:ℝ)) : charge N = spacingD N ^ 3 := by
  show (N:ℝ)⁻¹ = spacingD N ^ 3
  unfold spacingD
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  norm_num [Real.rpow_neg_one]

/-- Omitted labels are initially exceptional, hence active at every time. -/
lemma omitted_subset_active {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) :
    ∀ i ∈ b.omitted, i ∈ blockActive b es u := by
  intro i hi
  have hI : i ∈ initialBlockSet b := by
    unfold initialBlockSet initialExceptional
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inr ⟨i, ?_⟩⟩
    rw [Finset.mem_inter]
    refine ⟨?_, hi⟩
    unfold launchGroup
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  unfold blockActive activePrefix
  rw [mem_foldl_union_iff]
  exact Or.inl hI

/-- The step side dominates the core radius for large `N`. -/
lemma core_le_step_eventually (δ c₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hc₀ : 0 < c₀) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → coreRadius δ N ≤ c₀ * spacingD N := by
  obtain ⟨N₁, hN₁⟩ := eventually_rpow_small hc₀
  refine ⟨N₁ + 2, fun N hN => ?_⟩
  have hN1' : N₁ ≤ N := by omega
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hA : coreRadius δ N = spacingD N * (N:ℝ)^(-1/3 + δ) := by
    show (N:ℝ)^(-2/3+δ) = (N:ℝ)^(-1/3:ℝ) * (N:ℝ)^(-1/3+δ)
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hB : (N:ℝ)^(-1/3 + δ) ≤ c₀ := by
    calc (N:ℝ)^(-1/3 + δ) ≤ (N:ℝ)^(-(1/4):ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ c₀ := le_of_lt (hN₁ N hN1')
  have hs_pos : 0 < spacingD N := Real.rpow_pos_of_pos hN0 _
  calc coreRadius δ N = spacingD N * (N:ℝ)^(-1/3 + δ) := hA
    _ ≤ spacingD N * c₀ := mul_le_mul_of_nonneg_left hB hs_pos.le
    _ = c₀ * spacingD N := mul_comm _ _

/-- The charge times `(c₀ s)⁻²` is at most one for large `N`. -/
lemma charge_small_eventually (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → charge N * ((c₀ * spacingD N)^2)⁻¹ ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c₀^2)))
  refine ⟨N₁ + 2, fun N hN => ?_⟩
  have hN1' : N₁ ≤ N := by omega
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN0 : (0:ℝ) < N := by linarith
  have hs_pos : 0 < spacingD N := Real.rpow_pos_of_pos hN0 _
  have hs_lt : spacingD N < c₀^2 := by
    have h := hN₁ N hN1'
    rw [show (-(1/3):ℝ) = -1/3 by norm_num] at h
    exact h
  have key : charge N * ((c₀ * spacingD N)^2)⁻¹ = spacingD N / c₀^2 := by
    rw [charge_eq_spacing_cube hN0]
    have hc0ne : c₀ ≠ 0 := hc₀.ne'
    have hsne : spacingD N ≠ 0 := hs_pos.ne'
    field_simp
  rw [key, div_le_one (by positivity)]
  exact hs_lt.le

/-- Far row of a regular block: the inactive labels are bounded by the far-row estimate, the
at most `k` active labels contribute at most `2` (since `k` times the charge over `(c₀ s)²` is
at most `2`). -/
lemma far_row_block_bound {N : ℕ} (δ σ c₀ C_far : ℝ) (hc₀ : 0 < c₀) (hN : 0 < (N:ℝ))
    (hεpos : 0 < coreRadius δ N) (hε : coreRadius δ N ≤ c₀ * spacingD N)
    (Z : Config N) (A : Finset (Fin N)) (i : Fin N)
    (hfar : ∀ x : Pos, (∑ j ∈ (Finset.univ.filter (fun j => j ∉ A)).filter
        (fun j => c₀*spacingD N ≤ ‖x-(Z j).1‖),
        charge N*‖coreForce (coreRadius δ N) σ (x-(Z j).1)‖) ≤ C_far)
    (hact : (A.card:ℝ) * (charge N * ((c₀*spacingD N)^2)⁻¹) ≤ 2) :
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ pairDist Z i j),
      physicalPairForce δ σ Z i j ≤ C_far + 2 := by
  have hs : 0 < spacingD N := Real.rpow_pos_of_pos hN _
  have hd : 0 < c₀ * spacingD N := mul_pos hc₀ hs
  have hch : 0 ≤ charge N := by unfold charge; positivity
  have hq0 : 0 ≤ charge N * ((c₀*spacingD N)^2)⁻¹ :=
    mul_nonneg hch (inv_nonneg.2 (sq_nonneg _))
  unfold physicalPairForce
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin N),
      D = Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ pairDist Z i j) := ⟨_, rfl⟩
  rw [← hD]
  have hsplit : ∑ j ∈ D, charge N * ‖coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖ =
      ∑ j ∈ D.filter (fun j => j ∈ A), charge N * ‖coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖ +
      ∑ j ∈ D.filter (fun j => j ∉ A), charge N * ‖coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖ :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hact_bd : ∑ j ∈ D.filter (fun j => j ∈ A),
      charge N * ‖coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖ ≤
      (A.card:ℝ) * (charge N * ((c₀*spacingD N)^2)⁻¹) := by
    calc ∑ j ∈ D.filter (fun j => j ∈ A),
          charge N * ‖coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖
        ≤ ∑ j ∈ D.filter (fun j => j ∈ A), charge N * ((c₀*spacingD N)^2)⁻¹ := by
          apply Finset.sum_le_sum
          intro j hj
          have hjD := (Finset.mem_filter.1 hj).1
          rw [hD, Finset.mem_filter] at hjD
          have hr : c₀*spacingD N ≤ ‖(Z i).1 - (Z j).1‖ := hjD.2.2
          have hle : coreRadius δ N ≤ ‖(Z i).1 - (Z j).1‖ := le_trans hε hr
          rw [coreForce_norm_far hεpos hle]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (pow_pos hd 2) (pow_le_pow_left₀ hd.le hr 2)) hch
      _ = ((D.filter (fun j => j ∈ A)).card : ℝ) * (charge N * ((c₀*spacingD N)^2)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card:ℝ) * (charge N * ((c₀*spacingD N)^2)⁻¹) :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.2 (Finset.card_le_card (fun j hj => (Finset.mem_filter.1 hj).2))) hq0
  have hEsub : D.filter (fun j => j ∉ A) ⊆
      (Finset.univ.filter (fun j => j ∉ A)).filter
        (fun j => c₀*spacingD N ≤ ‖(Z i).1 - (Z j).1‖) := by
    intro j hj
    have hj' := Finset.mem_filter.1 hj
    have hjD := hj'.1
    rw [hD, Finset.mem_filter] at hjD
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'.2⟩, hjD.2.2⟩
  have hinact : ∑ j ∈ D.filter (fun j => j ∉ A),
      charge N * ‖coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖ ≤ C_far :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hEsub
      (fun j _ _ => mul_nonneg hch (norm_nonneg _))) (hfar ((Z i).1))
  linarith [hsplit, hact_bd, hinact, hact]

end RepulsiveChaos
