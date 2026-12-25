module

public import ChaosF.Section7.Proofs.PthThirdDense
public import ChaosF.Section7.Proofs.PthThirdDenseBudget
public import ChaosF.Section7.Proofs.PthThirdDenseScale
public import ChaosF.Section7.Proofs.PthCompareSelect
public import ChaosF.Section7.Proofs.PthShortLog
public import ChaosF.Section6.Proofs.GuardRows

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

/-- A uniform column bound controls the weighted sum over third labels. -/
theorem pth_third_interchange {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (W : Fin N → Fin N → ℝ) (T : Fin N → Fin N → ℝ) (D : Fin N → ℝ) (τ B : ℝ)
    (hτ : 0 ≤ τ) (hW : ∀ i j, 0 ≤ W i j) (hT : ∀ i k, 0 ≤ T i k)
    (hD : ∀ k, 0 ≤ D k)
    (hcol : ∀ k ∈ S, pth_total S (fun _ _ => True) (fun i j => W i j * T i k) ≤ B) :
    pth_total S Q (fun i j => W i j * (τ * ∑ k ∈ (S.erase i).erase j, T i k * D k)) ≤
      τ * (∑ k ∈ S, D k) * B := by
  let f := fun k i j => W i j * (T i k * D k)
  calc
    _ ≤ pth_total S Q (fun i j => τ * ∑ k ∈ S, f k i j) := by
      apply pth_total_mono
      intro i _ j _ _ _
      have hsum : (∑ k ∈ (S.erase i).erase j, T i k * D k) ≤ ∑ k ∈ S, T i k * D k :=
        Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
          (fun k _ _ => mul_nonneg (hT i k) (hD k))
      calc
        _ = (W i j * τ) * ∑ k ∈ (S.erase i).erase j, T i k * D k := by ring
        _ ≤ (W i j * τ) * ∑ k ∈ S, T i k * D k :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (hW i j) hτ)
        _ = _ := by unfold f; rw [← Finset.mul_sum]; ring
    _ = τ * ∑ k ∈ S, pth_total S Q (f k) := by
      rw [pth_total_mul, pth_total_sum]
    _ ≤ τ * ∑ k ∈ S, D k * B := by
      apply mul_le_mul_of_nonneg_left _ hτ
      apply Finset.sum_le_sum
      intro k hk
      have hf : f k = fun i j => D k * (W i j * T i k) := by
        funext i j
        dsimp [f]
        ring
      rw [hf, pth_total_mul]
      apply mul_le_mul_of_nonneg_left _ (hD k)
      exact (pth_total_restrict S Q (fun _ _ => True) _ (fun _ _ _ => trivial)
        (fun i _ j _ _ _ => mul_nonneg (hW i j) (hT i k))).trans (hcol k hk)
    _ = _ := by rw [mul_assoc, Finset.sum_mul]

/-- The integrated omitted force at a third label is nonnegative. -/
theorem pth_third_miss_nonneg {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (K : Pos → Pos) (b : Bool) (S₀ : Finset (Fin N)) (k : Fin N) (ht : I.a ≤ I.b) :
    0 ≤ I.miss E Z K b S₀ k := by
  unfold Step.miss
  refine Finset.sum_nonneg fun _ _ => intervalIntegral.integral_nonneg ht fun _ _ => ?_
  exact mul_nonneg (by unfold charge; positivity) (norm_nonneg _)

/-- Summing the dense columns against the missed impulse gains a power of the array size. -/
theorem pth_third_dense_sum {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (χ : ℝ → ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1)
    (hΛ₀ : 0 ≤ Λ₀) (hΛ : 0 ≤ Λ₁) (b : Bool) (z : ℝ)
    (hz : z ∈ Icc (F.E.ε N) (scRho N)) (Q : Fin N → Fin N → Prop) :
    let X := Z (L.I.from' b)
    let D (k : Fin N) := ∑ a : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ k
    pth_total S Q (fun i j => pth_W F L Z U κ b z i j *
      (scTau N * ∑ k ∈ (S.erase i).erase j,
        min (scTau N ^ 2 / powScale 19000 N) (Tw F L b X (Icc F.α F.θ) i k) * D k)) ≤
      8000 * logScale N ^ 3 * Λ₁ * Λ₀ ^ 2 * powScale (-500) N * (likelihoodScale N * L.I.h) := by
  intro X D
  let W := pth_W F L Z U κ b z
  let A := scTau N ^ 2 / powScale 19000 N
  let J := Icc F.α F.θ
  let V := fun i k => min A (Tw F L b X J i k)
  let C := 1000 * logScale N ^ 3 * Λ₁ * powScale 258612 N
  let d := charge N / L.I.d ^ 2 + L.I.h
  let K := outForce χ F.E.ζ (F.E.ε N) L.I.d
  let M := fun a k => L.I.miss F.E Z K a S₀ k
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' := zero_lt_one.trans_le hn
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn' _
  have hτ₁ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn' _
  have hs : L.I.Scales := by
    rcases h.ok.level with ho | hi
    · exact Or.inr (Or.inl ⟨ho.1, ho.2.1⟩)
    · exact Or.inl ⟨hi.1, hi.2.1⟩
  have hlog : 1 ≤ logScale N := st_logScale_one hN
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1000 * logScale N ^ 3) hΛ)
      (Real.rpow_nonneg hn'.le _)
  have hd : 0 ≤ d := by dsimp [d]; unfold charge; positivity
  have hW (i j) : 0 ≤ W i j := by unfold W pth_W Ww charge; split <;> positivity
  have hV (i k) : 0 ≤ V i k :=
    le_min (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hn'.le _))
      (le_min zero_le_one (guard_B_nonneg (L.I.from' b) X J i k hR hτ))
  have hM (a : Bool) (k : Fin N) : 0 ≤ M a k :=
    pth_third_miss_nonneg L.I F.E Z K a S₀ k ht.order
  have hD (k : Fin N) : 0 ≤ D k := Finset.sum_nonneg fun a _ => hM a k
  have hcol (k : Fin N) (hk : k ∈ S) :
      pth_total S (fun _ _ => True) (fun i j => W i j * V i k) ≤ C := by
    exact (pth_third_dense F L b X (yv F L Z U b) κ S P Bs T pad Cf cf hN (h.tests b).tubes
      (h.tests b).visits hΛ hτ hτ₁ (hF b) hh hh₁ (pth_short_radius hN L.I hs) z hz k).trans
      (pth_third_dense_budget hN L.I hs F.E (hF b).env.beta z hz.1 ‖(X k).2‖ Λ₁
        ((h.tests b).visits.speed k hk) hΛ)
  have hmiss (a : Bool) : ∑ k ∈ S, M a k ≤ Λ₀ ^ 2 * (L.I.h * pPlus L.I.h N * d) := by
    calc
      _ ≤ ∑ k ∈ S₀, M a k := Finset.sum_le_sum_of_subset_of_nonneg
        (h.tests b).sub (fun k _ _ => hM a k)
      _ ≤ Λ₀ * (L.I.h * L.I.P * d) := h.list.missplus a
      _ ≤ Λ₀ * (L.I.h * (Λ₀ * pPlus L.I.h N) * d) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.ok.allow.2 hh.le) hd) hΛ₀
      _ = _ := by ring
  have hsum : ∑ k ∈ S, D k ≤ 2 * Λ₀ ^ 2 * (L.I.h * pPlus L.I.h N * d) := by
    change (∑ k ∈ S, ∑ a : Bool, M a k) ≤ _
    rw [Finset.sum_comm, Fintype.sum_bool]
    exact (add_le_add (hmiss true) (hmiss false)).trans_eq (by ring)
  calc
    _ ≤ scTau N * (∑ k ∈ S, D k) * C :=
      pth_third_interchange S Q W V D _ C hτ.le hW hV hD hcol
    _ ≤ scTau N * (2 * Λ₀ ^ 2 * (L.I.h * pPlus L.I.h N * d)) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hτ.le) hC
    _ = (2000 * logScale N ^ 3 * Λ₁ * Λ₀ ^ 2) *
        (scTau N * powScale 258612 N * (L.I.h * pPlus L.I.h N * d)) := by dsimp only [C]; ring
    _ ≤ (2000 * logScale N ^ 3 * Λ₁ * Λ₀ ^ 2) *
        (4 * powScale (-500) N * (likelihoodScale N * L.I.h)) :=
      mul_le_mul_of_nonneg_left (pth_third_dense_scale hN L h.ok.level) (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
