module

public import VPFPChaos.Tracking.H2.Close.FinG1

/-!
# H2 closing, FinG2: bounds on the drift, flux and source on separated configurations
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- A smooth compactly supported test function is `IsC3b` for some constant. -/
theorem trkH2f_isC3b {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) : ∃ K, IsC3b ψ K :=
  VPFPChaos.Tracking.X2.trkX2_isC3b_of_compactSupport hψ hψc

/-- Drift bound on separated configurations. -/
lemma trkH2f_drift_le {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 2 ≤ N)
    {E : ℝ → Pos → Pos} {s C₀ : ℝ} (hE : ∀ x, ‖E s x‖ ≤ C₀) {n k : ℕ} (hk : k ≤ n)
    (z : Fin n → Phase)
    (hsep : ∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(z i).1 - (z j).1‖) (i : Fin k) :
    ‖trkH2_drift φ (trkH2_a N) N E k s (trkH2_sub hk z) i‖ ≤ C₀ + k * (N : ℝ) ^ 8 := by
  unfold trkH2_drift
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hA : ∀ j ∈ (Finset.univ.erase i : Finset (Fin k)),
      ‖trkH2_A φ (trkH2_a N) ((trkH2_sub hk z i).1 - (trkH2_sub hk z j).1)‖ ≤ (N : ℝ) ^ 8 := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    apply trkH2f_A_le hφ hN
    apply hsep
    intro h
    exact hij (Fin.castLE_injective hk h)
  have hsum : ‖∑ j ∈ (Finset.univ.erase i : Finset (Fin k)),
      trkH2_A φ (trkH2_a N) ((trkH2_sub hk z i).1 - (trkH2_sub hk z j).1)‖ ≤ k * (N : ℝ) ^ 8 := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hA).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.erase i).card : ℝ) ≤ k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le k 1
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hsm : ‖(N : ℝ)⁻¹ • ∑ j ∈ (Finset.univ.erase i : Finset (Fin k)),
      trkH2_A φ (trkH2_a N) ((trkH2_sub hk z i).1 - (trkH2_sub hk z j).1)‖ ≤ k * (N : ℝ) ^ 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have h0 : 0 ≤ ‖∑ j ∈ (Finset.univ.erase i : Finset (Fin k)),
      trkH2_A φ (trkH2_a N) ((trkH2_sub hk z i).1 - (trkH2_sub hk z j).1)‖ := norm_nonneg _
    calc (N : ℝ)⁻¹ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hinv h0
      _ ≤ k * (N : ℝ) ^ 8 := by rw [one_mul]; exact hsum
  have hE' : ‖E s (trkH2_sub hk z i).1‖ ≤ C₀ := hE _
  calc _ ≤ ‖E s (trkH2_sub hk z i).1‖ + ‖(N : ℝ)⁻¹ • ∑ j ∈ (Finset.univ.erase i : Finset (Fin k)),
      trkH2_A φ (trkH2_a N) ((trkH2_sub hk z i).1 - (trkH2_sub hk z j).1)‖ := norm_add_le _ _
    _ ≤ C₀ + k * (N : ℝ) ^ 8 := add_le_add hE' hsm

/-- The velocity-gradient pairing of the flux is bounded by `K` times the vector. -/
lemma trkH2f_abs_inner_grad {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z : Fin k → Phase) (i : Fin k) (β : Pos) :
    |inner ℝ β (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)|
      ≤ K * ‖β‖ := by
  have hd : Differentiable ℝ ψ := hψ.contDiff.differentiable (by norm_num)
  rw [inner_gradV hd z i β]
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  refine (abs_fderiv_le hψ z _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_slotCLM_inr_le i β) hK

/-- Absolute value of a finite sum bounded termwise. -/
lemma trkH2f_abs_sum_le {m : ℕ} (f : Fin m → ℝ) (C : ℝ) (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ m * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |f i| ≤ ∑ _i : Fin m, C := Finset.sum_le_sum fun i _ => h i
    _ = m * C := by simp

/-- The internal-force term `N^{-1} ∑_{j} 1_{k ≤ j} A(x_{i} - x_j)` is bounded by `n N^8`. -/
lemma trkH2f_pair_sum_le {φ : Pos → ℝ} {N n k : ℕ} (hφ : trkH2_Mollifier φ) (hN : 2 ≤ N)
    {hk : k ≤ n} (z : Fin n → Phase)
    (hsep : ∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(z i).1 - (z j).1‖) (i : Fin k) :
    ‖(N : ℝ)⁻¹ • ∑ j : Fin n, (if k ≤ (j : ℕ) then
        trkH2_A φ (trkH2_a N) ((z (Fin.castLE hk i)).1 - (z j).1) else 0)‖ ≤ n * (N : ℝ) ^ 8 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hterm : ∀ j : Fin n, ‖(if k ≤ (j : ℕ) then
      trkH2_A φ (trkH2_a N) ((z (Fin.castLE hk i)).1 - (z j).1) else 0)‖ ≤ (N : ℝ) ^ 8 := by
    intro j
    split_ifs with hkj
    · apply trkH2f_A_le hφ hN
      apply hsep
      intro h
      have h2 := congrArg Fin.val h
      change (i : ℕ) = (j : ℕ) at h2
      have := i.isLt
      omega
    · simp only [norm_zero]
      positivity
  have hsum : ‖∑ j : Fin n, (if k ≤ (j : ℕ) then
      trkH2_A φ (trkH2_a N) ((z (Fin.castLE hk i)).1 - (z j).1) else 0)‖ ≤ n * (N : ℝ) ^ 8 := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    simp
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
  have h0 : 0 ≤ ‖∑ j : Fin n, (if k ≤ (j : ℕ) then
      trkH2_A φ (trkH2_a N) ((z (Fin.castLE hk i)).1 - (z j).1) else 0)‖ := norm_nonneg _
  calc (N : ℝ)⁻¹ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hinv h0
    _ ≤ n * (N : ℝ) ^ 8 := by rw [one_mul]; exact hsum

/-- The flux density is bounded on separated configurations with bounded rates. -/
lemma trkH2f_flux_le {φ : Pos → ℝ} {N n k : ℕ} (hφ : trkH2_Mollifier φ) (hN : 2 ≤ N)
    {E : ℝ → Pos → Pos} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (hk : k ≤ n) {s Bc : ℝ} (z : Fin n → Phase)
    (hsep : ∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(z i).1 - (z j).1‖)
    (hBc : ∀ i : Fin n, ‖trkH2_c φ (trkH2_a N) N E (fun _ => z) s i‖ ≤ Bc) :
    |trkH2_fluxAt φ (trkH2_a N) N E hk s ψ z| ≤ k * (K * (Bc + n * (N : ℝ) ^ 8)) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  unfold trkH2_fluxAt
  have hterm : ∀ i : Fin k,
      |inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s (Fin.castLE hk i)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, (if k ≤ (j : ℕ) then
            trkH2_A φ (trkH2_a N) ((z (Fin.castLE hk i)).1 - (z j).1) else 0))
        (gradient (fun v : Pos => ψ (Function.update (trkH2_sub hk z) i
          (((trkH2_sub hk z) i).1, v))) ((trkH2_sub hk z) i).2)|
        ≤ K * (Bc + n * (N : ℝ) ^ 8) := by
    intro i
    refine (trkH2f_abs_inner_grad hψ (trkH2_sub hk z) i _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK
    refine (norm_add_le _ _).trans ?_
    exact add_le_add (hBc (Fin.castLE hk i)) (trkH2f_pair_sum_le hφ hN z hsep i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin k, K * (Bc + n * (N : ℝ) ^ 8) := Finset.sum_le_sum fun i _ => hterm i
    _ = k * (K * (Bc + n * (N : ℝ) ^ 8)) := by simp

/-- The scalar source density is bounded on separated configurations with bounded rates. -/
theorem trkH2f_source_le {φ : Pos → ℝ} {N n k : ℕ} {ν α : ℝ} (hφ : trkH2_Mollifier φ)
    (hN : 2 ≤ N) {E : ℝ → Pos → Pos} {Gfun : ℝ → Phase → Pos} (hk : k ≤ n) {s Bc Mg : ℝ}
    (hBc0 : 0 ≤ Bc) (hMg0 : 0 ≤ Mg) (hG : ∀ w : Phase, ‖Gfun s w‖ ≤ Mg) (z : Fin n → Phase)
    (hsep : ∀ i j : Fin n, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(z i).1 - (z j).1‖)
    (hBc : ∀ i : Fin n, ‖trkH2_c φ (trkH2_a N) N E (fun _ => z) s i‖ ≤ Bc) :
    |trkH2_sourceAt φ N ν E k hk α Gfun s z|
      ≤ |α| * (k * (Bc * Mg)) + |α| * (n * (n * ((N : ℝ) ^ 8 * Mg)))
        + |ν| * α ^ 2 * (n * Mg ^ 2) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have h1 : |∑ i : Fin k, inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s (Fin.castLE hk i))
      (Gfun s (z (Fin.castLE hk i)))| ≤ k * (Bc * Mg) := by
    refine trkH2f_abs_sum_le _ _ fun i => ?_
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hBc _) (hG _) (norm_nonneg _) hBc0
  have hj : ∀ j : Fin n, |(if k ≤ (j : ℕ) then ∑ i : Fin n, (if i ≠ j then
      inner ℝ (trkH2_A φ (trkH2_a N) ((z j).1 - (z i).1)) (Gfun s (z j)) else 0) else 0)|
      ≤ n * ((N : ℝ) ^ 8 * Mg) := by
    intro j
    split_ifs with hkj
    · refine trkH2f_abs_sum_le _ _ fun i => ?_
      split_ifs with hij
      · refine (abs_real_inner_le_norm _ _).trans ?_
        exact mul_le_mul (trkH2f_A_le hφ hN (hsep j i (Ne.symm hij))) (hG _) (norm_nonneg _)
          (by positivity)
      · simp only [abs_zero]
        positivity
    · simp only [abs_zero]
      positivity
  have h2 := trkH2f_abs_sum_le _ _ hj
  have h3 : |∑ j : Fin n, (if k ≤ (j : ℕ) then ‖Gfun s (z j)‖ ^ 2 else 0)| ≤ n * Mg ^ 2 := by
    refine trkH2f_abs_sum_le _ _ fun j => ?_
    split_ifs with hkj
    · rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG _) 2
    · simp only [abs_zero]
      positivity
  unfold trkH2_sourceAt
  have p1 : |-α * ∑ i : Fin k, inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s (Fin.castLE hk i))
      (Gfun s (z (Fin.castLE hk i)))| ≤ |α| * (k * (Bc * Mg)) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg α)
  have p2 : |(α / (N : ℝ)) * (∑ j : Fin n, (if k ≤ (j : ℕ) then ∑ i : Fin n, (if i ≠ j then
      inner ℝ (trkH2_A φ (trkH2_a N) ((z j).1 - (z i).1)) (Gfun s (z j)) else 0) else 0))|
      ≤ |α| * (n * (n * ((N : ℝ) ^ 8 * Mg))) := by
    rw [abs_mul, abs_div, abs_of_pos hNpos]
    have hd : |α| / (N : ℝ) ≤ |α| := div_le_self (abs_nonneg α) hN1
    exact (mul_le_mul hd h2 (abs_nonneg _) (abs_nonneg α))
  have p3 : |ν * α ^ 2 * ∑ j : Fin n, (if k ≤ (j : ℕ) then ‖Gfun s (z j)‖ ^ 2 else 0)|
      ≤ |ν| * α ^ 2 * (n * Mg ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α ^ 2)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have q1 := abs_add_le (-α * ∑ i : Fin k, inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s
      (Fin.castLE hk i)) (Gfun s (z (Fin.castLE hk i))))
      ((α / (N : ℝ)) * (∑ j : Fin n, (if k ≤ (j : ℕ) then ∑ i : Fin n, (if i ≠ j then
        inner ℝ (trkH2_A φ (trkH2_a N) ((z j).1 - (z i).1)) (Gfun s (z j)) else 0) else 0)))
  have q2 := abs_add_le (-α * ∑ i : Fin k, inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => z) s
      (Fin.castLE hk i)) (Gfun s (z (Fin.castLE hk i))) + (α / (N : ℝ)) * (∑ j : Fin n,
        (if k ≤ (j : ℕ) then ∑ i : Fin n, (if i ≠ j then
        inner ℝ (trkH2_A φ (trkH2_a N) ((z j).1 - (z i).1)) (Gfun s (z j)) else 0) else 0)))
      (ν * α ^ 2 * ∑ j : Fin n, (if k ≤ (j : ℕ) then ‖Gfun s (z j)‖ ^ 2 else 0))
  linarith [p1, p2, p3, q1, q2]

end VPFPChaos.Tracking.H2.Close
