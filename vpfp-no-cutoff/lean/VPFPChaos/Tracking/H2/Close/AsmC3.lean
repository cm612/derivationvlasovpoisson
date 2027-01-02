module

public import VPFPChaos.Tracking.H2.Close.AsmGen
public import VPFPChaos.Tracking.H2.Close.AsmBound
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# H2 closing, uniform `C³` bounds for the weighted test

Generic bounds for products, exponentials of sums of single-coordinate functions, and composition
with compactly supported test functions, used to show that the weighted test is `IsC3b`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface VPFPChaos.Dynkin

/-- Derivative of a composition with a continuous linear map on the right, in norm. -/
lemma trkH2c_iter_comp_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {N : WithTop ℕ∞}
    (hf : ContDiff ℝ N f) (L : E →L[ℝ] F) (x : E) {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ N) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hf x hi]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i f (L x)) (fun _ : Fin i => L)
  simpa [Finset.prod_const] using h

/-- A `C^∞` function with compact support has bounded derivatives of orders `≤ 3`. -/
lemma trkH2c_psi_bound {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ C := by
  have hc : ∀ i : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ C := fun i =>
    (hψ.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hψc.iteratedFDeriv i)
  choose C hC using hc
  refine ⟨∑ m ∈ Finset.range 4, max (C m) 0, Finset.sum_nonneg fun m _ => le_max_right _ _,
    fun i hi x => ?_⟩
  calc ‖iteratedFDeriv ℝ i ψ x‖ ≤ C i := hC i x
    _ ≤ max (C i) 0 := le_max_left _ _
    _ ≤ ∑ m ∈ Finset.range 4, max (C m) 0 :=
        Finset.single_le_sum (f := fun m => max (C m) 0) (fun m _ => le_max_right _ _)
          (Finset.mem_range.mpr (by omega))

/-- Leibniz bound for the product of two functions with bounded derivatives of orders `≤ 3`. -/
lemma trkH2c_mul_bound {n : ℕ} {f g : (Fin n → Phase) → ℝ} (hf : ContDiff ℝ (3 : ℕ∞) f)
    (hg : ContDiff ℝ (3 : ℕ∞) g) {Af Ag : ℝ} (hAf0 : 0 ≤ Af) (hAg0 : 0 ≤ Ag)
    (hAf : ∀ i : ℕ, i ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ Af)
    (hAg : ∀ i : ℕ, i ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ Ag)
    {m : ℕ} (hm : m ≤ 3) (z : Fin n → Phase) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) z‖ ≤ 2 ^ m * Af * Ag := by
  refine (norm_iteratedFDeriv_mul_le hf hg z (by exact_mod_cast hm)).trans ?_
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (m - i) g z‖
        ≤ (m.choose i : ℝ) * Af * Ag := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := hAf i (by omega) z
    have h2 := hAg (m - i) (by omega) z
    have hc : (0 : ℝ) ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
    rw [mul_assoc, mul_assoc, ← mul_assoc ((m.choose i : ℝ)) ‖iteratedFDeriv ℝ i f z‖]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) hAf0) hc
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  exact_mod_cast Nat.sum_range_choose m

/-- The constant `1 + Σ_j ‖proj_j‖` bounding the coordinate projections (depends on `n` only). -/
noncomputable def trkH2c_Qn (n : ℕ) : ℝ :=
  1 + ∑ j : Fin n, ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j‖

lemma trkH2c_Qn_one (n : ℕ) : 1 ≤ trkH2c_Qn n := by
  unfold trkH2c_Qn
  have : 0 ≤ ∑ j : Fin n, ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  linarith

lemma trkH2c_proj_le_Qn (n : ℕ) (j : Fin n) :
    ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j‖ ≤ trkH2c_Qn n := by
  have h := Finset.single_le_sum
    (f := fun j => ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ j)
  unfold trkH2c_Qn
  linarith

/-- Bound on the derivatives of a sum of single-coordinate functions. -/
lemma trkH2c_sum_bound {n : ℕ} (g : Fin n → Phase → ℝ) (hg : ∀ j, ContDiff ℝ (3 : ℕ∞) (g j))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j : Fin n, ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i (g j) y‖ ≤ C)
    {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (z : Fin n → Phase) :
    ‖iteratedFDeriv ℝ i (fun w : Fin n → Phase => ∑ j : Fin n, g j (w j)) z‖
      ≤ (n : ℝ) * C * (trkH2c_Qn n) ^ 3 := by
  have hQ1 := trkH2c_Qn_one n
  have hFc : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiff ℝ (i : ℕ∞) (fun w : Fin n → Phase => g j (w j)) := by
    intro j _
    have hp : ContDiff ℝ (3 : ℕ∞) (fun w : Fin n → Phase => w j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j).contDiff
    exact ((hg j).comp hp).of_le (by exact_mod_cast hi3)
  have hfun : (fun w : Fin n → Phase => ∑ j : Fin n, g j (w j))
      = fun w => ∑ j ∈ (Finset.univ : Finset (Fin n)), (fun w' : Fin n → Phase => g j (w' j)) w :=
    rfl
  rw [hfun, iteratedFDeriv_sum hFc, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ‖iteratedFDeriv ℝ i (fun w' : Fin n → Phase => g j (w' j)) z‖ ≤ C * (trkH2c_Qn n) ^ 3 := by
    intro j _
    have hcomp := trkH2c_iter_comp_right (f := g j) (N := (3 : WithTop ℕ∞))
      (hg j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j) z
      (i := i) (by exact_mod_cast hi3)
    have hb := hC j i hi1 hi3 (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j z)
    have hp : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j‖ ^ i
        ≤ (trkH2c_Qn n) ^ 3 := by
      have h1 : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j‖ ^ i
          ≤ (trkH2c_Qn n) ^ i :=
        pow_le_pow_left₀ (norm_nonneg _) (trkH2c_proj_le_Qn n j) i
      have h2 : (trkH2c_Qn n) ^ i ≤ (trkH2c_Qn n) ^ 3 := pow_le_pow_right₀ hQ1 hi3
      exact h1.trans h2
    have hfj : (fun w' : Fin n → Phase => g j (w' j))
        = g j ∘ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j := rfl
    rw [hfj]
    refine hcomp.trans ?_
    exact mul_le_mul hb hp (by positivity) hC0
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Bound on the derivatives of `exp ∘ F` for a `C³` function `F` with bounded values and
bounded derivatives of orders `1, 2, 3`. -/
lemma trkH2c_exp_comp_bound {n : ℕ} {F : (Fin n → Phase) → ℝ} (hF : ContDiff ℝ (3 : ℕ∞) F)
    {B D : ℝ} (hB : ∀ z, |F z| ≤ B) (hD1 : 1 ≤ D)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ i F z‖ ≤ D)
    {m : ℕ} (hm : m ≤ 3) (z : Fin n → Phase) :
    ‖iteratedFDeriv ℝ m (Real.exp ∘ F) z‖ ≤ (m.factorial : ℝ) * Real.exp B * D ^ m := by
  have hexp : ContDiff ℝ (3 : ℕ∞) Real.exp := Real.contDiff_exp
  have hC : ∀ i : ℕ, i ≤ m → ‖iteratedFDeriv ℝ i Real.exp (F z)‖ ≤ Real.exp B := by
    intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp i]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB z))
  have hD' : ∀ i : ℕ, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i F z‖ ≤ D ^ i := by
    intro i hi1 him
    refine (hD i hi1 (him.trans hm) z).trans ?_
    exact le_self_pow₀ hD1 (by omega)
  have hmN : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((3 : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast hm
  have key := norm_iteratedFDeriv_comp_le hexp hF hmN z hC hD'
  simpa using key

/-- The weighted test at a fixed time is `IsC3b` with a constant independent of the time. -/
theorem trkH2a_test_C3 {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH2_Backward ν t E u Gfun) (mfun : ℝ → ℝ) (α : ℝ) :
    ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) t, IsC3b (trkH2_weightedTest (n := n) hk ψ u mfun t α s) K := by
  obtain ⟨K, hK⟩ := hB.phase_reg
  obtain ⟨Mu, hMu⟩ := hB.u_bounded
  obtain ⟨Cψ, hCψ0, hCψ⟩ := trkH2c_psi_bound hψ hψc
  set L : (Fin n → Phase) →L[ℝ] (Fin k → Phase) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase)
      (Fin.castLE hk i) with hL
  have hLz : ∀ z, L z = trkH2_sub hk z := fun z => rfl
  have hLpow : ∀ m : ℕ, m ≤ 3 → ‖L‖ ^ m ≤ (1 + ‖L‖) ^ 3 := by
    intro m hm
    have h0 : 0 ≤ ‖L‖ := norm_nonneg _
    calc ‖L‖ ^ m ≤ (1 + ‖L‖) ^ m := pow_le_pow_left₀ h0 (by linarith) m
      _ ≤ (1 + ‖L‖) ^ 3 := pow_le_pow_right₀ (by linarith) hm
  set AP : ℝ := Cψ * (1 + ‖L‖) ^ 3 with hAP
  have hAP0 : 0 ≤ AP := mul_nonneg hCψ0 (pow_nonneg (by linarith [norm_nonneg L]) 3)
  have hKnn : 0 ≤ |K| := abs_nonneg _
  have hMnn : 0 ≤ |Mu| := abs_nonneg _
  set Dv : ℝ := (n : ℝ) * (|α| * |K|) * (trkH2c_Qn n) ^ 3 with hDv
  have hDv0 : 0 ≤ Dv := by
    have := trkH2c_Qn_one n
    rw [hDv]
    have h3 : 0 ≤ (trkH2c_Qn n) ^ 3 := pow_nonneg (by linarith) 3
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) hKnn)) h3
  set D : ℝ := 1 + Dv with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  set B : ℝ := |α| * ((n : ℝ) * (|Mu| + |mfun t|)) with hB'
  have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hMnn (abs_nonneg _)))
  set AE : ℝ := 6 * Real.exp B * D ^ 3 with hAE
  have hAE0 : 0 ≤ AE := mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    (pow_nonneg (by linarith) 3)
  set AW : ℝ := 8 * AP * AE with hAW
  refine ⟨AW, fun s hs => ?_⟩
  have hus3 : ContDiff ℝ (3 : ℕ∞) (fun q : Phase => u s q) := (hK s hs).1
  have hUk : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ q : Phase, ‖iteratedFDeriv ℝ i (u s) q‖ ≤ |K| :=
    fun i h1 h3 q => ((hK s hs).2 i h1 h3 q).trans (le_abs_self K)
  have hUb : ∀ q : Phase, |u s q| ≤ |Mu| := fun q => ((hMu s hs q).trans (le_abs_self Mu))
  set F : (Fin n → Phase) → ℝ := fun w => α * trkH2_extPhi (n := n) k u mfun t s w with hF
  set gg : Fin n → Phase → ℝ :=
    fun j y => if k ≤ (j : ℕ) then α * (u s y - mfun t) else 0 with hgg
  have hFsum : ∀ w, F w = ∑ j : Fin n, gg j (w j) := by
    intro w
    simp only [hF, hgg, trkH2_extPhi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hFfun : F = fun w => ∑ j : Fin n, gg j (w j) := funext hFsum
  have hgC3 : ∀ j, ContDiff ℝ (3 : ℕ∞) (gg j) := by
    intro j
    simp only [hgg]
    split_ifs
    · exact contDiff_const.mul (hus3.sub contDiff_const)
    · exact contDiff_const
  have hggB : ∀ j : Fin n, ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ y : Phase,
      ‖iteratedFDeriv ℝ i (gg j) y‖ ≤ |α| * |K| := by
    intro j i hi1 hi3 y
    simp only [hgg]
    split_ifs with h
    · have e : (fun y' : Phase => α * (u s y' - mfun t)) = α • (fun y' => u s y' - mfun t) := rfl
      have hcd : ContDiffAt ℝ (i : WithTop ℕ∞) (fun y' : Phase => u s y' - mfun t) y :=
        (hus3.sub contDiff_const).contDiffAt.of_le (by exact_mod_cast hi3)
      rw [e, iteratedFDeriv_const_smul_apply hcd, iteratedFDeriv_sub_const_apply hi1]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hUk i hi1 hi3 y) (abs_nonneg _)
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp [mul_nonneg (abs_nonneg _) hKnn]
  have hFder : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ i F z‖ ≤ D := by
    intro i hi1 hi3 z
    rw [hFfun]
    have h := trkH2c_sum_bound gg hgC3 (mul_nonneg (abs_nonneg _) hKnn) hggB hi1 hi3 z
    rw [hD]
    linarith [h]
  have hFB : ∀ w, |F w| ≤ B := by
    intro w
    simp only [hF]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (trkH2b_ext_abs (n := n) (k := k) u mfun t s hUb w)
      (abs_nonneg _)
  have hFC3 : ContDiff ℝ (3 : ℕ∞) F := by
    rw [hFfun]
    exact ContDiff.sum fun j _ =>
      (hgC3 j).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phase) j).contDiff
  have hEx : ∀ m : ℕ, m ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ m (Real.exp ∘ F) z‖ ≤ AE := by
    intro m hm z
    refine (trkH2c_exp_comp_bound hFC3 hFB hD1 hFder hm z).trans ?_
    have hf : (m.factorial : ℝ) ≤ 6 := by
      interval_cases m <;> norm_num [Nat.factorial]
    have hDm : D ^ m ≤ D ^ 3 := pow_le_pow_right₀ hD1 hm
    have hexp0 : 0 ≤ Real.exp B := (Real.exp_pos _).le
    have hDm0 : 0 ≤ D ^ m := pow_nonneg (by linarith) m
    calc (m.factorial : ℝ) * Real.exp B * D ^ m
        ≤ 6 * Real.exp B * D ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hf hexp0) hDm hDm0
            (mul_nonneg (by norm_num) hexp0)
      _ = AE := rfl
  have hP : ∀ m : ℕ, m ≤ 3 → ∀ z,
      ‖iteratedFDeriv ℝ m (fun w : Fin n → Phase => ψ (trkH2_sub hk w)) z‖ ≤ AP := by
    intro m hm z
    have e : (fun w : Fin n → Phase => ψ (trkH2_sub hk w)) = ψ ∘ L := rfl
    rw [e]
    have hmN : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    refine (trkH2c_iter_comp_right (f := ψ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hψ L z hmN).trans ?_
    have h1 := hCψ m hm (L z)
    exact mul_le_mul h1 (hLpow m hm) (pow_nonneg (norm_nonneg _) _) hCψ0
  have hPC3 : ContDiff ℝ (3 : ℕ∞) (fun w : Fin n → Phase => ψ (trkH2_sub hk w)) := by
    have e : (fun w : Fin n → Phase => ψ (trkH2_sub hk w)) = ψ ∘ L := rfl
    rw [e]
    have hψ3 : ContDiff ℝ (3 : ℕ∞) ψ := hψ.of_le (by simp)
    exact hψ3.comp L.contDiff
  have hExC3 : ContDiff ℝ (3 : ℕ∞) (Real.exp ∘ F) :=
    Real.contDiff_exp.comp hFC3
  have hW : ∀ m : ℕ, m ≤ 3 → ∀ z,
      ‖iteratedFDeriv ℝ m (fun w : Fin n → Phase => ψ (trkH2_sub hk w) * (Real.exp ∘ F) w) z‖
        ≤ 8 * AP * AE := by
    intro m hm z
    refine (trkH2c_mul_bound hPC3 hExC3 hAP0 hAE0 (fun i hi z => hP i hi z)
      (fun i hi z => hEx i hi z) hm z).trans ?_
    have h2m : (2 : ℝ) ^ m ≤ 8 := by
      calc (2 : ℝ) ^ m ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hm
        _ = 8 := by norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2m hAP0) hAE0
  have hWeq : trkH2_weightedTest (n := n) hk ψ u mfun t α s
      = fun w : Fin n → Phase => ψ (trkH2_sub hk w) * (Real.exp ∘ F) w := rfl
  rw [hWeq]
  have hWC : ContDiff ℝ (3 : ℕ∞) (fun w : Fin n → Phase => ψ (trkH2_sub hk w) * (Real.exp ∘ F) w) :=
    hPC3.mul hExC3
  have hz0 : ∀ z, |(fun w : Fin n → Phase => ψ (trkH2_sub hk w) * (Real.exp ∘ F) w) z| ≤ 8 * AP * AE := by
    intro z
    have h := hW 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  refine ⟨hWC, hz0, ?_, ?_, ?_⟩
  · intro z
    rw [← norm_iteratedFDeriv_one]
    exact hW 1 (by norm_num) z
  · intro z
    exact hW 2 (by norm_num) z
  · intro z
    exact hW 3 (by norm_num) z

end VPFPChaos.Tracking.H2.Close
