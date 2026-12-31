module

public import RieszChaos.ProofsB.SignCore.SgeInitialLogDef
public import RieszChaos.ProofsB.SignCore.SgePathCharacteristic
public import RieszChaos.ProofsB.Cut.PathTrial

@[expose] public section

open Set Function
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Faà di Bruno with a pointwise weight: if `‖D^i g (Φ z)‖ ≤ C` for `1 ≤ i ≤ n` and
`‖D^i Φ z‖ ≤ D^i`, then `‖D^n (g ∘ Φ) z‖ ≤ n! C D^n`. Only the value at `Φ z` enters, so `C` may
depend on `z`. The order-zero term is removed by subtracting the constant `g (Φ z)`. -/
private theorem sge_factor_faa_positive {g : Phase → ℝ} {Φ : Phase → Phase} {n : ℕ}
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) (hΦ : ContDiff ℝ (n : WithTop ℕ∞) Φ) (z : Phase)
    {C D : ℝ} (hC0 : 0 ≤ C) (hn : 1 ≤ n)
    (hCi : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g (Φ z)‖ ≤ C)
    (hDi : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i Φ z‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun w => g (Φ w)) z‖ ≤ (Nat.factorial n : ℝ) * C * D ^ n := by
  let c : ℝ := g (Φ z)
  have hgc : ContDiff ℝ (n : WithTop ℕ∞) (fun w : Phase => g w - c) :=
    hg.sub contDiff_const
  have hmain := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := fun w : Phase => g w - c) (f := Φ)
    (n := n) (N := (n : WithTop ℕ∞)) hgc hΦ le_rfl z (C := C) (D := D)
    (fun i hin => by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp [c, hC0]
      · rw [iteratedFDeriv_sub_const hpos c]
        exact hCi i hpos hin)
    (fun i hi hin => hDi i hi hin)
  have hsub : iteratedFDeriv ℝ n (fun w : Phase => g (Φ w) - c) =
      iteratedFDeriv ℝ n (fun w : Phase => g (Φ w)) :=
    iteratedFDeriv_sub_const (by omega) c
  simpa [Function.comp_def, hsub] using hmain

/-- The smooth characteristic propagates positive-order log jets. -/
theorem sge_factor_mix_log_of_initial (D : CutTrial) (hi : SgeInitialLog D)
    (heq : ∀ (N : ℕ) t, t ∈ profileTimeInterval D.T → D.F N t = D.F N 0 ∘ D.flow.Φ 0 t)
    (J : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T,
      (∀ z, 0 < D.F N t z) ∧ ContDiff ℝ ∞ (D.F N t)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z,
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
        ‖iteratedFDeriv ℝ j (fun w => Real.log (D.F N t w)) z‖ ≤ C * (N : ℝ)^κ := by
  obtain ⟨hsm,C,hC,hjet⟩ := hi J hκ
  have h0 : (0 : ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl, by linarith [D.hT]⟩
  have hc (r : ℕ) := (sge_path_characteristic_jets D.hα (cut_path_trial D) D.flow
    D.clamped (r+1) (by omega)).1
  have hsΦ (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      ContDiff ℝ ∞ (D.flow.Φ 0 t) := by
    rw [contDiff_infty]
    intro r
    exact ((hc r).contDiff 0 h0 t ht).of_le (by exact_mod_cast (Nat.le_succ r))
  have exK (r : ℕ) := (hc r).deriv_bound (r+1) (by omega) le_rfl
  choose K hK hkb using exK
  let B := 1 + ∑ i ∈ Finset.range J, K i
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hK i)
  refine ⟨fun N hN t ht => ?_, (J.factorial : ℝ) * C * B^J,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (pow_nonneg (zero_le_one.trans hB) _),
    fun N hN t ht z j hj hjJ => ?_⟩
  · rw [heq N t ht]
    exact ⟨fun z => (hsm N hN).1 _, (hsm N hN).2.comp (hsΦ t ht)⟩
  · let g := fun w => Real.log (D.F N 0 w)
    have hsg : ContDiff ℝ ∞ g := (hsm N hN).2.log (fun w => ((hsm N hN).1 w).ne')
    have hfun : (fun w => Real.log (D.F N t w)) = fun w => g (D.flow.Φ 0 t w) := by
      rw [heq N t ht]
      rfl
    rw [hfun]
    have hh := sge_factor_faa_positive (hsg.of_le (by simp)) ((hsΦ t ht).of_le (by simp))
      z (C := C * (N : ℝ)^κ) (D := B) (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hj (fun i hi hij => hjet N hN _ i hi (hij.trans hjJ)) (fun i hi hij => by
        cases i with
        | zero => omega
        | succ i =>
          refine (hkb i 0 h0 t ht z).trans ?_
          have hle := Finset.single_le_sum (f := K) (fun k _ => hK k)
            (Finset.mem_range.mpr (show i < J by omega))
          have hKB : K i ≤ B := hle.trans (by dsimp [B]; linarith)
          exact hKB.trans (le_self_pow₀ hB (by omega)))
    refine hh.trans ?_
    calc
      (j.factorial : ℝ) * (C * (N : ℝ)^κ) * B^j =
          ((j.factorial : ℝ) * C * B^j) * (N : ℝ)^κ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hjJ) hC)
          (pow_le_pow_right₀ hB hjJ) (pow_nonneg (zero_le_one.trans hB) _) (by positivity)

#print axioms sge_factor_faa_positive
#print axioms sge_factor_mix_log_of_initial

end RieszChaos.ProofsB
