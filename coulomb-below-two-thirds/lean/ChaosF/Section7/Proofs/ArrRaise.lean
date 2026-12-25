module

public import ChaosF.Section7.Proofs.ArrJoin

/-! # Polynomial losses in tests on one retained array -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory

theorem arr_raise {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a : ℝ} {Q V : arr_Query}
    (hQ : OnArray P Bs T pad Cf cf a Q)
    (D : ℝ) (n r n₀ : ℕ) (hD : 0 ≤ D)
    (h : ∀ {N : ℕ}, n₀ ≤ N → ∀ (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
      (Λ A B c : ℝ) (S₀ S : Finset (Fin N)),
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ M, L.Ok F M) → S ⊆ S₀ →
      0 < A → A ≤ B → D*(1+A)^n*logScale N^r ≤ B →
      Q F L b Z Λ A c S₀ S → V F L b Z Λ B c S₀ S) :
    OnArray P Bs T pad Cf cf a V := by
  intro Cl ml Ct mt
  obtain ⟨A,c,hA,hc,k,N₁,hq⟩ := hQ Cl ml Ct mt
  let m := k + k*n + r
  let B := A+D*(1+A)^n
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,c,hB,hc,m,N₁+n₀,?_⟩
  intro F N L b hN hsetup hok
  obtain ⟨G,hG,hgood⟩ := hq F N L b (by omega) hsetup hok
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hprice hrow
  obtain ⟨O,hO,hret⟩ := hgood Z hZ S₀ hprice hrow
  let u := logScale N
  have hu : 1 ≤ u := st_logScale_one hsetup.two
  have hAB : A*u^k ≤ B*u^m :=
    mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_right₀ hu (by dsimp [m]; omega)) (by positivity) hB.le
  have hpoly : D*(1+A*u^k)^n*u^r ≤ B*u^m := by
    have hadd : 1+A*u^k ≤ (1+A)*u^k := by
      rw [add_mul,one_mul]
      exact add_le_add_left (one_le_pow₀ hu) _
    calc
      _ ≤ D*((1+A)*u^k)^n*u^r := by gcongr
      _ = D*(1+A)^n*u^(k*n+r) := by rw [pow_add,pow_mul,mul_pow]; ring
      _ ≤ B*u^m := mul_le_mul (le_add_of_nonneg_left hA.le)
        (pow_le_pow_right₀ hu (by dsimp [m]; omega)) (by positivity) hB.le
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right hAB hp),?_⟩
  intro S hS
  exact h (by omega) F L b Z _ _ _ _ S₀ S hsetup ⟨_,hok⟩
    (fun _ hi => (Finset.mem_sdiff.mp (hS hi)).1) (by change 0 < A*u^k; positivity)
    hAB hpoly (hret S hS)

end ChaosF.Proofs
