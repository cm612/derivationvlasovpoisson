module
public import ChaosF.Section7.Proofs.W1HatOn
public import ChaosF.Section7.Proofs.W1HatNearDet

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical

/-- Exact deterministic input for the translated near clause.
The class test is imposed on the single pre-expanded deletion set O,
and the receiver list avoids both O and its past neighbours. -/
def w1HatNearReady {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (Y : Fin N→Fin N→ℝ→Pos) (κ pad Cf A : ℝ) (S₀ S : Finset (Fin N)) : Prop :=
  L.I.Prices F.E false A S₀ Z ∧
  (∀ i∈S,arr_Window.Bounded N (Z i)) ∧
  Visits F L false Z Y κ A S ∧ Tubes F L false Z Y κ A S ∧
  (∑ i∈S₀,∑ l∈S₀.erase i,bn F L false Z S₀ i l)≤A*N*(4*L.sq) ∧
  (∃ S',S⊆S' ∧ F.Coarse L.I.a Z 20 A S') ∧
  (∀ z∈Icc (F.E.ε N) (scRho N),∀ i j,i∈S→j∈S→
    Fine F L false Z Y κ z (Icc L.I.b L.T') i j→
    ∃ t∈Icc F.α F.θ,‖(F.rel L.I.a Z i j t).1‖≤20*scRf N) ∧
  ∃ K s O,W1NearSetup F L κ pad Cf K s ∧
    W1HatNearEvent F L false Z Y K s κ A O ∧
    (∀ i∈S,i∉O) ∧ (∀ i∈S,∀ l,Ne F L false Z S₀ i l→l∉O)

/-- Conditional exact PropSums.near on the joint law. The input is the
translated event, not an extra hypothesis on the physical solution. -/
theorem w1_hat_near_from_events (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (χ : ℝ→ℝ)
    (κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (hκ : 0≤κ)
    (he : w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      fun F L Z Y _ A _ S₀ S=>w1HatNearReady F L Z Y κ pad Cf A S₀ S) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ A _ S₀ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
        w1HatNearSum F L false Z Y S S₀ κ z≤A*(L.nn*scTau L.nn^3*L.sq)) := by
  apply w1_hat_raise he ((34359738368:ℝ)*65^5) 10 14 0 (by positivity)
  intro N _ F L Z Y Λ A B c S₀ S hF ho hS hA hAB hpoly hdata z hz
  obtain ⟨hPr,hBound,hV,hT,hPast,⟨S',hSS',hCo⟩,henc,K,s,O,hSet,E,hD,hPD⟩ := hdata
  obtain ⟨Λn,hL⟩ := ho
  have hL₁ : 1≤logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hL₀ : 0≤logScale N := zero_le_one.trans hL₁
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL₁
  have hA1 : 1≤(1+A)^2 := one_le_pow₀ (by linarith)
  let D := ⌈64*logScale N^2*(1+A)^2⌉₊
  have hDlo : 64*logScale N^2*(1+A)^2≤(D:ℝ) := Nat.le_ceil _
  have hD2 : (D:ℝ)≤65*logScale N^2*(1+A)^2 := by
    have H := (Nat.ceil_lt_add_one (show 0≤64*logScale N^2*(1+A)^2 by positivity)).le
    unfold D
    nlinarith only [H, mul_le_mul hL2 hA1 (by norm_num : (0:ℝ)≤1) (sq_nonneg _)]
  have hDA : A≤(D:ℝ) := by
    have H := mul_le_mul_of_nonneg_right hL2 (sq_nonneg (1+A))
    nlinarith only [H,hDlo,sq_nonneg A,hA.le]
  have hD1 : 1≤D := by
    have H : (1:ℝ)≤(D:ℝ) := by
      nlinarith only [hDlo,mul_le_mul hL2 hA1 (by norm_num : (0:ℝ)≤1) (sq_nonneg _)]
    exact_mod_cast H
  have hDV : 20+16*logScale N^2≤(D:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hA1 (sq_nonneg (logScale N))
    nlinarith only [H,hL2,hDlo]
  have hDC : 2*(12*logScale N^2*(1+A)*(1+A))≤(D:ℝ) := by
    nlinarith only [hDlo,mul_nonneg (sq_nonneg (logScale N)) (sq_nonneg (1+A))]
  have hs : 0≤L.sq := Real.sqrt_nonneg _
  have hPast' := hPast.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDA (Nat.cast_nonneg N)) (by positivity))
  have H := w1_hat_near_det F L false Z Y P Bs T pad Cf cf hF Λn hL κ s hκ hSet S₀ S O S'
    hS hBound hD hPD A A A hA.le hPr hSS' hCo henc hA.le hT hV E D hD1 hDA hDV hDC hDA hDA hPast' z hz
  have hτ : 0≤scTau N := hSet.hτ.le
  have hcoeff : (34359738368:ℝ)*logScale N^4*(D:ℝ)^5≤B := by
    calc
      _ ≤ (34359738368:ℝ)*logScale N^4*(65*logScale N^2*(1+A)^2)^5 := by gcongr
      _ = (34359738368:ℝ)*65^5*(1+A)^10*logScale N^14 := by ring
      _ ≤ _ := hpoly
  exact H.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

end ChaosF.Proofs
