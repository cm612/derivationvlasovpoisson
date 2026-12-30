module
public import ChaosF.Section7.Proofs.W1HatOn
public import ChaosF.Section7.Proofs.W1HatRepeatedDet

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical

def w1HatRepeatedReady {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (Y : Fin N→Fin N→ℝ→Pos) (κ pad Cf cf A : ℝ) (S₀ S : Finset (Fin N)) : Prop :=
  arr_WindowSetup F L.I.a N pad Cf cf ∧ W1HatTubeData F L false Z Y κ A S ∧
  (∀ i∈S₀,(((S₀.erase i).filter fun k=>L.I.near F.E false (Z i) (Z k)).card:ℝ)≤A) ∧
  (∀ i j t,‖Y i j t‖=‖Y j i t‖) ∧
  w1_hat_RepTest F L false Z Y κ A S 0 ∧ w1_hat_RepTest F L false Z Y κ A S 1

theorem w1_hat_repeated_from_events (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (χ : ℝ→ℝ)
    (κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ)
    (he : w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      fun F L Z Y _ A _ S₀ S=>w1HatRepeatedReady F L Z Y κ pad Cf cf A S₀ S) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ A _ S₀ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
        ∑ i∈S,∑ j∈S.erase i,Ww F L false Z Y κ z (Icc L.I.b L.T') i j*
          ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*
            (bn F L false Z S₀ i k+bn F L false Z S₀ j k)≤
          A*(L.nn*scTau L.nn*(charge L.nn*scTau L.nn+charge L.nn*scTau L.nn*L.I.h/scRf L.nn))) := by
  apply w1_hat_raise he 26 4 0 0 (by norm_num)
  intro N _ F L Z Y Λ A B c S₀ S hF ho hS hA hAB hpoly hdata z hz
  obtain ⟨hw,hd,hp,hY,h₀,h₁⟩ := hdata
  have hAA : A∈Ioc 0 A := ⟨hA,le_rfl⟩
  have H := w1_hat_repeated_det F L false Z Y S₀ S κ z A A A A A hw ho hz hAA hAA le_rfl le_rfl hd hp hY h₀ h₁
  have hτ : 0≤scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hh : 0≤L.I.h := (arr_rep_time hF.two ho.choose_spec).1.le
  refine H.trans ?_
  have hscale : (N:ℝ)*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N)=
      scTau N*(scTau N+scTau N*L.I.h/scRf N) := by
    unfold charge
    have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by have := hF.two; omega)
    field_simp <;> ring
  change _≤B*((N:ℝ)*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N))
  rw [hscale]
  exact mul_le_mul_of_nonneg_right (by simpa using hpoly) (by positivity)

end ChaosF.Proofs
