module
public import ChaosF.Setting.Scales
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ChaosF.Proofs
open Finset Set Classical

noncomputable def frameOmitProjW {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  charge N*(1+‖(Z i).2‖+‖(Z j).2‖)
noncomputable def frameOmitProjRow {N : ℕ} (Z : Config N) (S : Finset (Fin N)) : ℝ :=
  ∑ i∈Sᶜ,∑ j∈Finset.univ.erase i,frameOmitProjW Z i j
/-- Projection row at a fixed time. All retained velocities have the
list speed cap. The velocities of the two omitted endpoints are
counted in the same omitted row, with qN=1. -/
theorem frame_omit_projection_row {N : ℕ} (hN : 2≤N) (X : Config N)
    (S : Finset (Fin N)) (V : ℝ) (hV : 0≤V)
    (hSpeed : ∀ i∈S,‖(X i).2‖≤V) :
    frameOmitProjRow X S≤(1+V)*(Sᶜ.card:ℝ)+2*∑ i∈Sᶜ,‖(X i).2‖ := by
  let D := Sᶜ
  let b := fun i : Fin N=>‖(X i).2‖
  let d := (D.card:ℝ)
  let B := ∑ i∈D,b i
  have hB : 0≤B := sum_nonneg fun i _=>norm_nonneg (X i).2
  have hd : 0≤d := by unfold d; positivity
  have hdN : d≤(N:ℝ) := by unfold d; exact_mod_cast (show D.card≤N from by simpa using (Finset.card_le_univ D))
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hq : 0≤charge N := by unfold charge; positivity
  have hqN : charge N*(N:ℝ)=1 := by unfold charge; field_simp
  have hsumS : ∑ i∈S,b i≤(N:ℝ)*V := by
    calc
      _ ≤ ∑ _i∈S,V := sum_le_sum hSpeed
      _ = (S.card:ℝ)*V := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card≤N from by simpa using Finset.card_le_univ S)) hV
  have hsum : ∑ i : Fin N,b i≤(N:ℝ)*V+B := by
    rw [←Finset.sum_add_sum_compl S]
    exact add_le_add hsumS le_rfl
  have hqd : charge N*d≤1 := (mul_le_mul_of_nonneg_left hdN hq).trans_eq hqN
  unfold frameOmitProjRow frameOmitProjW
  change ∑ i∈D,∑ j∈Finset.univ.erase i,charge N*(1+b i+b j)≤_
  calc
    _ ≤ ∑ i∈D,∑ j : Fin N,charge N*(1+b i+b j) := by
      exact sum_le_sum fun i _=>sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _=>by unfold b; positivity)
    _ = charge N*((N:ℝ)*d+(N:ℝ)*B+d*∑ j : Fin N,b j) := by
      simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold d B
      ring
    _ ≤ charge N*((N:ℝ)*d+(N:ℝ)*B+d*((N:ℝ)*V+B)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hsum hd) _) hq
    _ = d+B+d*V+(charge N*d)*B := by
      calc
        _ = (charge N*(N:ℝ))*d+(charge N*(N:ℝ))*B+
            (charge N*(N:ℝ))*d*V+(charge N*d)*B := by ring
        _ = _ := by rw [hqN]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hqd hB
      change (1+V)*d+2*B ≥ _
      nlinarith only [h]


end ChaosF.Proofs
