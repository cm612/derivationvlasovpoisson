module

public import ChaosF.Section4.Proofs.RegularTests
public import ChaosF.Section4.Proofs.ContactDBallTests
public import ChaosF.Section7.Proofs.OutLongGrid
public import ChaosF.Section6.Proofs.PairCapScales

/-! # Launch data for the contact argument on longer steps -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S7 Classical MeasureTheory

def out_ContactTube {N : ℕ} (Z : Config N) (h d Λ : ℝ) (D : Finset (Fin N)) : Prop :=
  ∀ x v : Pos, ‖x‖ ≤ 2*(N:ℝ)^3 → ‖v‖ ≤ 2*(N:ℝ)^3 → ∀ u₀ ∈ Set.Icc (-1:ℝ) 1,
    ∀ l ∈ Set.Icc 0 (10*h*logScale N^2/(logScale N^2+‖v‖)),
      ((Dᶜ.filter fun i => ‖(Z i).2‖ ≤ logScale N^2 ∧ ∃ u ∈ Set.Icc u₀ (u₀+l),
        ‖x+(u-u₀)•v-((Z i).1+u•(Z i).2)‖ ≤ 20*d).card:ℝ) ≤ Λ*(1+N*h*d^2)

structure out_ContactData {N : ℕ} (Z : Config N) (h d R Λ : ℝ) (l : ℕ) : Prop where
  box : ∀ i, ‖Z i‖ ≤ (N:ℝ)^3
  fast : ∑ i ∈ regularFast Z, (1+‖(Z i).2‖) ≤ Λ*likelihoodScale N
  big : ((univ.filter fun i => l < (regGraphGroup (S4.flightGraph (50*d) (-h) h Z) i).card).card:ℝ)
    ≤ likelihoodScale N
  tube : ∃ D : Finset (Fin N), (D.card:ℝ) ≤ Λ*likelihoodScale N ∧ out_ContactTube Z h d Λ D
  wide : ∃ D : Finset (Fin N), (D.card:ℝ) ≤ Λ*likelihoodScale N ∧ out_ContactTube Z h (R*d) Λ D
  ball : ContactDBallTest Z Λ 0

theorem out_contact_scales (R : ℝ) (hR : 50 ≤ R) :
    ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N → ∀ h : ℝ, h = sch1 N ∨ h = scHm N →
      (N:ℝ)^(-1:ℝ) ≤ scd1 N ∧ R*scd1 N ≤ h ∧ h ≤ 1 ∧
      (N:ℝ)*h*(50*scd1 N)^2 ≤ (N:ℝ)^(-(60*eta)) ∧ (N:ℝ)*h*(R*scd1 N)^2 ≤ 1 := by
  have hr : 0 < R := by linarith
  obtain ⟨n,hsmall⟩ := cap_small_power (60*eta) (1/R^2) (by norm_num [eta]) (by positivity)
  refine ⟨n,?_⟩
  intro N hn hN h he
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have h₁ := hsmall N hn
  have h₂ := (le_div_iff₀ (by positivity)).mp h₁
  have hd : 0 < scd1 N := by unfold scd1 powScale; positivity
  have hle : h ≤ sch1 N := by
    rcases he with rfl | rfl
    · exact le_rfl
    · exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hh : 0 < h := by rcases he with rfl|rfl <;> exact Real.rpow_pos_of_pos hn0 _
  have h₃ : (N:ℝ)*h*(R*scd1 N)^2 ≤ (N:ℝ)^(-(60*eta)) := by
    calc
      _ ≤ (N:ℝ)*sch1 N*(R*scd1 N)^2 := by gcongr
      _ = R^2*((N:ℝ)*sch1 N*scd1 N^2) := by ring
      _ = R^2*(N:ℝ)^(-(121*eta)) := by
        unfold sch1 scd1 powScale
        rw [← Real.rpow_mul_natCast hn0.le]
        conv_lhs => arg 2; arg 1; arg 1; rw [← Real.rpow_one (N:ℝ)]
        rw [← Real.rpow_add hn0,← Real.rpow_add hn0]
        congr 2
        norm_num [eta]
      _ ≤ R^2*((N:ℝ)^(-(60*eta))*(N:ℝ)^(-(60*eta))) := by
        rw [← Real.rpow_add hn0]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc,mul_comm (R^2)]
        exact mul_le_of_le_one_left (by positivity) h₂
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]), ?_,
    hle.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])),
    le_trans ?_ h₃, h₃.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta]))⟩
  · have h₄ : scd1 N ≤ h*(N:ℝ)^(-(60*eta)) := by
      rcases he with rfl|rfl <;> unfold scd1 powScale
      · unfold sch1 powScale
        rw [← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
      · unfold scHm powScale
        rw [← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    calc
      _ ≤ R^2*(h*(N:ℝ)^(-(60*eta))) := mul_le_mul (by nlinarith) h₄ hd.le (sq_nonneg _)
      _ = h*((N:ℝ)^(-(60*eta))*R^2) := by ring
      _ ≤ h := mul_le_of_le_one_right hh.le h₂
  · gcongr

end ChaosF.Proofs
