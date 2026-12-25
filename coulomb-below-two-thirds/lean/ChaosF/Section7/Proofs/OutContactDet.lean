module

public import ChaosF.Section7.Proofs.OutContactSeeds
public import ChaosF.Section7.Proofs.OutContactTransfer
public import ChaosF.Section4.Proofs.ContactListDet

/-! # Applying the contact refinement with the longer-step allowance -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S7 Classical

theorem out_contact_det (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ N ≥ 16, ∀ (I : Step N) (E : Env) (Z : ℝ → Config N)
      (U : Finset (Fin N)) (pad Cf cf c R Λ : ℝ),
      E.Good pad Cf cf → E.Solution Z → I.InTime E.T → 0<I.h → I.h≤1 → 0<I.d →
      50 ≤ R → R*I.d ≤ I.h → (N:ℝ)*I.h*(R*I.d)^2 ≤ 1 →
      I.d ≤ scD N → scD N ≤ 1 → Cf*I.h^2 ≤ I.d →
      1 ≤ Λ → likelihoodScale N ≤ I.P → 0<c → (N:ℝ)^(-c) ≤ 1/8 →
      Inherited E Z I U c Λ →
      (∀ b, out_ContactData (Z (I.from' b)) I.h I.d R Λ m) →
      (∀ u ∈ Icc I.a I.b, ∑ i ∈ univ.filter (fun i => logScale N^2/2 ≤ ‖(Z u i).2‖),
        (1+‖(Z u i).2‖) ≤ Λ*likelihoodScale N) →
      (∀ i, i ∉ U → ‖(Z I.a i).2‖ ≤ logScale N ^ 2 →
        ∀ u ∈ Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2) →
      ∀ 𝒮 : Finset Seg, ∑ σ ∈ 𝒮, (1+‖σ.v‖) ≤ Λ*I.P →
      (∀ j ∈ I.J \ U, ∀ u ∈ Icc I.a I.b, ∃ σ ∈ 𝒮, σ.Near (R*I.d) u (Z u j).1) →
      ∃ S, I.IsContactList E Z ((N:ℝ)^(-c)*I.d) (C*Λ^6*logScale N^4) m S := by
  obtain ⟨Cp,hCp,hpack⟩ := packing_row_proof
  let K₀ := 5*(2+3*(m:ℝ))
  let K₁ := (1+3*(m:ℝ))*(K₀+8*(m:ℝ)*(2*K₀+1))
  let C₀ := 3*(2*K₁+1)+4*Cp+2
  let K := 2+5*(m:ℝ)
  let B := 4+8*(m:ℝ)
  have hK : 1 ≤ K := by unfold K; linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  have hB : 1 ≤ B := by unfold B; linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  have hC₀ : 0<C₀ := by unfold C₀ K₁ K₀; positivity
  refine ⟨C₀*K^3*B, by unfold K B; positivity, ?_⟩
  intro N hN I E Z U pad Cf cf c R Λ hE hZ ht hh hh1 hd hR hRd hsc hdD hD hCf
    hΛ hp hc hsmall hi hdata hfast hv 𝒮 hcost hcov
  let δ := (N:ℝ)^(-c)*I.d
  let A := K*Λ^2
  have hp₀ : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hP := hp₀.trans hp
  have hΛA : Λ ≤ A := (show Λ ≤ Λ^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) hK)
  have hA := hΛ.trans hΛA
  have hδ : δ ≤ I.d/8 := (mul_le_mul_of_nonneg_right hsmall hd.le).trans_eq (by ring)
  have hsc' : (N:ℝ)*I.h*I.d^2 ≤ 1 := by
    have h : I.d ≤ R*I.d := le_mul_of_one_le_left hd.le (by linarith)
    exact le_trans (by gcongr) hsc
  obtain ⟨Ex,hEx,hgood⟩ := out_contact_exceptions I E Z R Λ m ht (by omega) hh hh1 hd hsc' hΛ
    (hdata false) (fun i hi' u hu => ((hi.error i hi' u hu false).2).trans
      (hδ.trans (by linarith))) (fun i hi' => hv i (fun h => hi' (hi.sub h)))
  have hSeeds := out_contact_seeds hN I E Z U c R Λ m ht hh hh1 hd hR hRd hsc hΛ hp hc hi
    (hdata false) 𝒮 hcost hcov
  have hpay : likelihoodScale N + (I.touched Z).card ≤ (B*A)*I.P := by
    have h₁ : (I.touched Z).card ≤ (I.J.card:ℝ) + Ex.card +
        (m:ℝ)*(Ex.card + ((contactSeeds I Z).card:ℝ)) := by
      exact_mod_cast contact_touched_bound I Z Ex m (fun i h h' => (hgood i h h').1)
    have hE' : (Ex.card:ℝ) ≤ A*I.P :=
      hEx.trans (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hA))
    have hJ := hi.card.trans (mul_le_mul_of_nonneg_right hΛA hP)
    have h₀ := hp.trans (le_mul_of_one_le_left hP hA)
    have hS : ((contactSeeds I Z).card:ℝ) ≤ 6*(A*I.P) := by
      rw [← mul_assoc]
      exact hSeeds.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (sq_nonneg Λ) hK) (by norm_num)) hP)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add hE' hS) (Nat.cast_nonneg m)
    have h₃ : 0 ≤ A*I.P := hp₀.trans h₀
    unfold B
    linarith only [h₁,hE',hJ,h₀,h₂,h₃,mul_nonneg (Nat.cast_nonneg m) h₃]
  choose Del hDel hTube using fun b => (hdata b).tube
  obtain ⟨DD,hDD,hTubeD⟩ := (hdata false).ball
  simp only [pow_zero,mul_one] at hDD hTubeD
  have hraise := mul_le_mul_of_nonneg_right hΛA hp₀
  let I' : Step N := {I with P := likelihoodScale N + (I.touched Z).card}
  obtain ⟨S,hS⟩ := contact_list_det (by omega : 8 ≤ N) I' E Z hE hZ ⟨ht.start,ht.order,ht.stop,ht.length⟩ hh hh1 hd hdD hD hsc'
    hCf A δ Cp hA hδ hCp m (hpack N (by omega)) rfl Ex hEx hgood hi.error
    (fun u hu => (hfast u hu).trans hraise) Del DD
    (fun b => (hDel b).trans hraise) (hDD.trans hraise) (fun b => (hdata b).box)
    (fun b x v hx hv u hu s hs => (hTube b x v hx hv u hu s hs).trans
      (mul_le_mul_of_nonneg_right hΛA (by positivity)))
    (fun x v hx hv u hu s hs => (hTubeD x v hx hv u hu s hs).trans
      (mul_le_mul_of_nonneg_left hΛA (by norm_num)))
  refine ⟨S,?_⟩
  rw [show C₀*K^3*B*Λ^6*logScale N^4 = (C₀*A^2*logScale N^4)*(B*A) by unfold A; ring]
  exact out_contact_transfer I E Z δ _ _ m S
    (by positivity) (one_le_mul_of_one_le_of_one_le hB hA) hh.le hd hpay hS

end ChaosF.Proofs
