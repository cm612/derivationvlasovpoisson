module

public import ChaosF.Section7.Proofs.OutContactTests

/-! # Free groups and both tube radii at every launch -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S7 Classical MeasureTheory

private theorem out_contact_widen {N : ℕ} (Z : Config N) (h d : ℝ) {A B : ℝ}
    (hh : 0 ≤ h) (hab : A ≤ B) (H : ∃ D : Finset (Fin N), (D.card:ℝ) ≤ A*likelihoodScale N ∧
      out_ContactTube Z h d A D) :
    ∃ D : Finset (Fin N), (D.card:ℝ) ≤ B*likelihoodScale N ∧ out_ContactTube Z h d B D := by
  obtain ⟨D,hD,hT⟩ := H
  exact ⟨D,hD.trans (mul_le_mul_of_nonneg_right hab (by unfold likelihoodScale; positivity)),
    fun x v hx hv u hu l hl => (hT x v hx hv u hu l hl).trans (mul_le_mul_of_nonneg_right hab
      (by positivity))⟩

theorem out_contact_grid (T pad Cf cf a R A : ℝ) (ha : 0<a) (hR : 50 ≤ R) (hA : 1 ≤ A) (r : ℕ) :
    ∃ B : ℝ, A ≤ B ∧ ∃ m l mt N₀ : ℕ, r ≤ m ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → Tested (N:=N) E a mt fun Z te => ∀ (run : Run N) jo J I,
        IsLong run E Z te J jo I → I.InTime T → ∀ b,
          out_ContactData (Z (I.from' b)) I.h I.d R (B*logScale N^m) l := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨A,le_rfl,r,0,0,0,le_rfl,fun E hE => (hCf hE.data.C_pos).elim⟩
  by_cases hcf : 0 < cf
  swap
  · exact ⟨A,le_rfl,r,0,0,0,le_rfl,fun E hE => (hcf hE.data.c_pos).elim⟩
  obtain ⟨Cs,hCs,n₁,hspeed⟩ := speed_tail_proof T pad Cf cf (a+6) (by linarith)
  obtain ⟨l,n₂,hfree⟩ := free_groups_proof T pad Cf cf (a+6) (60*eta) (by linarith) (by norm_num [eta])
  obtain ⟨Ct,hCt,t,n₃,htube⟩ := tube_count_proof T pad Cf cf (a+6+1) (by linarith)
  obtain ⟨n₄,hbox⟩ := capped_phase_tail T pad Cf cf (a+5) hCf hcf (by linarith)
  obtain ⟨Cd,hCd,k,n₅,hball⟩ := contact_Dball_fixed T pad Cf cf (a+6) (by linarith)
  obtain ⟨n₆,hsc⟩ := out_contact_scales R hR
  let B := A+Cs+Ct+Cd
  let m := r+t+k
  have hB : A ≤ B := by unfold B; linarith
  have hB0 := zero_le_one.trans (hA.trans hB)
  refine ⟨B,hB,m,l,?_⟩
  suffices H : ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → Tested (N:=N) E a mt fun Z te => ∀ (run : Run N) jo J I,
        IsLong run E Z te J jo I → I.InTime T → ∀ b,
          out_ContactData (Z (I.from' b)) I.h I.d R (B*logScale N^m) l by
    obtain ⟨mt,n,h⟩ := H
    exact ⟨mt,n,by unfold m; omega,h⟩
  refine out_long_grid_of T pad Cf cf a (fun {N} I _ _ z =>
    out_ContactData z I.h I.d R (B*logScale N^m) l) ?_ ⟨n₁+n₂+n₃+n₄+n₅+n₆,?_⟩
  · intro N I I' E b z _ _ hh hd
    rw [hh,hd]
    exact id
  intro E hE he N hn hN I hh hd ht b
  have hf : ChaosData T pad Cf cf E.f := he ▸ hE.data
  have ht' := (price_step_ends ht b).1
  obtain ⟨hdN,hRh,hh1,h50,_⟩ := hsc N (by omega) hN I.h hh
  rw [← hd] at hdN hRh h50
  have hd0 : 0 < I.d := lt_of_lt_of_le (by positivity) hdN
  have hdh : I.d ≤ R*I.d := le_mul_of_one_le_left hd0.le (by linarith)
  have hh0 := hd0.trans_le (hdh.trans hRh)
  obtain ⟨G₁,hG₁,h₁⟩ := hspeed E.f hf N (by omega) hN _ ht'
  obtain ⟨G₂,hG₂,h₂⟩ := hfree E.f hf N (by omega) hN _ ht' I.h (50*I.d) (by positivity)
    ((mul_le_mul_of_nonneg_right hR hd0.le).trans hRh) hh1 h50
  obtain ⟨G₃,hG₃,h₃⟩ := htube E.f hf N (by omega) hN _ ht' I.h I.d hdN (hdh.trans hRh) hh1
  obtain ⟨G₄,hG₄,h₄⟩ := htube E.f hf N (by omega) hN _ ht' I.h (R*I.d) (hdN.trans hdh) hRh hh1
  obtain ⟨G₅,hG₅,h₅⟩ := hball E.f hf N (by omega) hN _ ht'
  let G₆ : Set (Config N) := {Z | ∀ i,‖Z i‖≤(N:ℝ)^3}
  have hG₆ : SampleGood (a+6) 1 (productLaw E.f (I.from' b) N) G₆ := by
    simpa [G₆,show a+5+1=a+6 by ring] using hbox E.f hf N (by omega) hN _ ht'
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega))
    (by norm_num [eta])
  have hG : SampleGood (a+6) 1 (productLaw E.f (I.from' b) N) (G₃ ∩ G₄) := by
    refine ⟨hG₃.1.inter hG₄.1,?_⟩
    rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hG₃.2 hG₄.2).trans ?_)
    simpa only [one_mul] using confidence_two (a:=a+6) (a':=a+6+1) le_rfl hp1
  let Gs : Fin 5 → Set (Config N) := ![G₁,G₂,G₃∩G₄,G₅,G₆]
  have hGs (i : Fin 5) : SampleGood (a+1+5) 1 (productLaw E.f (I.from' b) N) (Gs i) := by
    rw [show a+1+5=a+6 by ring]
    fin_cases i
    · exact hG₁
    · exact hG₂
    · exact hG
    · exact hG₅
    · exact hG₆
  refine ⟨⋂ i,Gs i,price_five_events hN _ (a+1) Gs hGs,?_⟩
  intro Z hZ
  have hz (i : Fin 5) := Set.mem_iInter.mp hZ i
  have hL := mid_logScale_one_le N hN
  have hL0 := zero_le_one.trans hL
  have hp := zero_le_one.trans hp1
  have hCt' : Ct*logScale N^t ≤ B*logScale N^m :=
    mul_le_mul (by unfold B; linarith) (pow_le_pow_right₀ hL (by unfold m; omega)) (by positivity) hB0
  have hCd' : Cd*logScale N^k ≤ B*logScale N^m :=
    mul_le_mul (by unfold B; linarith) (pow_le_pow_right₀ hL (by unfold m; omega)) (by positivity) hB0
  have hCs' : Cs ≤ B*logScale N^m :=
    (show Cs ≤ B by unfold B; linarith).trans (le_mul_of_one_le_right hB0 (one_le_pow₀ hL))
  have hz' : Z ∈ G₃ ∩ G₄ := hz 2
  refine ⟨(show Z ∈ G₆ from hz 4), (h₁ Z (hz 0)).trans (mul_le_mul_of_nonneg_right hCs' hp),
    ?_,out_contact_widen Z _ _ hh0.le hCt' (h₃ Z hz'.1),
    out_contact_widen Z _ _ hh0.le hCt' (h₄ Z hz'.2),?_⟩
  · change ((Finset.univ.filter fun i => l < (regGraphGroup
      (S4.flightGraph (50*I.d) (-I.h) I.h Z) i).card).card:ℝ) ≤ _
    convert h₂ Z (hz 1) using 2
    congr 1
  · obtain ⟨D,hD,hT⟩ := h₅ Z (hz 3)
    unfold ContactDBallTest
    rw [pow_zero,mul_one]
    refine ⟨D,hD.trans (mul_le_mul_of_nonneg_right hCd' hp),?_⟩
    intro x v hx hv u hu s hs
    refine (hT x v hx hv u hu s hs).trans ?_
    simp only [pow_zero, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left hCd' (show (0:ℝ) ≤ 2 by norm_num)

end ChaosF.Proofs
