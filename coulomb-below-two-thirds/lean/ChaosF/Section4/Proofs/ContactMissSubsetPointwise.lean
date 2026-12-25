module
public import ChaosF.Section4.Proofs.MissColumn
public import ChaosF.Section4.Proofs.ContactOmittedMove

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_miss_subset_pointwise :
    ∃ C : ℝ, 0<C ∧ ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
      (N : ℕ) (hN : 2≤N) (I : Step N) (E : Env) (Z : ℝ → Config N)
      (pad Cf cf : ℝ) (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
      (hh : 0<I.h) (hh1 : I.h≤1) (hd : 0<I.d) (hdh : I.d≤I.h) (hdD : I.d ≤ scD N)
      (he : 0<E.ε N) (hed : E.ε N≤I.d/16) (S : Finset (Fin N)) (Λ δ M : ℝ) (m₁ : ℕ)
      (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8) (hM : 1≤M) (hΛM : Λ≤M) (A : Finset (Fin N)) (B : ℝ) (hB : 0≤B) (hCard : (A.card:ℝ)≤B)
      (hBudget : ∑ j∈A,(1+‖(Z I.a j).2‖+‖(Z I.b j).2‖+I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖)≤B)
      (back : Bool) (u : ℝ) (hu : u∈Icc I.a I.b),
      ∑ i∈S, ∑ k∈A, charge N*‖outForce χ E.ζ (E.ε N) I.d ((Z u i).1-(Z u k).1)-
        outForce χ E.ζ (E.ε N) I.d ((I.ref E Z back u i).1-(I.ref E Z back u k).1)‖ ≤
        C*M*logScale N*(2+Cf)*B*(charge N/I.d^2+I.h) := by
  obtain ⟨C,hC,hcol⟩ := miss_column
  refine ⟨C,hC,?_⟩
  intro χ hχ N hN I E Z pad Cf cf hE ht hZ hh hh1 hd hdh hdD he hed S Λ δ M m₁ hlist hδ hM hΛM A B hB hCard hBudget back u hu
  let D := scD N
  let X := fun i => (Z u i).1
  let Y := fun i => (I.ref E Z back u i).1
  let δ' := max δ 0
  let q := charge N
  let K := outForce χ E.ζ (E.ε N) I.d
  let L := logScale N
  have hCf := hE.data.C_pos
  have hq : 0≤q := by unfold q charge; positivity
  have hN1 : 1≤N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : 1≤L := by
    unfold L logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h := Real.exp_one_lt_d9
    have hh : (2:ℝ)≤N := by exact_mod_cast hN
    linarith
  have hL0 : 0≤L := by linarith
  have hδ' : δ'≤I.h := max_le (by linarith) hh.le
  have hqD : q/D^3=1 := by
    unfold D scD q charge
    rw [←Real.rpow_mul_natCast hn.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact div_self (inv_ne_zero hn.ne')
  have hcol' (k : Fin N) : ∑ i∈S,q*‖K (X i-X k)-K (Y i-Y k)‖ ≤
      C*M*(q/I.d^2+L*(δ'+‖X k-Y k‖)) := by
    have hh' := hcol χ E.ζ hχ hE.cut N hN1 X Y S (X k) (Y k) (E.ε N) I.d D M δ' q
      he hed hd hdD hM (le_max_right _ _) hq
      (fun i hi => (hlist.error i hi u hu back).trans (le_max_left _ _))
      (fun x => ((hlist.ball u hu x).1).trans hΛM)
      (fun x => ((hlist.ball u hu x).2 back).trans hΛM)
    have heq : q*Real.log (2*N)/D^3=L := by
      rw [show q*Real.log (2*N)/D^3=q/D^3*Real.log (2*N) by ring,hqD,one_mul]
      rfl
    rw [heq] at hh'
    exact hh'
  have hmiss : (A.card:ℝ)≤B := hCard
  have hmove : ∑ k∈A, ‖X k-Y k‖≤ (1+Cf)*I.h*B :=
    contact_omitted_move_subset I E Z hE ht hZ hh hh1 A B hBudget back u hu
  change ∑ i∈S,∑ k∈A,q*‖K (X i-X k)-K (Y i-Y k)‖≤_
  rw [sum_comm]
  calc
    _ ≤ ∑ k∈A,C*M*(q/I.d^2+L*(δ'+‖X k-Y k‖)) := sum_le_sum fun k _ => hcol' k
    _ = C*M*((A.card:ℝ)*(q/I.d^2)+L*((A.card:ℝ)*δ'+∑ k∈A,‖X k-Y k‖)) := by
      simp only [←mul_sum,sum_add_distrib, sum_const,nsmul_eq_mul]
    _ ≤ C*M*(B*(q/I.d^2)+L*(B*I.h+(1+Cf)*I.h*B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add (mul_le_mul_of_nonneg_right hmiss (by positivity))
      apply mul_le_mul_of_nonneg_left _ hL0
      exact add_le_add (mul_le_mul hmiss hδ' (le_max_right _ _) (by positivity)) hmove
    _ = C*M*B*((q/I.d^2)+L*(2+Cf)*I.h) := by ring
    _ ≤ C*M*B*(L*(2+Cf)*(q/I.d^2+I.h)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh' : 1 ≤ L*(2+Cf) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh' (show 0≤q/I.d^2 by positivity)]
    _ = _ := by ring
end ChaosF.Proofs
