module
public import ChaosF.Section4.Proofs.ContactMissSubsetPointwise
public import ChaosF.Section4.Proofs.MissContinuous

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Absolute exterior differences from an arbitrary exceptional source
subset with its own (unscaled) weighted omission budget. -/
theorem contact_miss_subset :
    ∃ C : ℝ,0<C ∧ ∀ (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
      (N : ℕ) (hN : 2≤N) (I : Step N) (E : Env) (Z : ℝ → Config N)
      (pad Cf cf : ℝ) (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
      (hh : 0<I.h) (hh1 : I.h≤1) (hd : 0<I.d) (hdh : I.d≤I.h) (hdD : I.d ≤ scD N)
      (he : 0<E.ε N) (hed : E.ε N≤I.d/16) (S A : Finset (Fin N)) (Λ δ M B : ℝ) (m₁ : ℕ)
      (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8) (hM : 1≤M) (hΛM : Λ≤M) (hB : 0≤B) (hCard : (A.card:ℝ)≤B)
      (hBudget : ∑ j∈A,(1+‖(Z I.a j).2‖+‖(Z I.b j).2‖+I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖)≤B)
      (back : Bool),
        ∑ i∈S,∑ k∈A,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i k≤
        C*M*logScale N*(2+Cf)*B*(I.h*(charge N/I.d^2+I.h)) := by
  obtain ⟨C,hC,hpt⟩ := contact_miss_subset_pointwise
  refine ⟨C,hC,?_⟩
  intro χ hχ N hN I E Z pad Cf cf hE ht hZ hh hh1 hd hdh hdD he hed S A Λ δ M B m₁ hlist hδ hM hΛM hB hCard hBudget back
  let K := outForce χ E.ζ (E.ε N) I.d
  let g := fun (i k : Fin N) (u : ℝ)=>charge N*‖K ((Z u i).1-(Z u k).1)-K ((I.ref E Z back u i).1-(I.ref E Z back u k).1)‖
  have hK := miss_out_cont χ E.ζ hχ hE.cut (E.ε N) I.d he hd
  have hzc : Continuous Z := continuous_iff_continuousAt.mpr fun u=>(hZ.2 u).continuousAt
  have hgi (i k : Fin N) : IntegrableOn (g i k) (Icc I.a I.b) := by
    have hX (i : Fin N) : ContinuousOn (fun u=>(Z u i).1) (Icc I.a I.b) :=
      (continuous_fst.comp ((continuous_apply i).comp hzc)).continuousOn
    have hY (i : Fin N) : ContinuousOn (fun u=>(I.ref E Z back u i).1) (Icc I.a I.b) :=
      continuous_fst.comp_continuousOn (miss_ref_cont I E Z hE ht back i)
    exact (continuousOn_const.mul ((hK.comp_continuousOn ((hX i).sub (hX k))).sub
      (hK.comp_continuousOn ((hY i).sub (hY k)))).norm).integrableOn_Icc
  have hsumI : IntegrableOn (fun u=>∑ i∈S,∑ k∈A,g i k u) (Icc I.a I.b) :=
    integrable_finsetSum S (fun i _=>integrable_finsetSum A (fun k _=>hgi i k))
  have heq : ∑ i∈S,∑ k∈A,I.fdiff E Z K back i k=∫ u in Icc I.a I.b,∑ i∈S,∑ k∈A,g i k u := by
    rw [integral_finsetSum S (fun i _=>integrable_finsetSum A (fun k _=>hgi i k))]
    apply sum_congr rfl
    intro i hi
    rw [integral_finsetSum A (fun k _=>hgi i k)]
    apply sum_congr rfl
    intro k hk
    unfold Step.fdiff
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
  have hpoint (u : ℝ) (hu : u∈Icc I.a I.b) : ∑ i∈S,∑ k∈A,g i k u≤C*M*logScale N*(2+Cf)*B*(charge N/I.d^2+I.h) :=
    hpt χ hχ N hN I E Z pad Cf cf hE ht hZ hh hh1 hd hdh hdD he hed S Λ δ M m₁ hlist hδ hM hΛM A B hB hCard hBudget back u hu
  rw [heq]
  refine (setIntegral_mono_on hsumI (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpoint).trans ?_
  rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.order),smul_eq_mul]
  have hq : 0≤charge N := by unfold charge; positivity
  have hCf := hE.data.C_pos
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hL : 0≤logScale N := by unfold logScale RepulsiveChaos.logScale; exact Real.log_nonneg (by linarith)
  exact (mul_le_mul_of_nonneg_right ht.length (show 0≤C*M*logScale N*(2+Cf)*B*(charge N/I.d^2+I.h) by positivity)).trans_eq (by ring)
end ChaosF.Proofs
