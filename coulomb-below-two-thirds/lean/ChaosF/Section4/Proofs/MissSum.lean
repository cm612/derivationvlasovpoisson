module
public import ChaosF.Section4.Proofs.MissPointwise
public import ChaosF.Section4.Proofs.MissContinuous

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Frozen S4.miss_sum. The constant is uniform over the admissible
regularization profiles, since the far secant is the exact Coulomb one. -/
theorem miss_sum_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (δ : ℝ) (S : Finset (Fin N)), δ ≤ I.d / 8 → I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S → ∀ back,
        ∑ i ∈ S, I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i ≤ C * logScale N ^ m * (I.h * I.P * (charge N / I.d ^ 2 + I.h)) := by
  classical
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨C,hC,hpt⟩ := miss_pointwise
  obtain ⟨N₀,hsmall⟩ := miss_core_small
  let C' := C*(1+|Cl|)^2*(2+Cf)
  refine ⟨C',by unfold C'; positivity,2*ml+1,N₀,?_⟩
  intro E hE hT N hN hN2 I hI ht Z hZ δ S hδ hlist back
  have ht' : I.InTime E.T := hT.symm ▸ ht
  obtain ⟨hh,hh1,hd,hdh,hdD⟩ := miss_step_scales I hN2 hI
  have hed := hsmall N hN hN2 E.β hE.beta I hI
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : 0<E.ε N := Real.rpow_pos_of_pos hn _
  let Λ := Cl*logScale N^ml
  let L := logScale N
  let M := (1+|Cl|)*L^ml
  have hL : 1≤L := by
    unfold L logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h := Real.exp_one_lt_d9
    have hh : (2:ℝ)≤N := by exact_mod_cast hN2
    linarith
  have hL0 : 0≤L := by linarith
  have hM : 1≤M := by
    unfold M
    have h := one_le_pow₀ hL (n:=ml)
    nlinarith [mul_nonneg (abs_nonneg Cl) (show 0≤L^ml by positivity)]
  have hΛM : Λ≤M := mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cl]) (by positivity)
  have ha : I.a∈Icc I.a I.b := ⟨le_rfl,ht.order⟩
  have hΛ : 0<Λ := by
    have hΛ0 : 0≤Λ := (Nat.cast_nonneg _).trans ((hlist.ball I.a ha 0).1)
    by_contra! hnpos
    have hΛzero : Λ=0 := le_antisymm hnpos hΛ0
    have hS : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hhcount : 1≤((S.filter fun k => ‖(Z I.a k).1-(Z I.a i).1‖ ≤ scD N).card:ℝ) := by
        exact_mod_cast (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [sub_self,norm_zero]; unfold scD; positivity⟩⟩)
      have hhball := (hlist.ball I.a ha (Z I.a i).1).1
      change _ ≤ Λ at hhball
      linarith
    have hmiss := hlist.list.missing
    change (Sᶜ.card:ℝ)≤Λ*I.P at hmiss
    rw [hS,hΛzero,zero_mul,Finset.compl_empty,card_univ,Fintype.card_fin] at hmiss
    linarith
  have hP : 0≤I.P := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hlist.list.missing) hΛ
  let K := outForce χ E.ζ (E.ε N) I.d
  let g := fun (i k : Fin N) (u : ℝ) => charge N*‖K ((Z u i).1-(Z u k).1)-K ((I.ref E Z back u i).1-(I.ref E Z back u k).1)‖
  have hK := miss_out_cont χ E.ζ hχ hE.cut (E.ε N) I.d he hd
  have hzc : Continuous Z := continuous_iff_continuousAt.mpr fun u => (hZ.2 u).continuousAt
  have hgi (i k : Fin N) : IntegrableOn (g i k) (Icc I.a I.b) := by
    have hX (i : Fin N) : ContinuousOn (fun u => (Z u i).1) (Icc I.a I.b) :=
      (continuous_fst.comp ((continuous_apply i).comp hzc)).continuousOn
    have hY (i : Fin N) : ContinuousOn (fun u => (I.ref E Z back u i).1) (Icc I.a I.b) :=
      continuous_fst.comp_continuousOn (miss_ref_cont I E Z hE ht' back i)
    exact (continuousOn_const.mul ((hK.comp_continuousOn ((hX i).sub (hX k))).sub
      (hK.comp_continuousOn ((hY i).sub (hY k)))).norm).integrableOn_Icc
  have hsumI : IntegrableOn (fun u => ∑ i∈S,∑ k∈Sᶜ,g i k u) (Icc I.a I.b) :=
    integrable_finsetSum S (fun i _ => integrable_finsetSum Sᶜ (fun k _ => hgi i k))
  have heq : ∑ i∈S,I.miss E Z K back S i = ∫ u in Icc I.a I.b, ∑ i∈S,∑ k∈Sᶜ,g i k u := by
    rw [integral_finsetSum S (fun i _ => integrable_finsetSum Sᶜ (fun k _ => hgi i k))]
    apply sum_congr rfl
    intro i hi
    unfold Step.miss
    rw [erase_eq_of_notMem (by simpa using hi),integral_finsetSum Sᶜ (fun k _ => hgi i k)]
    apply sum_congr rfl
    intro k hk
    rw [intervalIntegral.integral_of_le ht.order,←integral_Icc_eq_integral_Ioc]
  have hpoint (u : ℝ) (hu : u∈Icc I.a I.b) : ∑ i∈S,∑ k∈Sᶜ,g i k u ≤
      C*M^2*L*(2+Cf)*I.P*(charge N/I.d^2+I.h) :=
    hpt χ hχ N hN2 I E Z pad Cf cf hE ht' hZ hh hh1 hd hdh hdD he hed S Λ δ M m₁ hlist hδ hM hΛM hP back u hu
  rw [heq]
  refine (setIntegral_mono_on hsumI (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hpoint).trans ?_
  rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.order),smul_eq_mul]
  have hq : 0 ≤ charge N := by unfold charge; positivity
  calc
    _ ≤ I.h*(C*M^2*L*(2+Cf)*I.P*(charge N/I.d^2+I.h)) := mul_le_mul_of_nonneg_right ht.length (by positivity)
    _ = C'*L^(2*ml+1)*(I.h*I.P*(charge N/I.d^2+I.h)) := by
      unfold C' M
      rw [pow_add,pow_mul,pow_one]
      ring
end ChaosF.Proofs
