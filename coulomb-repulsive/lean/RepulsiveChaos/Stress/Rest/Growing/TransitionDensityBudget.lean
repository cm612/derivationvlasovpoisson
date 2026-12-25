module
public import RepulsiveChaos.Stress.Rest.Growing.TransitionDerivative

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord StressRest

theorem pair_constants_sum_le {n k : ℕ} (h : n ≤ k) {A : ℝ} (hA : 0 ≤ A) :
    (∑ i : Fin n, ∑ _j ∈ Finset.Ioi i,A) ≤ (k:ℝ)^2*A := by
  have hcard (i : Fin n) : (∑ _j ∈ Finset.Ioi i,A) ≤ (k:ℝ)*A := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (Finset.card_le_univ (Finset.Ioi i)).trans (by simpa using h)) hA
  calc
    _ ≤ ∑ _i : Fin n,(k:ℝ)*A := Finset.sum_le_sum (fun i _ => hcard i)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hnk : (n:ℝ) ≤ k := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right hnk (show 0 ≤ (k:ℝ)*A by positivity)]

/-- The common density has exactly the three desired cost terms: free time,
weighted acceleration, and transverse work. -/
theorem growingTransitionDensity_budget {Cψ : ℝ} (hCψ : 0 ≤ Cψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {Cs : ℝ}, 0 ≤ Cs →
      p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,growingTransitionDensity p a Cs Cψ i j t) ≤
        C*Cs*(p.lam*(p.k:ℝ)^2 + budgetT p a p.T+budgetW p a p.T+
          p.lam*(budgetB p a p.T+p.k*budgetE a p.T)) := by
  obtain ⟨Cc,hCc,hchord⟩ := stress_chord_bound
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  refine ⟨33*ProfileFamily.Cg+(Cψ+1)*Cc,by positivity,?_⟩
  intro n p a ha Cs hCs
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hT1 : 0 < 1+p.T := by linarith
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT,le_rfl⟩
  obtain ⟨hW,hTr,hB,hE⟩ := (budgets_continuous_nonneg p a ha).2.2.2.1 p.T hTmem
  let A := fun (i j : Fin n) t => stressMu (relR a t i j)*(‖dimAccel p a t i‖+‖dimAccel p a t j‖)
  let Q := fun (i j : Fin n) t => dimForce p (relR a t i j)*stressPsi (relV a t i j)*‖perpV a t i j‖
  have hAi (i j : Fin n) (hj : j ∈ Finset.Ioi i) : IntegrableOn (A i j) (Icc 0 p.T) :=
    pair_acc_integrableOn a ha (Finset.mem_Ioi.1 hj).ne
  have hQi (i j : Fin n) (hj : j ∈ Finset.Ioi i) : IntegrableOn (Q i j) (Icc 0 p.T) :=
    pair_trans_integrableOn a ha (Finset.mem_Ioi.1 hj).ne
  have heq (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
      (∫ t in Icc 0 p.T,growingTransitionDensity p a Cs Cψ i j t) =
      p.T*(Cs/(1+p.T))+((Cψ+1)*Cs)*(∫ t in Icc 0 p.T,A i j t)+
        (32*ProfileFamily.Cg*Cs/p.lam)*(∫ t in Icc 0 p.T,Q i j t) := by
    unfold growingTransitionDensity
    change (∫ t in Icc 0 p.T,Cs/(1+p.T)+((Cψ+1)*Cs)*A i j t+(32*ProfileFamily.Cg*Cs/p.lam)*Q i j t) = _
    have h0 : IntegrableOn (fun _ : ℝ => Cs/(1+p.T)) (Icc 0 p.T) :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    have h1 := (hAi i j hj).const_mul ((Cψ+1)*Cs)
    have h2 := (hQi i j hj).const_mul (32*ProfileFamily.Cg*Cs/p.lam)
    have h01 : IntegrableOn (fun t => Cs/(1+p.T)+((Cψ+1)*Cs)*A i j t) (Icc 0 p.T) :=
      h0.add h1
    rw [integral_add h01 h2,integral_add h0 h1,integral_const_mul,integral_const_mul,
      setIntegral_const,smul_eq_mul]
    simp [Real.volume_real_Icc_of_le hT]
  have hsumA : (∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,A i j t) =
      ∫ t in Icc 0 p.T,∑ i,∑ j ∈ Finset.Ioi i,A i j t := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hAi i j hj))]
    exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (hAi i)).symm)
  have hsumQ : (∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,Q i j t) =
      ∫ t in Icc 0 p.T,∑ i,∑ j ∈ Finset.Ioi i,Q i j t := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hQi i j hj))]
    exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (hQi i)).symm)
  have hAbd : (∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,A i j t) ≤
      Cc*(budgetB p a p.T+p.k*budgetE a p.T) := by
    rw [hsumA]
    have hcv : FrameTests.Valid (⟨∅,fun _ _ => (0:ℝ)⟩ : FrameTests 0) := fun b hb => by simp at hb
    have h := (hchord (d:=0) p a ha ⟨fun x => x.elim0,by intro x; exact x.elim0⟩ 1 p.T
      (pressure_speed_one p ha.valid) hTmem _ hcv).1
    simpa [A,one_mul,div_one,scaledR,scaledAccel,one_pow,inv_one,one_smul] using h
  have hQbd : (∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,Q i j t) ≤
      budgetT p a p.T+budgetW p a p.T := by
    rw [hsumQ]
    exact transverse_budget p a ha
  have h0bd : p.T*(Cs/(1+p.T)) ≤ Cs := by
    rw [← mul_div_assoc,div_le_iff₀ hT1]
    nlinarith
  have h0sum : (∑ i : Fin n,∑ _j ∈ Finset.Ioi i,p.T*(Cs/(1+p.T))) ≤ (p.k:ℝ)^2*Cs :=
    (pair_constants_sum_le ha.count (by positivity)).trans (mul_le_mul_of_nonneg_left h0bd (sq_nonneg _))
  have hs : (∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,growingTransitionDensity p a Cs Cψ i j t) ≤
      (p.k:ℝ)^2*Cs + ((Cψ+1)*Cs)*(Cc*(budgetB p a p.T+p.k*budgetE a p.T)) +
      (32*ProfileFamily.Cg*Cs/p.lam)*(budgetT p a p.T+budgetW p a p.T) := by
    calc
      _ = ∑ i,∑ j ∈ Finset.Ioi i,(p.T*(Cs/(1+p.T))+((Cψ+1)*Cs)*(∫ t in Icc 0 p.T,A i j t)+
          (32*ProfileFamily.Cg*Cs/p.lam)*(∫ t in Icc 0 p.T,Q i j t)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (heq i))
      _ = (∑ i : Fin n,∑ _j ∈ Finset.Ioi i,p.T*(Cs/(1+p.T))) +
          ((Cψ+1)*Cs)*(∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,A i j t) +
          (32*ProfileFamily.Cg*Cs/p.lam)*(∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 p.T,Q i j t) := by
        simp only [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := add_le_add (add_le_add h0sum (mul_le_mul_of_nonneg_left hAbd (by positivity)))
        (mul_le_mul_of_nonneg_left hQbd (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hs hlam.le
  have hrewrite : p.lam*((32*ProfileFamily.Cg*Cs/p.lam)*(budgetT p a p.T+budgetW p a p.T)) =
      32*ProfileFamily.Cg*Cs*(budgetT p a p.T+budgetW p a p.T) := by field_simp
  rw [mul_add,mul_add,hrewrite] at hmul
  refine hmul.trans ?_
  have hM : 0 ≤ budgetB p a p.T+p.k*budgetE a p.T := by positivity
  let L := p.lam*(p.k:ℝ)^2
  let U := budgetT p a p.T+budgetW p a p.T
  let V := p.lam*(budgetB p a p.T+p.k*budgetE a p.T)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hU : 0 ≤ U := add_nonneg hTr hW
  have hV : 0 ≤ V := mul_nonneg hlam.le hM
  change p.lam*((p.k:ℝ)^2*Cs) + p.lam*(((Cψ+1)*Cs)*(Cc*(budgetB p a p.T+p.k*budgetE a p.T))) +
    32*ProfileFamily.Cg*Cs*U ≤ _
  calc
    _ = Cs*(L+((Cψ+1)*Cc)*V+32*ProfileFamily.Cg*U) := by unfold L V; ring
    _ ≤ Cs*((33*ProfileFamily.Cg+(Cψ+1)*Cc)*(L+U+V)) := by
      apply mul_le_mul_of_nonneg_left _ hCs
      nlinarith [mul_nonneg (sub_nonneg.2 hCg1) hL, mul_nonneg (sub_nonneg.2 hCg1) hU, mul_nonneg (sub_nonneg.2 hCg1) hV, mul_nonneg (mul_nonneg (by linarith : 0 ≤ Cψ+1) hCc.le) hL,
        mul_nonneg (mul_nonneg (by linarith : 0 ≤ Cψ+1) hCc.le) hU]
    _ = _ := by unfold L U V; ring

end RepulsiveChaos
