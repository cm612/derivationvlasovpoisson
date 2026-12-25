module
public import RepulsiveChaos.Stress.Pressure.BudgetTScalars

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureTransverseRadius (q : Bool × ℕ) : ℝ :=
  if q.1 then 2^(q.2+1) else ((2:ℝ)^q.2)⁻¹

theorem pressure_transverseRadius_pos (q : Bool × ℕ) : 0 < pressureTransverseRadius q := by
  unfold pressureTransverseRadius
  split <;> positivity

theorem pressure_transverseRadius_select (r : ℝ) (hr : 0 < r) :
    ∃ q : Bool × ℕ, pressureTransverseRadius q/2 < r ∧ r ≤ pressureTransverseRadius q := by
  by_cases h : r ≤ 1
  · obtain ⟨j,hj,hj'⟩ := pressure_invDyadic_select r hr h
    exact ⟨(false,j),by simpa [pressureTransverseRadius] using hj,by simpa [pressureTransverseRadius] using hj'⟩
  · obtain ⟨m,hm⟩ := pressure_dyadic_cap r
    obtain ⟨j,_,hj,hj'⟩ := pressure_dyadic_select m r (lt_of_not_ge h) hm
    refine ⟨(true,j),?_,by simpa [pressureTransverseRadius] using hj'⟩
    simp [pressureTransverseRadius,pow_succ]
    linarith

theorem pressure_transverseRadius_geo (p : StressParams) (hp : p.Valid) (q : Bool × ℕ) :
    Real.sqrt (pressureTransverseRadius q*dimForce p (pressureTransverseRadius q)) ≤
      Real.sqrt (ProfileFamily.Cg*p.lam)*(3/4:ℝ)^q.2 := by
  rcases q with ⟨b,j⟩
  cases b
  · simpa [pressureTransverseRadius] using pressure_sqrt_stress_small p hp j
  · simpa [pressureTransverseRadius] using pressure_sqrt_stress_large p hp j

noncomputable def pressureTransverseCoeff (p : StressParams) (u : ℝ) : ℝ :=
  3*ProfileFamily.Cg*Real.sqrt (dimForce p u/u)

theorem pressure_budgetT_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (t : ℝ) (ht : t ∈ Icc 0 p.T) :
    ENNReal.ofReal (∑ i, ∑ j ∈ Finset.Ioi i,
      if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j)*‖perpV a t i j‖ else 0) ≤
      ∑' q : Bool × ℕ, ENNReal.ofReal (pressureTransverseCoeff p (pressureTransverseRadius q)*
        (∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a (pressureTransverseRadius q) t i j)) := by
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  let W (ij : Fin n × Fin n) := ENNReal.ofReal
    (if ij.1 < ij.2 ∧ ‖relV a t ij.1 ij.2‖ ≤ 1 then
      dimForce p (relR a t ij.1 ij.2)*‖perpV a t ij.1 ij.2‖ else 0)
  let F (q : Bool × ℕ) (ij : Fin n × Fin n) := ENNReal.ofReal
    (if ij.1 < ij.2 then pressureTransverseCoeff p (pressureTransverseRadius q)*
      pressureTransverseShell p a (pressureTransverseRadius q) t ij.1 ij.2 else 0)
  have hsel (ij : Fin n × Fin n) : ∃ q, W ij ≤ F q ij := by
    by_cases h : ij.1 < ij.2 ∧ ‖relV a t ij.1 ij.2‖ ≤ 1
    · obtain ⟨q,hq,hq'⟩ := pressure_transverseRadius_select _ (ha.distinct t ht _ _ h.1.ne)
      refine ⟨q,?_⟩
      dsimp [W,F]
      rw [if_pos h,if_pos h.1,pressureTransverseShell,if_pos ⟨hq,hq',h.2⟩,
        pressure_scaledPerp_one]
      have hh := pressure_force_transverse_ratio p ha.valid _ _ (pressure_transverseRadius_pos q) hq hq'
      have he : scaledStress p a 1 t ij.1 ij.2 = dimStress p (relR a t ij.1 ij.2) := by
        simp [scaledStress,scaledForce,scaledR,dimStress]
      rw [he]
      unfold pressureTransverseCoeff
      exact ENNReal.ofReal_le_ofReal (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith [hh] : dimForce p (relR a t ij.1 ij.2) ≤ 3*ProfileFamily.Cg*√(dimForce p (pressureTransverseRadius q) / pressureTransverseRadius q) *
      √(dimStress p (relR a t ij.1 ij.2))) (norm_nonneg _))
    · exact ⟨(false,0),by simp [W,h]⟩
  have hh := pressure_select_sum W F hsel
  have hsumW : (∑ ij, W ij) = ENNReal.ofReal (∑ i, ∑ j ∈ Finset.Ioi i,
      if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j)*‖perpV a t i j‖ else 0) := by
    rw [Fintype.sum_prod_type,ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by
      split <;> first | exact mul_nonneg (pressure_dimForce_nonneg p ha.valid _ (norm_nonneg _)) (norm_nonneg _) | norm_num)]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
      split <;> first | exact mul_nonneg (pressure_dimForce_nonneg p ha.valid _ (norm_nonneg _)) (norm_nonneg _) | norm_num),
      show Finset.Ioi i = Finset.univ.filter (fun j => i < j) from by ext j; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [W,hij]
  rw [hsumW] at hh
  refine hh.trans ?_
  apply ENNReal.tsum_le_tsum
  intro q
  have hcoeff : 0 ≤ pressureTransverseCoeff p (pressureTransverseRadius q) := by unfold pressureTransverseCoeff; positivity
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hcoeff
    (Finset.sum_nonneg fun j _ => pressure_transverseShell_nonneg p a _ t i j)),Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hcoeff
    (pressure_transverseShell_nonneg p a _ t i j)),
    show Finset.Ioi i = Finset.univ.filter (fun j => i < j) from by ext j; simp,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i < j <;> simp [F,hij]

theorem pressure_budgetT_of_shell {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (K : ℝ) (hK : 0 ≤ K)
    (hShell : ∀ u > 0,
      IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a u t i j) (Icc 0 s) ∧
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a u t i j) ≤ K*u) :
    budgetT p a s ≤ 24*K*ProfileFamily.Cg*Real.sqrt (ProfileFamily.Cg*p.lam) := by
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  let f (t : ℝ) := ∑ i, ∑ j ∈ Finset.Ioi i,
      if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j)*‖perpV a t i j‖ else 0
  let g (q : Bool × ℕ) (t : ℝ) := pressureTransverseCoeff p (pressureTransverseRadius q)*
      (∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a (pressureTransverseRadius q) t i j)
  have hg0 (q : Bool × ℕ) (t : ℝ) : 0 ≤ g q t := by
    unfold g pressureTransverseCoeff
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      pressure_transverseShell_nonneg p a _ t i j)
  have hgi (q : Bool × ℕ) : IntegrableOn (g q) (Icc 0 s) :=
    ((hShell _ (pressure_transverseRadius_pos q)).1).const_mul _
  have hg (q : Bool × ℕ) :
      (∫⁻ t in Icc 0 s, ENNReal.ofReal (g q t)) ≤
        ENNReal.ofReal (3*ProfileFamily.Cg*K*Real.sqrt (ProfileFamily.Cg*p.lam)*(3/4:ℝ)^q.2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi q) (Filter.Eventually.of_forall (hg0 q))]
    apply ENNReal.ofReal_le_ofReal
    unfold g
    rw [integral_const_mul]
    have hco : 0 ≤ pressureTransverseCoeff p (pressureTransverseRadius q) := by unfold pressureTransverseCoeff; positivity
    calc
      _ ≤ pressureTransverseCoeff p (pressureTransverseRadius q)*(K*pressureTransverseRadius q) :=
        mul_le_mul_of_nonneg_left (hShell _ (pressure_transverseRadius_pos q)).2 hco
      _ = 3*ProfileFamily.Cg*K*Real.sqrt (pressureTransverseRadius q*dimForce p (pressureTransverseRadius q)) := by
        unfold pressureTransverseCoeff
        rw [show 3*ProfileFamily.Cg*Real.sqrt (dimForce p (pressureTransverseRadius q)/pressureTransverseRadius q)*
          (K*pressureTransverseRadius q) = 3*ProfileFamily.Cg*K*(Real.sqrt (dimForce p (pressureTransverseRadius q)/pressureTransverseRadius q)*pressureTransverseRadius q) by ring,
          pressure_sqrt_stress_identity p ha.valid _ (pressure_transverseRadius_pos q)]
      _ ≤ _ := by
        rw [mul_assoc (3*ProfileFamily.Cg*K)]
        exact mul_le_mul_of_nonneg_left (pressure_transverseRadius_geo p ha.valid q) (by positivity)
  unfold budgetT
  change (∫ t in Icc 0 s, f t) ≤ _
  by_cases hI : IntegrableOn f (Icc 0 s)
  · have hf0 (t : ℝ) : 0 ≤ f t := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split
      · exact mul_nonneg (pressure_dimForce_nonneg p ha.valid _ (norm_nonneg _)) (norm_nonneg _)
      · norm_num
    have hh : (∫⁻ t in Icc 0 s, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal (24*K*ProfileFamily.Cg*Real.sqrt (ProfileFamily.Cg*p.lam)) := by
      calc
        _ ≤ ∫⁻ t in Icc 0 s, ∑' q : Bool × ℕ, ENNReal.ofReal (g q t) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
          exact pressure_budgetT_pointwise p a ha t ⟨ht.1,ht.2.trans hs.2⟩
        _ = ∑' q : Bool × ℕ, ∫⁻ t in Icc 0 s, ENNReal.ofReal (g q t) :=
          lintegral_tsum fun q => (hgi q).aemeasurable.ennreal_ofReal
        _ ≤ ∑' q : Bool × ℕ, ENNReal.ofReal (3*ProfileFamily.Cg*K*Real.sqrt (ProfileFamily.Cg*p.lam)*(3/4:ℝ)^q.2) := ENNReal.tsum_le_tsum hg
        _ = _ := by
          rw [ENNReal.tsum_prod (f:=fun (_ : Bool) (j : ℕ) => ENNReal.ofReal (3*ProfileFamily.Cg*K*Real.sqrt (ProfileFamily.Cg*p.lam)*(3/4:ℝ)^j)),
            tsum_fintype]
          have he : (∑' j : ℕ, ENNReal.ofReal (3*ProfileFamily.Cg*K*Real.sqrt (ProfileFamily.Cg*p.lam)*(3/4:ℝ)^j)) =
              ENNReal.ofReal (12*ProfileFamily.Cg*K*Real.sqrt (ProfileFamily.Cg*p.lam)) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
              ((summable_geometric_of_norm_lt_one (by norm_num : ‖(3/4:ℝ)‖ < 1)).mul_left _),tsum_mul_left,
              tsum_geometric_of_norm_lt_one (by norm_num : ‖(3/4:ℝ)‖ < 1)]
            congr 1
            ring
          simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
          congr 1
          ring
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hf0)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  · rw [integral_undef hI]
    positivity

theorem pressure_budgetT_of_cube {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ u > 0, ∀ k : Fin 3, ∀ offset : Pos,
      (∫⁻ τ in Icc 0 s, ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) 1 τ b
        (cubeLabels a 1 τ (4*u) offset b Q)).det^(1/(2:ℝ)))) ≤
      ENNReal.ofReal (C*(4*u)*(stressJReal p a s)^(3/2:ℝ))) :
    budgetT p a s ≤ 3456*C*ProfileFamily.Cg*Real.sqrt (ProfileFamily.Cg*p.lam)*(stressJReal p a s)^(3/2:ℝ) := by
  have hJ : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have h := pressure_budgetT_of_shell p a ha s hs (144*C*(stressJReal p a s)^(3/2:ℝ))
    (by positivity) (fun u hu => by
      obtain ⟨hi,hh⟩ := pressure_transverseShell_bound p a ha s hs u hu C hC (hCube u hu)
      exact ⟨hi,hh.trans_eq (by ring)⟩)
  exact h.trans_eq (by ring)

end RepulsiveChaos
