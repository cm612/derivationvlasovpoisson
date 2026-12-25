module
public import RepulsiveChaos.Stress.Rest.UniformBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Prefix excursion budget is monotone, with no boundedness assumption. -/
theorem excursionBudget_mono {n : ℕ} (p : StressParams) (a : StressPaths n) {s t : ℝ} (hst : s ≤ t) :
    excursionBudget p a s ≤ excursionBudget p a t := by
  unfold excursionBudget
  apply sSup_le
  rintro M ⟨d,hd,P,H,c,hH,hc,rfl⟩
  have hH0 : 0 < H := by obtain ⟨_,_,h1,_⟩ := hH; linarith
  calc
    _ ≤ ∫⁻ rho in Icc (1/2:ℝ) 1, levelBudget p a P H t rho c (fun _ _ _ => True) :=
      lintegral_mono fun _ => levelBudget_mono p a hH0 hst P c _
    _ ≤ _ := by
      apply le_sSup
      exact ⟨d,hd,P,H,c,hH,hc,rfl⟩

/-- A10, first in ENNReal: take the supremum of the per-test increment,
using the same test at the smaller time. -/
theorem excursionBudget_increment_ennreal {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {C : ℝ} (hC : 0 ≤ C) (hcost : RestCostBound C)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ p.T) :
    excursionBudget p a t ≤ excursionBudget p a s +
      ENNReal.ofReal (C*p.lam*∫ u in Ioc s t, ∑ i,∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) := by
  change sSup _ ≤ _
  apply sSup_le
  rintro M ⟨d,hd,P,H,c,hH,hc,rfl⟩
  have hcost' (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) :=
    hcost p a ha P H t 1 hH c hc i j e hij
  refine (levelBudget_increment_of_cost p a ha hH hs hst ht P c hc hC hcost').trans ?_
  apply add_le_add _ le_rfl
  unfold excursionBudget
  apply le_sSup
  exact ⟨d,hd,P,H,c,hH,hc,rfl⟩

/-- A10 in the real-valued form; the existing count and cost inputs ensure
that both bounded ENNReal suprema have finite real values. -/
theorem excursionBudget_increment_of_bounds {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {C : ℝ} (hC : 0 ≤ C) (hcost : RestCostBound C) (hcount : RestCountBound)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ p.T) :
    excursionBudget p a s ≤ excursionBudget p a t ∧
    (excursionBudget p a t).toReal - (excursionBudget p a s).toReal ≤
      C * p.lam * (∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) := by
  refine ⟨excursionBudget_mono p a hst,?_⟩
  have hsT : s ∈ Icc 0 p.T := ⟨hs,hst.trans ht⟩
  have htT : t ∈ Icc 0 p.T := ⟨hs.trans hst,ht⟩
  have hsfin : excursionBudget p a s ≠ ⊤ :=
    lt_top_iff_ne_top.mp ((excursionBudget_uniform_of_count p a ha hC hcost hcount hsT).trans_lt ENNReal.ofReal_lt_top)
  have hlam := ha.valid.2.2.2.2.2.2.2.1.le
  let R := C*p.lam*(∫ u in Ioc s t,∑ i,∑ j ∈ Finset.Ioi i, ‖relV a u i j‖)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg hC hlam)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsfin,ENNReal.ofReal_ne_top⟩)
    (excursionBudget_increment_ennreal p a ha hC hcost hs hst ht)
  change (excursionBudget p a t).toReal ≤ (excursionBudget p a s + ENNReal.ofReal R).toReal at h
  rw [ENNReal.toReal_add hsfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hR] at h
  exact sub_le_iff_le_add.mpr (by linarith only [h])

/-- Polynomial cap for all pair relative velocities on the physical interval. -/
theorem pairVelocity_sum_cap {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {u : ℝ} (hu : u ∈ Icc 0 p.T) :
    (∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) ≤ 2*(n:ℝ)^2*(p.N:ℝ)^p.D := by
  let M := 2*(p.N:ℝ)^p.D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT0 := ha.valid.2.2.1
  have hv (i j : Fin n) : ‖a.v u i‖ ≤ (p.N:ℝ)^p.D := by
    have h := ha.polyBound u hu i j
    have hr : 0 ≤ relR a u i j := norm_nonneg _
    have hk : 0 ≤ (p.k:ℝ) := by positivity
    linarith
  have hpair (i j : Fin n) : ‖relV a u i j‖ ≤ M := by
    unfold relV M
    exact (norm_sub_le _ _).trans (by linarith [hv i j,hv j i])
  have hrow (i : Fin n) : (∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) ≤ (n:ℝ)*M := by
    calc
      _ ≤ ∑ _j ∈ Finset.Ioi i,M := Finset.sum_le_sum fun j _ => hpair i j
      _ = ((Finset.Ioi i).card:ℝ)*M := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Finset.Ioi i).card ≤ n by simpa using Finset.card_le_univ (Finset.Ioi i))) hM
  calc
    _ ≤ ∑ _i : Fin n, (n:ℝ)*M := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by simp [nsmul_eq_mul,M]; ring

theorem pairVelocity_integral_cap {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ p.T) :
    (∫ u in Ioc s t, ∑ i,∑ j ∈ Finset.Ioi i, ‖relV a u i j‖) ≤
      (t-s)*(2*(n:ℝ)^2*(p.N:ℝ)^p.D) := by
  let M := 2*(n:ℝ)^2*(p.N:ℝ)^p.D
  let F := fun u => ∑ i : Fin n,∑ j ∈ Finset.Ioi i, ‖relV a u i j‖
  have hF : ContinuousOn F (Icc 0 p.T) :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((ha.continuous_v i).sub (ha.continuous_v j)).norm)
  have hsub : Ioc s t ⊆ Icc 0 p.T := fun u hu => ⟨hs.trans hu.1.le,hu.2.trans ht⟩
  have hI := (hF.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set hsub
  have hM : IntegrableOn (fun _ : ℝ => M) (Ioc s t) volume :=
    integrableOn_const (by simp [Real.volume_Ioc])
  calc
    _ ≤ ∫ _u in Ioc s t, M := by
      refine integral_mono_ae hI hM ?_
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
      exact pairVelocity_sum_cap p a ha (hsub hu)
    _ = _ := by
      rw [integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hst),smul_eq_mul]

/-- Excursion budget is a Lipschitz function of the physical prefix length.
The Lipschitz constant here may depend on system size; the sharper A10
modulus has the required universal excursion-cost coefficient. -/
theorem excursionBudget_continuous_of_bounds {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {C : ℝ} (hC : 0 ≤ C) (hcost : RestCostBound C) (hcount : RestCountBound) :
    ContinuousOn (fun s => (excursionBudget p a s).toReal) (Icc 0 p.T) := by
  have hlam := ha.valid.2.2.2.2.2.2.2.1.le
  let L : NNReal := ⟨C*p.lam*(2*(n:ℝ)^2*(p.N:ℝ)^p.D),by positivity⟩
  have hinc (s t : ℝ) (hs : s ∈ Icc 0 p.T) (ht : t ∈ Icc 0 p.T) (hst : s ≤ t) :
      (excursionBudget p a t).toReal - (excursionBudget p a s).toReal ≤ (L:ℝ)*(t-s) := by
    have h := (excursionBudget_increment_of_bounds p a ha hC hcost hcount hs.1 hst ht.2).2
    refine h.trans ?_
    calc
      _ ≤ C*p.lam*((t-s)*(2*(n:ℝ)^2*(p.N:ℝ)^p.D)) :=
        mul_le_mul_of_nonneg_left (pairVelocity_integral_cap p a ha hs.1 hst ht.2) (mul_nonneg hC hlam)
      _ = _ := by change _ = (C*p.lam*(2*(n:ℝ)^2*(p.N:ℝ)^p.D))*(t-s); ring
  have hmono (s t : ℝ) (hs : s ∈ Icc 0 p.T) (ht : t ∈ Icc 0 p.T) (hst : s ≤ t) :
      (excursionBudget p a s).toReal ≤ (excursionBudget p a t).toReal := by
    have htfin := (excursionBudget_uniform_of_count p a ha hC hcost hcount ht).trans_lt ENNReal.ofReal_lt_top
    exact ENNReal.toReal_mono htfin.ne (excursionBudget_mono p a hst)
  apply LipschitzOnWith.continuousOn (K:=L)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono x y hx hy hxy)),abs_of_nonpos (sub_nonpos.mpr hxy)]
    simpa only [neg_sub] using hinc x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono y x hy hx hyx)),abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hinc y x hy hx hyx

/-- A14 reduction. All D2 conclusions follow from the two uniform counting
inputs, with no dependence on any of the pressure or chord statements. -/
theorem excursion_budget_facts_of_bounds {C : ℝ} (hC : 0 < C)
    (hcost : RestCostBound C) (hcount : RestCountBound) :
    ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      (∀ s ∈ Icc 0 p.T, excursionBudget p a s < ⊤) ∧
      (∀ d : ℕ, d=1 ∨ d=2 → ∀ (P : CoordinateProj d) H s,
        speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d, c.Valid →
        AEMeasurable (fun rho => levelBudget p a P H s rho c (fun _ _ _ => True))
          (volume.restrict (Icc (1/2:ℝ) 1)) ∧
        ∀ rho ∈ Icc (1/2:ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True) < ⊤) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T →
        excursionBudget p a s ≤ excursionBudget p a t ∧
        (excursionBudget p a t).toReal - (excursionBudget p a s).toReal ≤
          C*p.lam*(∫ u in Ioc s t,∑ i,∑ j ∈ Finset.Ioi i, ‖relV a u i j‖)) ∧
      ContinuousOn (budgetZ p a) (Icc 0 p.T) ∧ budgetZ p a 0 = p.k := by
  intro n p a ha
  have hB := budgets_continuous_nonneg p a ha
  have hE := excursionBudget_continuous_of_bounds p a ha hC.le hcost hcount
  refine ⟨fun s hs => (excursionBudget_uniform_of_count p a ha hC.le hcost hcount hs).trans_lt ENNReal.ofReal_lt_top,
    ?_,fun s t hs hst ht => excursionBudget_increment_of_bounds p a ha hC.le hcost hcount hs hst ht,?_,budgetZ_zero p a⟩
  · intro d hd P H s hH hs c hc
    exact ⟨levelBudget_aemeasurable p a ha hH hs P c hc,
      fun rho hrho => levelBudget_lt_top p a ha hH hs hrho P c hc _⟩
  · unfold budgetZ
    exact (((continuousOn_const.add hB.1).add hB.2.1).add (continuousOn_const.mul hB.2.2.1)).add hE

end RepulsiveChaos.StressRest
